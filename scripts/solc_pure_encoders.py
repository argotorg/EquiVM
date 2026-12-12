"""Project solc AST bodies for small pure ABI encoders and emit typed Lean bindings.

This subset accepts a single returned expression built from parameters, supported
constants, abi.encode, full-word abi.encodePacked, bytes.concat, and keccak256. Unsupported bodies fail at pin time.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from collections.abc import Iterable
from pathlib import Path

from evm_tools import keccak256, walk
from solc_struct_codecs import codec

LEAN_TYPES = {"uint256": "UInt256", "bytes32": "UInt256", "address": "AccountAddress",
              "bytes1": "UInt8", "bytes4": "UInt32", "bytes": "ByteArray",
              **{f"uint{width}": f"UInt{width}" for width in (8, 16, 32, 64)}}


def compile_units(solc: str, root: Path, units: Iterable[str], remappings: list[str], outputs: dict) -> dict:
    """Compile related source units together, selecting only the required solc outputs."""
    request = {
        "language": "Solidity",
        "sources": {unit: {"content": (root / unit).read_text(encoding="utf-8")} for unit in units},
        "settings": {"remappings": remappings, "outputSelection": outputs},
    }
    base = root.resolve()
    external_imports = {(base / remapping.split("=", 1)[1]).resolve() for remapping in remappings}
    external_imports = sorted(path for path in external_imports if not path.is_relative_to(base))
    command = [solc, "--base-path", str(base), "--standard-json"]
    if external_imports:
        command += ["--allow-paths", ",".join(map(str, external_imports))]
    result = subprocess.run(
        command,
        input=json.dumps(request), text=True, capture_output=True, check=True,
    )
    compiled = json.loads(result.stdout)
    errors = [item["formattedMessage"] for item in compiled.get("errors", [])
              if item["severity"] == "error"]
    if errors:
        raise ValueError("\n".join(errors))
    return compiled


def compile_asts(solc: str, root: Path, unit: str, remappings: list[str]) -> dict:
    """Compile a source unit and read the typed ASTs, including its imported units."""
    compiled = compile_units(solc, root, [unit], remappings, {"*": {"": ["ast"]}})
    return {name: output["ast"] for name, output in compiled["sources"].items()}


def solidity_type(node: dict) -> str:
    return node["typeDescriptions"]["typeString"].split()[0]


def declaration_value(node: dict, constants: dict[int, dict]) -> int:
    if node["nodeType"] == "Literal" and node["kind"] == "number":
        value = node["value"]
        return int(value, 16 if value.startswith("0x") else 10)
    if node["nodeType"] == "Identifier":
        return declaration_value(constants[node["referencedDeclaration"]]["value"], constants)
    if node["nodeType"] == "FunctionCall" and node["kind"] == "typeConversion":
        if solidity_type(node) == "address":
            return declaration_value(node["arguments"][0], constants) % (2 ** 160)
    if node["nodeType"] == "BinaryOperation" and node["operator"] == "+":
        return (declaration_value(node["leftExpression"], constants)
                + declaration_value(node["rightExpression"], constants))
    raise ValueError("unsupported constant expression")


def project_expression(node: dict, parameters: dict[int, str], constants: dict[int, dict]) -> dict:
    typ = solidity_type(node)
    if typ not in LEAN_TYPES:
        raise ValueError(f"unsupported expression type {typ}")
    if node["nodeType"] == "Identifier":
        ref = node["referencedDeclaration"]
        if ref in parameters:
            return {"type": typ, "parameter": parameters[ref]}
        if ref in constants:
            init = constants[ref]["value"]
            # A cast to bytes4 takes the first four bytes of the digest, not the low 32 bits.
            if (typ == "bytes4" and init["nodeType"] == "FunctionCall"
                    and init["kind"] == "typeConversion" and solidity_type(init) == typ):
                init, = init["arguments"]
                if solidity_type(init) != "bytes32":
                    raise ValueError("expected a bytes32 hash domain")
            if (typ in ("bytes32", "bytes4") and init["nodeType"] == "FunctionCall"
                    and init["expression"]["typeDescriptions"]["typeIdentifier"].startswith("t_function_keccak256_")):
                arg, = init["arguments"]
                if arg["nodeType"] != "Literal" or arg["kind"] not in ("string", "hexString", "unicodeString"):
                    raise ValueError("expected a literal hash domain")
                return {"type": typ, "keccakLiteral": arg["hexValue"]}
            if typ == "bytes4":
                raise ValueError("expected a bytes4 literal hash domain")
            value = declaration_value(init, constants)
            width = {"uint256": 256, "bytes32": 256, "address": 160, "bytes1": 8}.get(typ)
            if width is None or not 0 <= value < 2 ** width:
                raise ValueError(f"unsupported constant of type {typ}")
            return {"type": typ, "literal": value}
    if node["nodeType"] == "FunctionCall" and node["kind"] == "typeConversion":
        arg, = node["arguments"]
        if (typ == "bytes32" and arg["nodeType"] == "Literal" and arg["kind"] == "number"
                and declaration_value(arg, constants) == 0):
            return {"type": typ, "literal": 0}
        # uint160 takes the low 20 bytes. A bytes20 cast takes the high 20.
        if (typ == "address" and solidity_type(arg) == "uint160" and arg["nodeType"] == "FunctionCall"
                and arg["kind"] == "typeConversion"):
            word, = arg["arguments"]
            if solidity_type(word) == "uint256":
                return {"type": typ, "builtin": "lowAddress",
                        "args": [project_expression(word, parameters, constants)]}
        if {typ, solidity_type(arg)} == {"bytes32", "uint256"}:
            # Both full-word types have the same Lean representation and ABI layout.
            return {**project_expression(arg, parameters, constants), "type": typ}
    if node["nodeType"] == "FunctionCall" and node["kind"] == "functionCall":
        target = node["expression"]
        target_type = target["typeDescriptions"]["typeIdentifier"]
        builtin = next((name for prefix, name in (
            ("t_function_keccak256_", "keccak256"),
            ("t_function_abiencode_", "abi.encode"),
            ("t_function_abiencodepacked_", "abi.encodePacked"),
            ("t_function_bytesconcat_", "bytes.concat"),
        ) if target_type.startswith(prefix)), None)
        if builtin:
            return {"type": typ, "builtin": builtin,
                    "args": [project_expression(a, parameters, constants) for a in node["arguments"]]}
    raise ValueError(f"unsupported expression {node['nodeType']}")


def returned_expression(fn: dict, ret: dict) -> dict:
    statements = fn["body"]["statements"]
    if len(statements) != 1:
        raise ValueError("expected one statement in pure encoder")
    statement = statements[0]
    if statement["nodeType"] == "Return":
        return statement["expression"]
    if statement["nodeType"] == "ExpressionStatement":
        expr = statement["expression"]
        if (expr["nodeType"] == "Assignment" and expr["operator"] == "="
                and expr["leftHandSide"].get("referencedDeclaration") == ret["id"]):
            return expr["rightHandSide"]
    raise ValueError("expected a return or assignment to the named return value")


def project_encoders(sources: dict[str, dict], unit: str, owner: str, names: set[str],
                     *, kind: str = "library") -> list[dict]:
    """Project the named library or contract's own pure, non-virtual definitions."""
    if kind not in ("contract", "library"):
        raise ValueError(f"unsupported Solidity declaration kind {kind}")
    constants = {node["id"]: node for ast in sources.values() for node in walk(ast)
                 if node.get("nodeType") == "VariableDeclaration" and node.get("constant")}
    matches = [n for n in sources[unit]["nodes"] if n["nodeType"] == "ContractDefinition"
               and n["name"] == owner and n["contractKind"] == kind]
    if len(matches) != 1:
        raise ValueError(f"expected one {kind} named {owner} in {unit}")
    encoders = []
    for fn in matches[0]["nodes"]:
        if fn["nodeType"] != "FunctionDefinition" or fn["name"] not in names:
            continue
        params = fn["parameters"]["parameters"]
        returns = fn["returnParameters"]["parameters"]
        if fn.get("virtual") or not fn.get("body"):
            raise ValueError(f"{fn['name']}: expected a concrete non-virtual definition")
        if fn["stateMutability"] != "pure" or fn.get("modifiers") or len(returns) != 1:
            raise ValueError(f"{fn['name']}: expected a pure encoder with one return value")
        ret = returns[0]
        ident = {param["id"]: param["name"].removeprefix("_") or f"arg{index}"
                 for index, param in enumerate(params)}
        if len(set(ident.values())) != len(ident):
            raise ValueError(f"{fn['name']}: ambiguous parameter names")
        try:
            body = project_expression(returned_expression(fn, ret), ident, constants)
        except (KeyError, ValueError) as err:
            raise ValueError(f"{fn['name']}: {err}") from err
        if body["type"] != solidity_type(ret):
            raise ValueError(f"{fn['name']}: return type differs from the expression type")
        encoders.append({"name": fn["name"],
                         "parameters": [{"name": ident[p["id"]], "type": solidity_type(p)} for p in params],
                         "body": body})
    if {fn["name"] for fn in encoders} != names:
        raise ValueError(f"missing pure encoders in {owner}")
    return encoders


def abi_parts(args: list[dict]) -> list[str]:
    head, tail = [], []
    for arg in args:
        typ = arg["type"]
        lean = expression(arg)
        if "builtin" in arg:
            lean = f"({lean})"
        _, size, encoded = codec(typ, lean, packed=False)
        if size is None:
            offset = f"{32 * len(args)}" + "".join(f" + ({item}).size" for item in tail)
            head.append(f"(UInt256.ofNat ({offset})).toByteArray")
            tail.append(encoded)
        elif size == 32:
            head.append(encoded)
        else:
            raise ValueError(f"unsupported ABI field {typ}")
    return head + tail


def literal_hash(digits: str) -> str:
    raw = bytes.fromhex(digits)
    if re.fullmatch(rb"[a-zA-Z0-9:._ -]+", raw):
        return f'KEC "{raw.decode("ascii")}".toUTF8'
    return "KEC ⟨#[" + ", ".join(map(str, raw)) + "]⟩"


def byte_parts(expr: dict) -> list[str]:
    builtin = expr.get("builtin")
    if builtin == "abi.encode":
        return abi_parts(expr["args"])
    if builtin == "abi.encodePacked":
        parts = []
        for arg in expr["args"]:
            if arg["type"] not in ("uint256", "bytes32"):
                raise ValueError(f"unsupported packed field {arg['type']}")
            if "keccakLiteral" in arg:
                parts.append(literal_hash(arg["keccakLiteral"]))
            else:
                parts.append(f"({expression(arg)}).toByteArray")
        if not parts:
            raise ValueError("expected packed fields")
        return parts
    if builtin == "bytes.concat":
        return [part for a in expr["args"] for part in byte_parts(a)]
    if expr["type"] == "bytes32":
        term = expression(expr)
        return [f"({term}).toByteArray" if "builtin" in expr else f"{term}.toByteArray"]
    if expr["type"] == "bytes1":
        return [f"⟨#[{expression(expr)}]⟩"]
    if expr["type"] == "bytes":
        return [expression(expr)]
    raise ValueError("expected bytes, bytes1 or bytes32")


def expression(expr: dict) -> str:
    if "parameter" in expr:
        return expr["parameter"]
    if "keccakLiteral" in expr:
        if expr["type"] == "bytes4":
            prefix = keccak256(bytes.fromhex(expr["keccakLiteral"]))[:4]
            return f"(UInt32.ofNat {int.from_bytes(prefix, 'big')})"
        return "(uInt256OfByteArray (" + literal_hash(expr["keccakLiteral"]) + "))"
    if "literal" in expr:
        return f"({LEAN_TYPES[expr['type']]}.ofNat {expr['literal']})"
    if expr["builtin"] == "lowAddress":
        word, = expr["args"]
        if word["type"] != "uint256" or expr["type"] != "address":
            raise ValueError("expected a uint256 to address conversion")
        return f"AccountAddress.ofUInt256 ({expression(word)})"
    if expr["builtin"] == "keccak256":
        args = expr["args"]
        if len(args) != 1 or args[0]["type"] != "bytes":
            raise ValueError("expected one bytes argument for keccak256")
        payload = " ++\n      ".join(byte_parts(args[0]))
        return f"uInt256OfByteArray (KEC ({payload}))"
    return " ++\n    ".join(byte_parts(expr))


def generate(encoders: list[dict], namespace: str, *, with_preimages: bool = False) -> str:
    if not re.fullmatch(r"[A-Za-z_][\w]*(\.[A-Za-z_][\w]*)*", namespace):
        raise ValueError("invalid Lean namespace")
    lines = ["-- Generated by EquiVM from solc AST. Do not edit.",
             "import ABI.TypedEncode", "", "open Ethereum", "", f"namespace {namespace}", ""]
    names = [fn["name"] for fn in encoders]
    seen = set()
    for fn in encoders:
        name, body, params = fn["name"], fn["body"], fn["parameters"]
        if names.count(name) > 1:
            name += "_" + "_".join(p["type"] for p in params)
        if name in seen:
            raise ValueError(f"duplicate Lean encoder {name}")
        seen.add(name)
        signature = " ".join(f"({p['name']} : {LEAN_TYPES[p['type']]})" for p in params)
        if with_preimages and body.get("builtin") == "keccak256":
            data, = body["args"]
            if data["type"] != "bytes":
                raise ValueError("expected bytes as the Keccak input")
            helper = name + "Input"
            if helper in seen:
                raise ValueError(f"duplicate Lean encoder {helper}")
            seen.add(helper)
            lines.extend([f"def {helper} {signature} : ByteArray :=", f"  {expression(data)}", ""])
            application = " ".join([helper, *(p["name"] for p in params)])
            value = f"uInt256OfByteArray (KEC ({application}))"
        else:
            value = expression(body)
        lines.extend([f"def {name} {signature} : {LEAN_TYPES[body['type']]} :=", f"  {value}", ""])
    return "\n".join(lines + [f"end {namespace}", ""])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solc", default="solc")
    parser.add_argument("--sources-root", type=Path, required=True)
    parser.add_argument("--main", required=True)
    owner = parser.add_mutually_exclusive_group(required=True)
    owner.add_argument("--library")
    owner.add_argument("--contract")
    parser.add_argument("--function", action="append", required=True)
    parser.add_argument("--remapping", action="append", default=[])
    parser.add_argument("--namespace", required=True)
    parser.add_argument("--with-preimages", action="store_true", help="Expose top-level Keccak inputs")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        asts = compile_asts(args.solc, args.sources_root, args.main, args.remapping)
        encoders = project_encoders(asts, args.main, args.library or args.contract, set(args.function),
                                    kind="library" if args.library else "contract")
        code = generate(encoders, args.namespace, with_preimages=args.with_preimages)
    except (OSError, subprocess.CalledProcessError, KeyError, ValueError) as err:
        parser.error(str(err))
    if args.output:
        args.output.write_text(code, encoding="utf-8")
    else:
        print(code, end="")


if __name__ == "__main__":
    main()
