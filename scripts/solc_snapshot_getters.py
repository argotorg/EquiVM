"""Lower side-effect-free Solidity getters to functions on a generated storage view.

Only the selected Solidity 0.8+ function bodies and their internal callees are interpreted.
For a final checked addition, expose both the mathematical sum and the result with overflow.
This is a source observation. It makes no assertion about bytecode execution,
dispatch, revert behavior on malformed storage, or out-of-range arguments.
"""

from __future__ import annotations

import re

from evm_tools import keccak256, walk


def one(items):
    values = list(items)
    if len(values) != 1:
        raise ValueError(f"expected one item, found {len(values)}")
    return values[0]


def typ(node: dict) -> str:
    return node["typeDescriptions"]["typeString"].split("(")[0].split()[0]


def width(t: str) -> int:
    return int(t[4:]) if re.fullmatch(r"uint[0-9]+", t) else 0


def lean_type(t: str) -> str:
    if width(t):
        return "Nat"
    if t not in ("address", "bool", "bytes32"):
        raise ValueError(f"unsupported getter type {t}")
    return {"address": "AccountAddress", "bool": "Bool", "bytes32": "UInt256"}[t]


def project_getters(trees: dict, unit: str, contract: str, names: list[str]) -> tuple[list[dict], list[str]]:
    """Project selected scalar getters from one solc invocation, tracking contributing sources."""
    nodes = {n["id"]: n for tree in trees.values() for n in walk(tree)
             if "nodeType" in n and "id" in n}
    target = one(n for n in trees[unit]["nodes"]
                 if n["nodeType"] == "ContractDefinition" and n["name"] == contract)
    bases = [nodes[i] for i in target["linearizedBaseContracts"]]
    functions = [n for base in bases for n in base["nodes"]
                 if n["nodeType"] == "FunctionDefinition" and n.get("body")]
    units = {tree["id"]: name for name, tree in trees.items()}
    sources = {unit}
    base_ids = set(target["linearizedBaseContracts"])

    def call(fn, args, stack):
        if (fn["nodeType"] != "FunctionDefinition" or fn.get("stateMutability") != "view"
                or fn["modifiers"] or fn["id"] in stack or not fn.get("body")):
            raise ValueError("expected an unmodified, nonrecursive view function")
        owner = nodes[fn["scope"]]
        sources.add(units[owner["scope"]])
        if owner["contractKind"] != "library":
            if owner["id"] not in base_ids or (fn.get("virtual") and
                    one(f for f in functions if f["name"] == fn["name"])["id"] != fn["id"]):
                raise ValueError("ambiguous dispatch")
        env = {p["id"]: arg for p, arg in zip(fn["parameters"]["parameters"], args, strict=True)}

        def expr(n, *, tail=False):
            kind = n["nodeType"]
            t = typ(n)
            if kind == "Identifier":
                ref = n["referencedDeclaration"]
                if ref in env:
                    return env[ref]
                decl = nodes.get(ref, {})
                if decl.get("constant") and (width(t) or t == "bytes32"):
                    owner = nodes[decl["scope"]]
                    sources.add(units[owner["id"] if owner["nodeType"] == "SourceUnit" else owner["scope"]])
                    value = expr(decl["value"])
                    bits = 256 if t == "bytes32" else width(t)
                    if "num" not in value or not 0 <= value["num"] < 2 ** bits:
                        raise ValueError("expected a constant unsigned value")
                    if t == "bytes32" and value["type"] != t and value["num"] != 0:
                        raise ValueError("unsupported conversion to bytes32")
                    return {**value, "type": t}
                if (decl.get("stateVariable") and decl.get("mutability") == "mutable"
                        and decl["scope"] in base_ids):
                    sources.add(units[nodes[decl["scope"]]["scope"]])
                    return {"field": decl["name"], "keys": [], "type": t}
            if kind == "MemberAccess":
                base = expr(n["expression"])
                if base["type"] == "struct" and "field" in base:
                    return {**base, "field": base["field"] + "." + n["memberName"], "type": t}
            if kind == "IndexAccess":
                base = expr(n["baseExpression"])
                if base["type"] == "mapping" and "field" in base:
                    desc = n["baseExpression"]["typeDescriptions"]["typeString"]
                    key_type = desc.removeprefix("mapping(").split(" => ")[0]
                    key = expr(n["indexExpression"])
                    if lean_type(key_type) != lean_type(key["type"]):
                        raise ValueError("unsupported mapping key conversion")
                    if key_type == "uint256":
                        key = {"op": "word", "args": [key], "type": key_type}
                    return {**base, "keys": [*base["keys"], key], "type": t}
            if kind == "Literal" and n["kind"] == "number" and not n.get("subdenomination"):
                return {"num": int(n["value"], 0), "type": "uint256"}
            if kind == "Literal" and n["kind"] == "bool":
                return {"bool": n["value"] == "true", "type": "bool"}
            if kind == "TupleExpression" and not n["isInlineArray"]:
                # Evaluate every component even when the caller discards one.
                items = [expr(part) for part in n["components"]]
                return one(items) if len(items) == 1 else {"type": "tuple", "items": items}
            if kind == "Conditional":
                return branch(expr(n["condition"]), expr(n["trueExpression"]), expr(n["falseExpression"]))
            if kind == "FunctionCall" and not n.get("names"):
                callee = n["expression"]
                identifier = callee["typeDescriptions"]["typeIdentifier"]
                if identifier.startswith("t_function_keccak256_"):
                    data = one(n["arguments"])
                    if data["nodeType"] == "Literal" and data["kind"] in ("string", "unicodeString", "hexString"):
                        digest = keccak256(bytes.fromhex(data["hexValue"]))
                        return {"num": int.from_bytes(digest, "big"), "type": "bytes32"}
                    encoder = data.get("expression", {}).get("typeDescriptions", {}).get("typeIdentifier", "")
                    if (data["nodeType"] != "FunctionCall" or not data["arguments"]
                            or not encoder.startswith(("t_function_abiencodepacked_", "t_function_abiencode_"))
                            or any(typ(a) not in ("uint256", "bytes32") for a in data["arguments"])):
                        raise ValueError("expected a hash of full ABI words")
                    return {"op": "keccakWords", "args": [expr(a) for a in data["arguments"]], "type": t}
                args = [expr(x) for x in n["arguments"]]
                if n["kind"] == "typeConversion":
                    arg = one(args)
                    src = typ(one(n["arguments"]))
                    if width(t) and "num" in arg and (width(src) or src == "int_const"):
                        return {"num": arg["num"] % 2 ** width(t), "type": t}
                    if t == "bytes32" and src == "int_const" and arg.get("num") == 0:
                        return {"num": 0, "type": t}
                    if (src, t) == ("bytes32", "uint256"):
                        return {"op": "toNat", "args": args, "type": t}
                    if (src, t) == ("uint160", "address"):
                        return {"op": "address", "args": args, "type": t}
                    if t == "uint256" and src == "enum" and "field" in arg:
                        return {**arg, "type": "uint8"}
                    if width(t) and width(src):
                        if width(t) >= width(src):
                            return arg
                        return {"op": "truncate", "args": args, "type": t}
                    if (src, t) in (("address", "uint160"), ("uint256", "bytes32")):
                        return {"op": "word" if t == "bytes32" else "value", "args": args, "type": t}
                if n["kind"] == "functionCall" and identifier.startswith("t_function_internal_view"):
                    body = nodes[callee["referencedDeclaration"]]
                    if (callee["nodeType"] == "MemberAccess"
                            and nodes[body["scope"]]["contractKind"] == "library"):
                        args.insert(0, expr(callee["expression"]))
                    elif callee["nodeType"] != "Identifier":
                        raise ValueError("unsupported view call")
                    inner = call(body, args, stack | {fn["id"]})
                    if not tail and inner.get("op") == "checkedSum":
                        raise ValueError("checked addition must be the final getter result")
                    return inner
            if kind == "BinaryOperation" and not n.get("function"):
                a, b = expr(n["leftExpression"]), expr(n["rightExpression"])
                op = n["operator"]
                if op in ("==", "!=") and a["type"] == b["type"] == "bytes32":
                    if "num" in a and "num" in b:
                        equal = a["num"] == b["num"]
                        return {"bool": equal if op == "==" else not equal, "type": "bool"}
                    return {"op": op, "args": [a, b], "type": "bool"}
                if not width(a["type"]) or not width(b["type"]):
                    raise ValueError("expected unsigned operands")
                if op == "<<" and "num" in a and "num" in b and width(t):
                    bits = width(t)
                    return {"num": 0 if b["num"] >= bits else (a["num"] << b["num"]) % 2 ** bits, "type": t}
                # Multiplication must be statically bounded even inside unchecked blocks.
                if op == "*":
                    mask = a["args"][1].get("num") if a.get("op") == "&" else None
                    if mask is None or "num" not in b or mask * b["num"] >= 2 ** width(t):
                        raise ValueError("unbounded getter multiplication")
                elif op == "/":
                    if not b.get("num"):
                        raise ValueError("expected positive constant divisor")
                elif op not in ("&", ">>", ">", "<", "==", "!="):
                    raise ValueError(f"unsupported getter operator {op}")
                return {"op": op, "args": [a, b], "type": t}
            raise ValueError(f"unsupported getter expression {kind} ({t})")

        def branch(cond, yes, no):
            if yes["type"] == no["type"] == "tuple":
                pairs = zip(yes["items"], no["items"], strict=True)
                return {"type": "tuple", "items": [branch(cond, a, b) for a, b in pairs]}
            if any(value.get("op") == "checkedSum" for value in (yes, no)):
                raise ValueError("checked addition must be the final getter result")
            if cond["type"] != "bool" or lean_type(yes["type"]) != lean_type(no["type"]):
                raise ValueError("invalid getter conditional")
            # On the equal branch either compared value is the other one.
            if cond.get("op") == "==" and cond["args"] in ([yes, no], [no, yes]):
                return no
            return {"op": "if", "args": [cond, yes, no], "type": yes["type"]}

        def bindings(targets, rhs):
            # Solidity evaluates the whole RHS before assigning any named component.
            value = expr(rhs)
            return ((t, v) for t, v in zip(targets, value.get("items", [value]), strict=True)
                    if t is not None)

        def finish(stmt, *, unchecked=False):
            kind = stmt["nodeType"]
            if kind in ("Block", "UncheckedBlock"):
                return block(stmt["statements"], unchecked=unchecked or kind == "UncheckedBlock")
            if kind == "Return":
                value = stmt["expression"]
                if (not unchecked and value["nodeType"] == "BinaryOperation" and value["operator"] == "+"
                        and not value.get("function") and typ(value) == "uint256"):
                    args = [expr(value[part]) for part in ("leftExpression", "rightExpression")]
                    if all("field" in arg and width(arg["type"]) for arg in args):
                        return {"op": "checkedSum", "args": args, "type": "uint256"}
                    raise ValueError("expected two unsigned storage fields")
                return expr(value, tail=True)
            if kind == "IfStatement" and stmt.get("falseBody"):
                return branch(expr(stmt["condition"]), finish(stmt["trueBody"], unchecked=unchecked),
                              finish(stmt["falseBody"], unchecked=unchecked))
            if kind == "ExpressionStatement":
                assign = stmt["expression"]
                if assign["nodeType"] == "Assignment" and assign["operator"] == "=":
                    result = one(fn["returnParameters"]["parameters"])
                    lhs = assign["leftHandSide"]
                    targets = lhs["components"] if lhs["nodeType"] == "TupleExpression" else [lhs]
                    target, item = one(bindings(targets, assign["rightHandSide"]))
                    if target["nodeType"] == "Identifier" and target["referencedDeclaration"] == result["id"]:
                        return item
            raise ValueError(f"unsupported getter statement {kind}")

        def block(statements, *, unchecked):
            *locals_, last = statements
            for stmt in locals_:
                # A call with fixed arguments can make a leading guard unreachable.
                # Only discard it when the condition is statically false and has no else.
                if (stmt["nodeType"] == "IfStatement" and not stmt.get("falseBody")
                        and expr(stmt["condition"]).get("bool") is False):
                    continue
                if stmt["nodeType"] != "VariableDeclarationStatement" or not stmt.get("initialValue"):
                    raise ValueError("expected initialized local before result")
                for decl, item in bindings(stmt["declarations"], stmt["initialValue"]):
                    env[decl["id"]] = item
            return finish(last, unchecked=unchecked)

        return finish(fn["body"])

    out = []
    for name in names:
        fn = one(f for f in functions if f["name"] == name)
        if fn["visibility"] not in ("external", "public"):
            raise ValueError(f"{name}: expected a public or external getter")
        params = [typ(p) for p in fn["parameters"]["parameters"]]
        for t in params:
            lean_type(t)
        body = call(fn, [{"arg": i, "type": t} for i, t in enumerate(params)], set())
        result = typ(one(fn["returnParameters"]["parameters"]))
        if lean_type(body["type"]) != lean_type(result):
            raise ValueError(f"{name}: unexpected getter result")
        out.append({"name": name, "params": params, "result": result, "body": body})
    return out, sorted(sources)


def generate_getters(getters: list[dict], readers: dict[str, str]) -> str:
    """Emit methods in the same namespace as the layout's View."""
    def render(node, *, raw=False):
        if "arg" in node:
            return f"arg{int(node['arg'])}"
        if "bool" in node:
            return "true" if node["bool"] else "false"
        if "num" in node:
            n = int(node["num"])
            return f"(UInt256.ofNat {n})" if node["type"] == "bytes32" else str(n)
        if "field" in node:
            path = node["field"]
            if path not in readers:
                raise ValueError(f"getter requires a snapshot reader for {path}")
            value = " ".join([f"view.«{readers[path]}»", *map(render, node["keys"])])
            return f"({value}).toNat" if node["type"] == "uint256" and not raw else f"({value})"
        op = node["op"]
        args = [render(x) for x in node["args"]]
        if op == "if":
            c, a, b = args
            return f"(if {c} then {a} else {b})"
        if op == "word":
            return f"(UInt256.ofNat {one(args)})"
        if op == "value":
            return f"{one(args)}.val"
        if op == "toNat":
            return f"{one(args)}.toNat"
        if op == "address":
            return f"(AccountAddress.ofNat {one(args)})"
        if op == "truncate":
            return f"({one(args)} % 2 ^ {width(node['type'])})"
        if op == "keccakWords":
            raise ValueError("a hash must be the entire getter result")
        a, b = args
        if op in ("<", ">"):
            return f"(decide ({a} {op} {b}))"
        operator = {"&": "&&&", ">>": ">>>", "==": "==", "!=": "!=", "/": "/", "*": "*"}[op]
        return f"({a} {operator} {b})"

    def hash_input(name, args):
        """Keep the ABI order and literal words in the encoder, exposing just the varying inputs."""
        record = name[0].upper() + name[1:] + "Input"
        if record in records:
            raise ValueError(f"duplicate input type {record}")
        records.add(record)
        declarations, values, words = {}, [], []
        for arg in args:
            if "num" in arg:
                words.append(f"(UInt256.ofNat {int(arg['num'])}).toByteArray")
                continue
            # A flag expanded to a full word still has a Boolean input.
            if arg.get("op") == "if" and [a.get("num") for a in arg["args"][1:]] == [1, 0]:
                arg = arg["args"][0]
            field = one({n["field"] for n in walk(arg) if "field" in n})
            label = readers.get(field)
            if not label or label in declarations or label in ("hash", "encoding"):
                raise ValueError(f"expected a distinct snapshot field for {field}")
            direct_word = "field" in arg and arg["type"] == "uint256"
            kind = "UInt256" if direct_word else lean_type(arg["type"])
            declarations[label] = kind
            values.append(render(arg, raw=direct_word))
            value = f"input.«{label}»"
            if kind == "Bool":
                value = f"(if {value} then 1 else 0)"
            if kind != "UInt256":
                value = f"(UInt256.ofNat {value})"
            words.append(value + ".toByteArray")
        if not declarations:
            raise ValueError("expected a storage-dependent hash")
        return "\n".join([
            f"/-- Effective inputs of `{name}` in ABI order, omitting constants. -/",
            f"structure {record} where",
            *(f"  «{label}» : {kind}" for label, kind in declarations.items()),
            "", f"def {record}.encoding (input : {record}) : ByteArray :=",
            "  " + " ++\n    ".join(words),
            "", f"def {record}.hash (input : {record}) : UInt256 :=",
            "  uInt256OfByteArray (KEC input.encoding)",
            "", f"def View.«{name}Input» (view : View) : {record} :=",
            "  ⟨" + ",\n   ".join(values) + "⟩",
        ])

    records = set()
    methods = []
    used = {"accountMap", "storageOwner", "baseSlot", "read", *readers.values()}
    for getter in getters:
        name = getter["name"]
        if not re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", name) or name in used:
            raise ValueError(f"invalid or duplicate getter name {name}")
        used.add(name)
        body = getter["body"]
        params = "".join(f" (arg{i} : {lean_type(t)})" for i, t in enumerate(getter["params"]))
        if body.get("op") == "checkedSum":
            if getter["result"] != "uint256" or name + "Sum" in used:
                raise ValueError("expected a uint256 getter with a distinct sum name")
            used.add(name + "Sum")
            left, right = map(render, body["args"])
            arguments = "".join(f" arg{i}" for i in range(len(getter["params"])))
            methods.append(f"/-- Mathematical sum in `{name}`, before the uint256 overflow check. -/\n"
                           f"def View.«{name}Sum» (view : View){params} : Nat :=\n  {left} + {right}")
            methods.append(f"/-- Checked addition in `{name}`. Overflow gives `none`. -/\n"
                           f"def View.«{name}» (view : View){params} : Option Nat :=\n"
                           f"  let sum := view.«{name}Sum»{arguments}\n"
                           "  if sum < 2 ^ 256 then some sum else none")
            continue
        if body.get("op") == "keccakWords":
            if getter["params"] or name + "Input" in used:
                raise ValueError("expected a parameterless hash getter with a distinct input name")
            used.add(name + "Input")
            methods.append(hash_input(name, body["args"]))
            result = f"view.«{name}Input».hash"
        else:
            result = render(body)
        methods.append(f"/-- Storage observation of `{name}` on in-range arguments. -/\n"
                       f"def View.«{name}» (view : View){params} : {lean_type(getter['result'])} :=\n"
                       f"  {result}")
    return "\n\n".join(methods)
