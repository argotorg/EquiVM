"""Generate total Lean ABI encoders for selected Solidity struct shapes."""

from __future__ import annotations

import json
import re

from evm_tools import walk


def word(term: str) -> str:
    return f"(UInt256.ofNat ({term})).toByteArray"


def codec(ty: str, term: str, *, packed: bool) -> tuple[str, int | None, str]:
    """Return the Lean type, the number of inline bytes, and the encoder expression."""
    if ty in ("uint256", "bytes32"):
        return "UInt256", 32, f"{term}.toByteArray"
    if (integer := re.fullmatch(r"uint(8|16|32|64)", ty)) is not None:
        width = int(integer[1]) // 8
        value = word(f"{term}.toNat")
        if packed:
            return f"UInt{integer[1]}", width, f"({value}).extract {32 - width} 32"
        return f"UInt{integer[1]}", 32, value
    if ty == "address":
        value = f"ABI.TypedEncode.addressWord {term}"
        return "AccountAddress", 20 if packed else 32, f"({value}).extract 12 32" if packed else value
    if ty == "bool":
        if packed:
            return "Bool", 1, f"(⟨#[if {term} then 1 else 0]⟩ : ByteArray)"
        return "Bool", 32, word(f"if {term} then 1 else 0")
    if ty == "bytes1":
        value = f"(⟨#[{term}]⟩ : ByteArray)"
        tail = "" if packed else " ++ ⟨Array.replicate 31 0⟩"
        return "UInt8", 1 if packed else 32, f"{value}{tail}"
    if ty == "bytes4":
        prefix = f"((UInt256.ofNat {term}.toNat).toByteArray.extract 28 32)"
        tail = "" if packed else " ++ ⟨Array.replicate 28 0⟩"
        return "UInt32", 4 if packed else 32, prefix + tail
    if ty == "bytes" and not packed:
        return "ByteArray", None, f"ABI.TypedEncode.bytesTail {term}"
    if ty in ("uint256[]", "bytes32[]") and not packed:
        return "List UInt256", None, (
            f"{term}.foldl (fun acc item => acc ++ item.toByteArray) ({word(f'{term}.length')})"
        )
    if (array := re.fullmatch(r"uint256\[([1-9][0-9]*)\]", ty)) is not None:
        return f"Vector UInt256 {array[1]}", 32 * int(array[1]), (
            f"{term}.toList.foldl (fun acc item => acc ++ item.toByteArray) ByteArray.empty"
        )
    raise ValueError(f"unsupported {'packed ' if packed else ''}ABI type {ty}")


def abi_fields(abi: list[dict], struct_name: str) -> list[dict]:
    """Find the compiler's component list for a struct used by the ABI."""
    shapes = {json.dumps(node["components"], sort_keys=True) for node in walk(abi)
              if node.get("internalType") == f"struct {struct_name}"}
    if len(shapes) != 1:
        raise ValueError(f"expected one ABI shape for {struct_name}, found {len(shapes)}")
    return json.loads(shapes.pop())


def zero_value(lean_type: str) -> str:
    """The Solidity zero value of a supported field, independent of Lean's Inhabited instance."""
    if lean_type == "UInt256":
        return "UInt256.ofNat 0"
    if lean_type in ("UInt8", "UInt16", "UInt32", "UInt64"):
        return "0"
    if lean_type == "AccountAddress":
        return "AccountAddress.ofNat 0"
    if lean_type == "Bool":
        return "false"
    if lean_type == "ByteArray":
        return "ByteArray.empty"
    if lean_type == "List UInt256":
        return "[]"
    if lean_type.startswith("Vector UInt256 "):
        return f"Vector.replicate {lean_type.split()[-1]} (UInt256.ofNat 0)"
    raise ValueError(f"no Solidity zero value for {lean_type}")


def generate_struct(
    name: str, fields: list[dict], *, packed: bool = False, argument_list: bool = False, with_hash: bool = True,
    with_zero: bool = False,
) -> str:
    """Encode a struct, an ABI argument list, or a fixed-width packed preimage."""
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", name):
        raise ValueError(f"invalid Lean struct name {name}")
    rows = []
    used = set()
    for field in fields:
        field_name = field["name"]
        if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", field_name) or field_name in used:
            raise ValueError(f"{name}: invalid or duplicate field {field_name}")
        used.add(field_name)
        rows.append((field_name, *codec(field["type"], f"value.«{field_name}»", packed=packed)))
    if not rows:
        raise ValueError(f"{name}: expected at least one field")

    lines = [f"structure {name} where"]
    lines.extend(f"  «{field}» : {ty}" for field, ty, _, _ in rows)
    if with_zero:
        if "zero" in used:
            raise ValueError(f"{name}.zero conflicts with a field")
        lines.extend(["", f"def {name}.zero : {name} where"])
        lines.extend(f"  «{field}» := {zero_value(ty)}" for field, ty, _, _ in rows)
    lines.extend(["", f"def {name}.encoding (value : {name}) : ByteArray :="])
    head_size = sum(size if size is not None else 32 for _, _, size, _ in rows)
    head, tails = [], []
    for field, _, size, expr in rows:
        if size is not None:
            head.append(f"({expr})")
        else:
            offset = str(head_size) + "".join(f" + {tail}.size" for tail in tails)
            tail = f"tail_{field}"
            lines.append(f"  let {tail} := {expr}")
            head.append(word(offset))
            tails.append(tail)
    prefix = [word("32")] if tails and not argument_list else []
    lines.append("  " + " ++\n    ".join(prefix + head + tails))
    if with_hash:
        lines.extend(["", f"def {name}.hash (value : {name}) : UInt256 :=",
                      "  uInt256OfByteArray (KEC value.encoding)"])
    lines.append("")
    return "\n".join(lines)
