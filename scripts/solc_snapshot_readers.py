#!/usr/bin/env python3
"""Generate typed Lean readers for selected fields in solc's storageLayout JSON."""

from __future__ import annotations

import argparse
import json
import re
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Scalar:
    lean_type: str
    width: int
    element: str
    key_word: str
    result_pattern: str
    result_value: str
    fallback: str


# A bytes32 value is exposed as its 256-bit word. The two representations agree
# at full width, including when a bytes32 key is encoded for the mapping hash.
WORD = Scalar("UInt256", 32, ".int (.uint ⟨256, by decide⟩)", "{key}",
              ".int value", "UInt256.ofNat value.toNat", "UInt256.ofNat 0")
ADDRESS = Scalar("AccountAddress", 20, ".address", "(UInt256.ofNat {key}.val)",
                 ".address value", "value", "AccountAddress.ofNat 0")
BOOL = Scalar("Bool", 1, ".bool", "{key}.toUInt256", ".bool value", "value", "false")
SCALARS = {"uint256": WORD, "bytes32": WORD, "address": ADDRESS, "bool": BOOL}


def scalar(types: dict, type_id: str) -> Scalar:
    entry = types[type_id]
    label = entry["label"]
    width = int(entry["numberOfBytes"])
    found = ADDRESS if label.startswith("contract ") else SCALARS.get(label)
    match = re.fullmatch(r"uint([0-9]+)", label)
    if found is None and ((match and int(match[1]) == 8 * width and 1 <= width < 32)
                          or (label.startswith("enum ") and width == 1)):
        found = Scalar("Nat", width, f".int (.uint ⟨{8 * width}, by decide⟩)",
                       "(UInt256.ofNat {key})",
                       ".int value", "value.toNat", "0")
    if entry["encoding"] != "inplace" or found is None or width != found.width:
        raise ValueError(f"unsupported storage type {label}")
    return found


def reader_name(path: str) -> str:
    special = {"[]": "Item", "@word": "Word"}
    parts = path.split(".")
    prefix = "slot" if parts[-1] == "@slot" else "read"
    if parts[-1] == "@slot":
        parts.pop()
    return prefix + "_".join(special.get(part, part[:1].upper() + part[1:]) for part in parts)


def mapping_key(types: dict, type_id: str, param: str) -> tuple[str, str, str | None]:
    entry = types[type_id]
    label = entry["label"]
    if entry["encoding"] == "bytes" and label in ("bytes", "string"):
        return "ByteArray", f"uInt256OfByteArray (KEC ({param} ++ {{base}}.toByteArray))", (
            f"`{param}` supplies the raw bytes of the Solidity `{label}` key.")
    if re.fullmatch(r"bytes(?:[1-9]|[12][0-9]|3[01])", label):
        return "UInt256", f"solidityMappingSlot {{base}} {param}", (
            f"`{param}` supplies the pre-encoded 32-byte `{label}` key word.")
    key = scalar(types, type_id)
    return key.lean_type, "solidityMappingSlot {base} " + key.key_word.format(key=param), None


def member(entries: list[dict], label: str) -> dict:
    matches = [entry for entry in entries if entry["label"] == label]
    if len(matches) != 1:
        raise ValueError(f"{label}: expected one storage entry, found {len(matches)}")
    return matches[0]


def reader(path: str, layout: dict, *, anchored: bool = False) -> str:
    parts = path.split(".")
    raw_word = parts[-1] == "@word"
    slot_only = parts[-1] == "@slot"
    if raw_word or slot_only:
        parts.pop()
    if not parts or parts[0] == "[]":
        raise ValueError("a path must start with a Solidity storage variable")
    types = layout["types"]
    entries = layout["storage"]
    parameters = [" (baseSlot : UInt256)"] if anchored else []
    notes = []
    slot_steps = []
    slot = 0
    offset = 0
    for part in parts:
        step = len(slot_steps)
        if part == "[]":
            if current["encoding"] != "dynamic_array" or offset != 0:
                raise ValueError("expected a slot-aligned dynamic array")
            type_id = current["base"]
            current = types[type_id]
            width = int(current["numberOfBytes"])
            if width < 17:
                raise ValueError("packed dynamic array elements are unsupported")
            stride = (width + 31) // 32
            index = f"index{step}"
            parameters.append(f" ({index} : UInt256)")
            delta = index if stride == 1 else f"{index} * UInt256.ofNat {stride}"
            slot_steps.append((slot, "solidityBytesDataBaseSlot {base} + " + delta))
            slot = 0
        else:
            if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part):
                raise ValueError(f"unsupported Solidity field name {part!r}")
            entry = member(entries, part)
            slot += int(entry["slot"])
            offset = int(entry["offset"])
            type_id = entry["type"]
            current = types[type_id]
        while current["encoding"] == "mapping":
            if offset != 0:
                raise ValueError("nonzero byte offset for mapping")
            param = f"key{len(slot_steps)}"
            lean_type, expr, note = mapping_key(types, current["key"], param)
            parameters.append(f" ({param} : {lean_type})")
            slot_steps.append((slot, expr))
            if note is not None:
                notes.append(note)
            type_id = current["value"]
            current = types[type_id]
            slot = 0
        entries = current.get("members", [])
    raw_bytes = current["encoding"] == "bytes" and not (raw_word or slot_only)
    result = None if raw_bytes else (WORD if raw_word or slot_only else scalar(types, type_id))
    if raw_word or slot_only:
        offset = 0
    if raw_word:
        notes.append("Returns the entire containing word before any field decoding.")
    if "[]" in parts:
        notes.append("Computes raw array locations without checking lengths.")
    if raw_bytes:
        notes.append("Observes the byte storage image without validating its header.")
    if anchored:
        notes.append("Solidity layout offsets are relative to `baseSlot`.")
    width = result.width if result else 32
    if not 0 <= offset <= 32 - width:
        raise ValueError("invalid Solidity storage byte offset")
    name = reader_name(path)
    field = ".".join(parts)
    description = f"The word location containing `{field}`." if slot_only else (
        f"Read `{field}` from the account's storage.")
    doc = "\n".join(["/-- " + description, *notes]) + " -/"
    params = "".join(parameters) if slot_only else (
        " (accounts : AccountMap) (owner : AccountAddress)" + "".join(parameters))
    lean_type = result.lean_type if result else "ByteArray"
    lines = [doc, f"def {name}{params} :", f"    {lean_type} :="]

    def add_slot(base: str | None, offset: int) -> str:
        if not 0 <= offset < 2**256:
            raise ValueError("invalid Solidity storage slot")
        delta = f"(UInt256.ofNat {offset})"
        if base is None:
            return delta
        return f"({base} + {delta})" if offset else base

    base = "baseSlot" if anchored else None
    for i, (delta, expr) in enumerate(slot_steps):
        lines.append(f"  let slot{i} := {expr.format(base=add_slot(base, delta))}")
        base = f"slot{i}"
    if slot_only:
        return "\n".join(lines + [f"  {add_slot(base, slot)}"])
    if raw_bytes:
        return "\n".join(lines + [
            "  let load (location : UInt256) : UInt256 :=",
            "    ((accounts.get? owner).getD default).storage.getD location (UInt256.ofNat 0)",
            f"  solidityStorageBytesUnchecked load {add_slot(base, slot)}",
        ])
    lines.extend([
        "  match storageLocLoadFromAccountMap accounts owner",
        f"      {{ slot := {add_slot(base, slot)}, offset := {offset}, size := {result.width},",
        f"        hbound := by decide, type := {result.element} }} with",
        f"  | {result.result_pattern} => {result.result_value}",
        f"  | _ => {result.fallback}",
    ])
    return "\n".join(lines)


def view_method(path: str, root: str | None = None) -> str:
    parts = path.split(".")
    if root is not None:
        if len(parts) < 2 or parts[0] != root:
            raise ValueError(f"{path}: expected a member of {root}")
        parts.pop(0)
    keywords = {"[]": "item", "@word": "word"}
    return "_".join(keywords.get(part, part) for part in parts)


def view_section(fields: list[str], *, anchored: bool, root: str | None) -> str:
    """Bind readers to one account while letting callers supply their mapping keys."""
    declarations = []
    used = set()
    for field in fields:
        reader = reader_name(field)
        if reader.startswith("slot"):
            continue
        method = view_method(field, root)
        if method in ("accountMap", "storageOwner", "baseSlot", "read") or method in used:
            raise ValueError(f"{field}: conflicts with a snapshot view member named {method}")
        used.add(method)
        declarations.append(f"abbrev View.«{method}» (view : View) := view.read {reader}")
    slot_field = "  baseSlot : UInt256\n" if anchored else ""
    slot_type = "UInt256 → " if anchored else ""
    slot_arg = " view.baseSlot" if anchored else ""
    return (
        "/-- A contract's storage in one account-map snapshot. -/\n"
        "structure View where\n"
        "  accountMap : AccountMap\n"
        "  storageOwner : AccountAddress\n"
        f"{slot_field}\n"
        f"abbrev View.read {{α : Type}} (view : View) "
        f"(reader : AccountMap → AccountAddress → {slot_type}α) : α :=\n"
        f"  reader view.accountMap view.storageOwner{slot_arg}\n\n"
        + "\n".join(declarations)
    )


def generate(layout: dict, namespace: str, fields: list[str], *, anchored: bool = False,
             with_view: bool = False, view_root: str | None = None) -> str:
    """Emit just the requested fields, so unsupported unused layouts can coexist."""
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", namespace):
        raise ValueError(f"invalid Lean namespace {namespace!r}")
    definitions = []
    names = set()
    for field in fields:
        name = reader_name(field)
        if name in names:
            raise ValueError(f"{field}: duplicate Lean reader name")
        names.add(name)
        try:
            definitions.append(reader(field, layout, anchored=anchored))
        except (KeyError, ValueError) as error:
            raise ValueError(f"{field}: {error}") from error
    solidity_layout = any("solidityBytesDataBaseSlot" in definition
                          or "solidityStorageBytesUnchecked" in definition
                          for definition in definitions)
    imports = "import Stele.SolidityLayout" if solidity_layout else "import Stele.Storage"
    if with_view or view_root is not None:
        definitions.append(view_section(fields, anchored=anchored, root=view_root))
    return "\n\n".join([
        "-- Generated by solc_snapshot_readers.py. Do not edit.\n" + imports,
        f"namespace {namespace}\n\nopen Ethereum Stele",
        *definitions,
        f"end {namespace}\n",
    ])


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layout", type=Path, help="solc storageLayout object or scaffold .storage.json")
    parser.add_argument("--namespace", required=True)
    parser.add_argument("--field", action="append", required=True,
                        help="field path (repeatable): .[] indexes an array, .@word reads the raw word, "
                             ".@slot returns the location")
    parser.add_argument("--anchored", action="store_true", help="take a root storage slot as an argument")
    parser.add_argument("--view", action="store_true", help="also emit a view bound to one account")
    parser.add_argument("--view-root", help="emit view methods relative to this wrapper struct")
    parser.add_argument("--output", "-o", type=Path)
    args = parser.parse_args()
    try:
        output = generate(json.loads(args.layout.read_text(encoding="utf-8")), args.namespace, args.field,
                          anchored=args.anchored, with_view=args.view, view_root=args.view_root)
    except (KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    if args.output:
        args.output.write_text(output, encoding="utf-8")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
