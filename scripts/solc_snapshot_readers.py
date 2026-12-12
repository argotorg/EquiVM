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


def unsigned(width: int) -> Scalar:
    return Scalar("Nat", width, f".int (.uint ⟨{8 * width}, by decide⟩)", "(UInt256.ofNat {key})",
                  ".int value", "value.toNat", "0")


def scalar(types: dict, type_id: str) -> Scalar:
    entry = types[type_id]
    label = entry["label"]
    width = int(entry["numberOfBytes"])
    found = ADDRESS if label.startswith("contract ") else SCALARS.get(label)
    match = re.fullmatch(r"uint([0-9]+)", label)
    if found is None and ((match and int(match[1]) == 8 * width and 1 <= width < 32)
                          or (label.startswith("enum ") and width == 1)):
        found = unsigned(width)
    if entry["encoding"] != "inplace" or found is None or width != found.width:
        raise ValueError(f"unsupported storage type {label}")
    return found


def reader_name(path: str) -> str:
    special = {"[]": "Item", "@word": "Word", "@raw": "Raw"}
    parts = path.split(".")
    prefix = parts.pop()[1:] if parts[-1] in ("@slot", "@inputs") else "read"
    return prefix + "_".join(special.get(part, part[:1].upper() + part[1:]) for part in parts)


@dataclass(frozen=True)
class SlotStep:
    offset: int
    slot: str
    preimage: str


def mapping_step(types: dict, type_id: str, param: str, offset: int) -> tuple[str, SlotStep, str | None]:
    entry = types[type_id]
    label = entry["label"]
    if entry["encoding"] == "bytes" and label in ("bytes", "string"):
        raw = f"{param} ++ {{base}}.toByteArray"
        return "ByteArray", SlotStep(offset, f"uInt256OfByteArray (KEC ({raw}))", raw), (
            f"`{param}` supplies the raw bytes of the Solidity `{label}` key.")
    if re.fullmatch(r"bytes(?:[1-9]|[12][0-9]|3[01])", label):
        key = WORD
        note = f"`{param}` supplies the pre-encoded 32-byte `{label}` key word."
    else:
        key = scalar(types, type_id)
        note = None
    word = key.key_word.format(key=param)
    return key.lean_type, SlotStep(offset, f"solidityMappingSlot {{base}} {word}",
                                   f"{word}.toByteArray ++ {{base}}.toByteArray"), note


def member(entries: list[dict], label: str) -> dict:
    matches = [entry for entry in entries if entry["label"] == label]
    if len(matches) != 1:
        raise ValueError(f"{label}: expected one storage entry, found {len(matches)}")
    return matches[0]


def reader(path: str, layout: dict, *, anchored: bool = False) -> str:
    parts = path.split(".")
    mode = parts.pop() if parts[-1] in ("@word", "@raw", "@slot", "@inputs") else None
    if not parts or parts[0] == "[]":
        raise ValueError("a path must start with a Solidity storage variable")
    types = layout["types"]
    entries = layout["storage"]
    parameters = []
    notes = []
    slot_steps = []
    slot = 0
    offset = 0
    for part in parts:
        if part == "[]":
            if current["encoding"] != "dynamic_array" or offset != 0:
                raise ValueError("expected a slot-aligned dynamic array")
            type_id = current["base"]
            current = types[type_id]
            width = int(current["numberOfBytes"])
            if width < 17:
                raise ValueError("packed dynamic array elements are unsupported")
            stride = (width + 31) // 32
            index = f"index{len(slot_steps)}"
            parameters.append((index, "UInt256"))
            delta = index if stride == 1 else f"{index} * UInt256.ofNat {stride}"
            slot_steps.append(SlotStep(slot, "solidityBytesDataBaseSlot {base} + " + delta,
                                       "{base}.toByteArray"))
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
            lean_type, step, note = mapping_step(types, current["key"], param, slot)
            parameters.append((param, lean_type))
            slot_steps.append(step)
            if note is not None:
                notes.append(note)
            type_id = current["value"]
            current = types[type_id]
            slot = 0
        entries = current.get("members", [])
    if mode == "@inputs" and not slot_steps:
        raise ValueError("no mapping or array hashes in this path")
    raw_bytes = current["encoding"] == "bytes" and mode is None
    if mode in ("@slot", "@inputs", "@word"):
        result = WORD
        offset = 0
    elif raw_bytes:
        result = None
    else:
        result = scalar(types, type_id)
        if mode == "@raw":
            result = unsigned(result.width)
            notes.append("Returns the field's unsigned bits before Solidity type conversion.")
    if mode == "@word":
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
    if mode == "@inputs" and parameters[-1][0].startswith("index"):
        # The last array's element offset changes the slot, not its Keccak input.
        key, typ = parameters[-1]
        parameters[-1] = ("_" + key, typ)
    params = " (baseSlot : UInt256)" if anchored else ""
    params += "".join(f" ({key} : {typ})" for key, typ in parameters)
    if mode == "@inputs":
        description = f"Keccak inputs for the location of `{field}`, in path order."
        lean_type = "List ByteArray"
    elif mode == "@slot":
        description = f"The word location containing `{field}`."
        lean_type = "UInt256"
    else:
        description = f"Read `{field}` from the account's storage."
        params = " (accounts : AccountMap) (owner : AccountAddress)" + params
        lean_type = result.lean_type if result else "ByteArray"
    doc = "\n".join(["/-- " + description, *notes]) + " -/"
    lines = [doc, f"def {name}{params} :", f"    {lean_type} :="]

    def add_slot(base: str | None, offset: int) -> str:
        if not 0 <= offset < 2**256:
            raise ValueError("invalid Solidity storage slot")
        delta = f"(UInt256.ofNat {offset})"
        if base is None:
            return delta
        return f"({base} + {delta})" if offset else base

    base = "baseSlot" if anchored else None
    preimages = []
    for i, step in enumerate(slot_steps):
        location = add_slot(base, step.offset)
        if mode == "@inputs":
            preimages.append(step.preimage.format(base=location))
            if i == len(slot_steps) - 1:
                break
        lines.append(f"  let slot{i} := {step.slot.format(base=location)}")
        base = f"slot{i}"
    if mode == "@inputs":
        return "\n".join(lines + ["  [" + ",\n   ".join(preimages) + "]"])
    if mode == "@slot":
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
    keywords = {"[]": "item", "@word": "word", "@raw": "raw"}
    return "_".join(keywords.get(part, part) for part in parts)


def view_section(fields: list[str], *, anchored: bool, root: str | None) -> str:
    """Bind readers to one account while letting callers supply their mapping keys."""
    declarations = []
    used = set()
    for field in fields:
        reader = reader_name(field)
        if not reader.startswith("read"):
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
             with_view: bool = False, view_root: str | None = None, getters: list[dict] | None = None) -> str:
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
    if with_view or view_root is not None or getters:
        definitions.append(view_section(fields, anchored=anchored, root=view_root))
    if getters:
        from solc_snapshot_getters import generate_getters
        methods = {f: view_method(f, view_root) for f in fields if reader_name(f).startswith("read")}
        definitions.append(generate_getters(getters, methods))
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
                             ".@raw reads the unsigned field, .@slot returns the location, "
                             ".@inputs lists the Keccak inputs for that location")
    parser.add_argument("--anchored", action="store_true", help="take a root storage slot as an argument")
    parser.add_argument("--view", action="store_true", help="also emit a view bound to one account")
    parser.add_argument("--view-root", help="emit view methods relative to this wrapper struct")
    parser.add_argument("--getter", action="append", help="also compile this scalar view function (repeatable)")
    parser.add_argument("--unit", help="source unit within --sources-root")
    parser.add_argument("--contract", help="contract declaring or inheriting the getters")
    parser.add_argument("--solc", default="solc")
    parser.add_argument("--sources-root", type=Path, default=Path("."))
    parser.add_argument("--remapping", action="append", default=[])
    parser.add_argument("--output", "-o", type=Path)
    args = parser.parse_args()
    try:
        getters = None
        if args.getter:
            if not args.unit or not args.contract:
                parser.error("--getter requires --unit and --contract")
            from solc_pure_encoders import compile_asts
            from solc_snapshot_getters import project_getters
            trees = compile_asts(args.solc, args.sources_root, args.unit, args.remapping)
            getters, _ = project_getters(trees, args.unit, args.contract, args.getter)
        output = generate(json.loads(args.layout.read_text(encoding="utf-8")), args.namespace, args.field,
                          anchored=args.anchored, with_view=args.view, view_root=args.view_root, getters=getters)
    except (KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    if args.output:
        args.output.write_text(output, encoding="utf-8")
    else:
        print(output, end="")


if __name__ == "__main__":
    main()
