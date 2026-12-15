#!/usr/bin/env python3
"""Generate elaborating Lean RD summaries for EVM basic blocks.

Each output is ordinary Lean source: every summary starts from an ``RD`` cursor
and stacks the framework's opcode lemmas.  ``--shard-size`` spreads summaries
across independently importable files. Deterministic blocks expose exact final
step/gas counters and also get a packed sibling summary whose final step/gas
counters and active-word count are existential. Blocks containing warm/cold
operations existentially package the counters and keep stepping through the
remainder of the block.  Semantic side
conditions required by an opcode are lifted to hypotheses of the whole block
summary, so they do not interrupt symbolic execution.  Unsupported instructions
become explicit boundaries, with independently quantified summaries generated for
every maximal supported segment on either side.

Example:
  scripts/generate_rd_blocks.py contract.hex --name runtime \
    --code-term My.bytecode --bytecode-import My.Bytecode --output RuntimeBlocks.lean
  This also writes a compact theorem index to RuntimeBlocks.index by default.

For creation bytecode, ``--creation-code`` treats ``--code-term`` as the fixed
compiler-produced prefix.  Every summary quantifies an arbitrary ``tail`` and
runs over ``codeTerm ++ tail``; instruction decodes and jump destinations are
lifted from the fixed prefix.

For runtime immutables, pass an imported Lean layout with
``--layout-term MyContract.immutableLayout`` and ``--import MyContract.Immutables``.
The generator evaluates that layout's sites through Lean and checks that they
are complete PUSH20 or PUSH32 payloads in the template. Generated modules refer
to the imported layout and quantify a ``String → UInt256`` value map. PUSH20
sites use the word's low 20 bytes; PUSH32 sites use the whole word. This mode
does not model arbitrary byte patches within the instruction stream.
``--runtime-suffix`` is a separate mode that quantifies arbitrary bytes appended
to the template, as in Vyper's immutable scheme. Its summaries execute
``template ++ suffix``. Only instructions entirely inside the fixed template
receive summaries; suffix bytes still affect CODECOPY and CODESIZE.
Build the imported Lean modules before running this mode.

With ``--disassembly <M>.Bytecode`` (the contract's bytecode file, see ``gen_bytecode.py``)
the decode fact of each rule comes from the disassembly instead of a decoding tactic, and a
jump to a literal ``JUMPDEST`` needs no ``hvalid`` hypothesis.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
import tempfile
from dataclasses import dataclass, replace
from pathlib import Path
from typing import Iterable

from bytecode_io import parse_bytecode_text, read_bytecode, read_bytecode_file


ROOT = Path(__file__).resolve().parent.parent
TERMINATORS = {0x00, 0x56, 0x57, 0xF3, 0xFD, 0xFE, 0xFF}
MAX_SUMMARY_INSTRUCTIONS = 64


@dataclass(frozen=True)
class Instruction:
    pc: int
    opcode: int
    name: str
    width: int = 0
    argument: int | None = None
    complete: bool = True

    @property
    def size(self) -> int:
        return self.width + 1


def push_const_zero(ins: Instruction) -> bool:
    return 0x60 <= ins.opcode <= 0x7F and ins.argument == 0


def zero_push(ins: Instruction) -> bool:
    return ins.opcode == 0x5F or push_const_zero(ins)


def match_return_data_copy_full(
    run: list[Instruction], start: int,
) -> bool:
    """Recognize a full copy whose zero offset and size discharge the bounds check."""
    if start < 0 or start + 4 > len(run):
        return False
    first, second, third, fourth = run[start:start + 4]
    return (first.opcode == 0x3D and fourth.opcode == 0x3E
            and zero_push(second) and (zero_push(third) or third.opcode == 0x80))


NAMES = {
    0x00: "stop", 0x01: "add", 0x02: "mul", 0x03: "sub", 0x04: "div", 0x06: "mod",
    0x0A: "exp", 0x10: "lt", 0x11: "gt", 0x12: "slt", 0x13: "sgt",
    0x14: "eq", 0x15: "iszero", 0x16: "and", 0x17: "or", 0x18: "xor",
    0x19: "not", 0x1B: "shl", 0x1C: "shr", 0x20: "keccak256",
    0x05: "sdiv", 0x30: "address", 0x33: "caller", 0x34: "callvalue", 0x35: "calldataload",
    0x36: "calldatasize", 0x37: "calldatacopy", 0x38: "codesize",
    0x39: "codecopy", 0x3B: "extcodesize", 0x3D: "returndatasize",
    0x3E: "returndatacopy", 0x42: "timestamp", 0x43: "number",
    0x44: "prevrandao", 0x45: "gaslimit", 0x46: "chainid", 0x49: "blobhash",
    0x50: "pop", 0x51: "mload", 0x52: "mstore", 0x53: "mstore8", 0x54: "sload",
    0x55: "sstore", 0x56: "jump", 0x57: "jumpi", 0x5A: "gas",
    0x5C: "tload", 0x5D: "tstore",
    0x08: "addmod", 0x09: "mulmod", 0x0B: "signextend", 0x1A: "byte", 0x1D: "sar",
    0x1E: "clz",
    0x31: "balance", 0x3F: "extcodehash", 0x40: "blockhash", 0x48: "basefee",
    0x5E: "mcopy", 0xA0: "log0",
    0x5B: "jumpdest", 0x5F: "push0", 0xA1: "log1", 0xA2: "log2", 0xA3: "log3",
    0xA4: "log4", 0xF1: "call", 0xF3: "return", 0xFA: "staticcall",
    0xFD: "revert", 0xFE: "invalid", 0xFF: "selfdestruct",
}


def opcode_name(op: int) -> str:
    if 0x60 <= op <= 0x7F:
        return f"push{op - 0x5F}"
    if 0x80 <= op <= 0x8F:
        return f"dup{op - 0x7F}"
    if 0x90 <= op <= 0x9F:
        return f"swap{op - 0x8F}"
    return NAMES.get(op, f"unsupported_{op:02x}")


def lean_operation(ins: Instruction) -> str:
    """The Lean constructor for a supported decoded opcode."""
    if 0x60 <= ins.opcode <= 0x7F:
        return f".Push .PUSH{ins.width}"
    return f".{opcode_name(ins.opcode).upper()}"


def lean_decode_arg(ins: Instruction) -> str:
    """The decoded immediate, if any, for a complete supported instruction."""
    if 0x60 <= ins.opcode <= 0x7F:
        assert ins.argument is not None
        return f"some ({u256_nat(ins.argument)}, {ins.width})"
    return "none"


def validate_immutable_sites(raw: object, code: bytes) -> dict[int, tuple[int, str]]:
    """Validate complete PUSH20/PUSH32 payload sites and return widths and keys."""
    if not isinstance(raw, list):
        raise ValueError("Lean immutable layout must contain a sites list")
    starts = {ins.pc + 1: ins.width for ins in disassemble(code)
              if ins.opcode in (0x73, 0x7F) and ins.complete}
    sites: dict[int, tuple[int, str]] = {}
    for entry in raw:
        if not isinstance(entry, dict):
            raise ValueError("each immutable site must be an object")
        off, length, key = entry.get("offset"), entry.get("length"), entry.get("key")
        if type(off) is not int or not isinstance(key, str) or not key:
            raise ValueError("immutable sites require an integer offset and nonempty key")
        if type(length) is not int or length not in (20, 32):
            raise ValueError(f"immutable site {off} must have length 20 or 32")
        if off in sites or starts.get(off) != length:
            raise ValueError(f"immutable site {off} is repeated or is not a PUSH{length} payload")
        if any(not (off + length <= previous or previous + prev_width <= off)
               for previous, (prev_width, _) in sites.items()):
            raise ValueError(f"immutable site {off} overlaps another site")
        sites[off] = (length, key)
    return sites


def read_lean_layout(layout_term: str, imports: list[str], code: bytes) -> dict[int, tuple[int, str]]:
    """Evaluate one imported Lean Layout, then validate its sites against bytecode."""
    source = ["import Reasoning.Immutables", *(f"import {module}" for module in imports),
              "open Lean Reasoning.Immutables",
              "#eval show IO Unit from do",
              f"  let sites := ({layout_term} : Layout).sites.map fun (off, width, key) =>",
              '    Json.mkObj [("offset", toJson off), ("length", toJson width), ("key", toJson key)]',
              '  IO.println ("IMMUTABLE_LAYOUT_JSON=" ++ (toJson sites).compress)', ""]
    with tempfile.TemporaryDirectory(prefix="equivm-layout-") as directory:
        probe = Path(directory) / "ReadImmutableLayout.lean"
        probe.write_text("\n".join(source), encoding="utf-8")
        try:
            result = subprocess.run(
                ["lake", "env", "lean", str(probe)],
                cwd=Path(__file__).resolve().parent.parent,
                text=True, capture_output=True, check=False, timeout=120,
            )
        except (OSError, subprocess.TimeoutExpired) as error:
            raise ValueError(f"could not evaluate Lean immutable layout: {error}") from error
    if result.returncode != 0:
        raise ValueError(f"could not evaluate Lean immutable layout:\n{result.stderr or result.stdout}")
    prefix = "IMMUTABLE_LAYOUT_JSON="
    lines = [line[len(prefix):] for line in result.stdout.splitlines()
             if line.startswith(prefix)]
    if len(lines) != 1:
        raise ValueError("Lean immutable layout evaluation produced no unique sites list")
    try:
        return validate_immutable_sites(json.loads(lines[0]), code)
    except json.JSONDecodeError as error:
        raise ValueError("Lean immutable layout evaluation produced invalid JSON") from error


def disassemble(code: bytes) -> list[Instruction]:
    out: list[Instruction] = []
    pc = 0
    while pc < len(code):
        op = code[pc]
        width = op - 0x5F if 0x60 <= op <= 0x7F else 0
        data = code[pc + 1:pc + 1 + width]
        complete = len(data) == width
        if not complete:
            data = data + bytes(width - len(data))
        out.append(Instruction(pc, op, opcode_name(op), width,
                               int.from_bytes(data, "big") if width else None, complete))
        pc += 1 + width
    return out


def blocks(instructions: list[Instruction]) -> list[list[Instruction]]:
    if not instructions:
        return []
    starts = {instructions[0].pc}
    for i, ins in enumerate(instructions):
        if ins.opcode == 0x5B:
            starts.add(ins.pc)
        if ins.opcode in TERMINATORS and i + 1 < len(instructions):
            starts.add(instructions[i + 1].pc)
    result: list[list[Instruction]] = []
    current: list[Instruction] = []
    for ins in instructions:
        if current and ins.pc in starts:
            result.append(current)
            current = []
        current.append(ins)
        if ins.opcode in TERMINATORS:
            result.append(current)
            current = []
    if current:
        result.append(current)
    return result


def strip_solidity_metadata(code: bytes) -> bytes:
    """Remove a standard length-suffixed solc CBOR metadata map for block discovery.

    The full byte array is still emitted/referenced in theorem statements and decode proofs.
    """
    if len(code) < 3:
        return code
    metadata_length = int.from_bytes(code[-2:], "big")
    start = len(code) - metadata_length - 2
    if start < 0 or start >= len(code) - 2:
        return code
    # CBOR major type 5 (map), including the indefinite-length map marker.
    if code[start] & 0xE0 != 0xA0:
        return code
    return code[:start]


def lean_ident(value: str) -> str:
    ident = re.sub(r"[^A-Za-z0-9_]", "_", value)
    if not ident or ident[0].isdigit():
        ident = "rd_" + ident
    return ident


def u256_nat(value: int) -> str:
    return f"(UInt256.ofNat {value})"


WORD32 = "(⟨32⟩ : UInt256)"
WORD1 = "(⟨1⟩ : UInt256)"
WORD0 = "(⟨0⟩ : UInt256)"


def is_static_word(term: str) -> bool:
    return re.fullmatch(r"\(UInt256\.ofNat [0-9]+\)", term) is not None


def stack_term(values: list[str]) -> str:
    return "R" if not values else "(" + " :: ".join(values + ["R"]) + ")"


@dataclass(frozen=True)
class LeanParam:
    name: str
    typ: str


def term_mentions_name(term: str, name: str) -> bool:
    return re.search(rf"(?<![\w']){re.escape(name)}(?![\w'])", term) is not None


def final_value_param_specs(summary: Summary, creation_code: bool,
                            immutable_code: bool = False,
                            runtime_suffix: bool = False) -> list[LeanParam]:
    specs: list[LeanParam] = []
    if creation_code:
        specs.append(LeanParam("tail", "ByteArray"))
    if immutable_code:
        specs.append(LeanParam("immWords", "String → UInt256"))
    if runtime_suffix:
        specs.append(LeanParam("suffix", "ByteArray"))
    specs.extend([
        LeanParam("ee", "ExecutionEnv"),
        LeanParam("g", "Sat256"),
        LeanParam("s0", "State"),
        LeanParam("mem", "ByteArray"),
        LeanParam("aw", "UInt256"),
        LeanParam("rdata", "ByteArray"),
        LeanParam("σ", "AccountMap"),
        LeanParam("k", "ℕ"),
        LeanParam("C", "ℕ"),
    ])
    specs.extend(LeanParam(name, "UInt256") for name in summary.stack_in)
    specs.append(LeanParam("R", "List UInt256"))
    specs.extend(LeanParam(name, "UInt256") for name in summary.existential_words)
    return specs


def final_value_deps(term: str, specs: list[LeanParam],
                     code_dep_names: tuple[str, ...] = ()) -> list[LeanParam]:
    return [spec for spec in specs
            if term_mentions_name(term, spec.name)
            or ("__CODE__" in term and spec.name in code_dep_names)]


def render_def_params(deps: list[LeanParam]) -> str:
    return "".join(f" {{{dep.name} : {dep.typ}}}" for dep in deps)


def render_def_app(name: str, deps: list[LeanParam]) -> str:
    if not deps:
        return name
    args = " ".join(f"({dep.name} := {dep.name})" for dep in deps)
    return f"({name} {args})"


@dataclass(frozen=True)
class FinalValueDefs:
    lines: list[str]
    stack: str
    memory: str


def render_final_value_defs(base_name: str, summary: Summary, effective_code_term: str,
                            creation_code: bool, immutable_code: bool = False,
                            runtime_suffix: bool = False) -> FinalValueDefs:
    specs = final_value_param_specs(summary, creation_code, immutable_code, runtime_suffix)
    stack_name = f"{base_name}_stack"
    memory_name = f"{base_name}_memory"
    raw_input_stack_body = stack_term(summary.stack_in)
    raw_stack_body = stack_term(summary.stack_out)
    raw_memory_body = summary.mem
    stack_body = raw_stack_body.replace("__CODE__", effective_code_term)
    memory_body = raw_memory_body.replace("__CODE__", effective_code_term)
    code_dep_names = (("tail",) if creation_code else
                      ("suffix",) if runtime_suffix else
                      ("immWords",) if immutable_code else ())
    stack_deps = final_value_deps(raw_stack_body, specs, code_dep_names)
    memory_deps = final_value_deps(raw_memory_body, specs, code_dep_names)

    lines: list[str] = []
    stack_ref = stack_body
    memory_ref = memory_body
    if raw_stack_body != raw_input_stack_body:
        lines.extend([
            f"/-- Final stack for bytecode block summary `{base_name}`. -/",
            f"def {stack_name}{render_def_params(stack_deps)} : List UInt256 :=",
            f"  {stack_body}",
        ])
        stack_ref = render_def_app(stack_name, stack_deps)
    if raw_memory_body != "mem":
        if lines:
            lines.append("")
        lines.extend([
            f"/-- Final memory for bytecode block summary `{base_name}`. -/",
            f"def {memory_name}{render_def_params(memory_deps)} : ByteArray :=",
            f"  {memory_body}",
        ])
        memory_ref = render_def_app(memory_name, memory_deps)
    return FinalValueDefs(
        lines,
        stack_ref,
        memory_ref,
    )


def summary_name(prefix: str, block: list[Instruction], branch: str | None) -> str:
    suffix = ""
    if branch == "taken":
        suffix = "_taken"
    elif branch == "fallthrough":
        suffix = "_fallthrough"
    return f"{prefix}_block_{block[0].pc}{suffix}"


@dataclass(frozen=True)
class GeneratedUnit:
    text: str
    theorem_names: tuple[str, ...] = ()
    pcs: tuple[int, ...] = ()


@dataclass(frozen=True)
class IndexEntry:
    theorem: str
    file: str
    start_line: int
    end_line: int
    pcs: tuple[int, ...]


Unit = str | GeneratedUnit


def unit_text(unit: Unit) -> str:
    return unit.text if isinstance(unit, GeneratedUnit) else unit


# (minimum stack depth before the opcode, pop count, push count)
def stack_shape(ins: Instruction) -> tuple[int, int, int]:
    op = ins.opcode
    if op in {0x00, 0x5B, 0xFE}:
        return (0, 0, 0)
    if op == 0x5F or 0x60 <= op <= 0x7F or op in {
        0x30, 0x33, 0x34, 0x36, 0x38, 0x3D, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48, 0x5A,
    }:
        return (0, 0, 1)
    if 0x80 <= op <= 0x8F:
        depth = op - 0x7F
        return (depth, 0, 1)
    if 0x90 <= op <= 0x9F:
        depth = op - 0x8F + 1
        return (depth, 0, 0)
    if op in {0x15, 0x19, 0x1E, 0x31, 0x35, 0x3B, 0x3F, 0x40, 0x51, 0x54, 0x5C}:
        return (1, 1, 1)
    if op in {0x50, 0x56}:
        return (1, 1, 0)
    if op in {0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x0A, 0x0B, 0x10, 0x11, 0x12, 0x13,
              0x14, 0x16, 0x17, 0x18, 0x1A, 0x1B, 0x1C, 0x1D, 0x20}:
        return (2, 2, 1)
    if op in {0x08, 0x09}:
        return (3, 3, 1)
    if op in {0x52, 0x53, 0x55, 0x57, 0x5D, 0xA0, 0xF3, 0xFD}:
        return (2, 2, 0)
    if op in {0x37, 0x39, 0x3E, 0x5E}:
        return (3, 3, 0)
    if op == 0xA1:
        return (3, 3, 0)
    if op == 0xA2:
        return (4, 4, 0)
    if op == 0xA3:
        return (5, 5, 0)
    if op == 0xA4:
        return (6, 6, 0)
    raise ValueError(f"no RD stepper for opcode 0x{op:02x} ({ins.name}) at pc {ins.pc}")


def required_input_depth(block: list[Instruction]) -> int:
    height = 0
    required = 0
    for ins in block:
        need, pops, pushes = stack_shape(ins)
        required = max(required, need - height)
        height += pushes - pops
    return required


def instruction_is_supported(ins: Instruction) -> bool:
    """Whether ``simulate`` has an RD stepper for this instruction."""
    if not ins.complete:
        return False
    try:
        stack_shape(ins)
        return True
    except ValueError:
        return False


def supported_segments(block: list[Instruction]) -> list[list[Instruction] | Instruction]:
    """Split a basic block into supported runs and unsupported singleton boundaries."""
    result: list[list[Instruction] | Instruction] = []
    current: list[Instruction] = []
    for ins in block:
        if instruction_is_supported(ins):
            current.append(ins)
        else:
            if current:
                result.append(current)
                current = []
            result.append(ins)
    if current:
        result.append(current)
    return result


def bounded_supported_segments(
    block: list[Instruction], max_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
) -> list[list[Instruction] | Instruction]:
    """Split supported runs without cutting through a full return-data copy."""
    if max_instructions <= 0:
        raise ValueError("max summary instruction count must be positive")
    result: list[list[Instruction] | Instruction] = []
    for piece in supported_segments(block):
        if isinstance(piece, Instruction):
            result.append(piece)
            continue
        start = 0
        while start < len(piece):
            end = min(start + max_instructions, len(piece))
            if end < len(piece):
                crossing = [i for i in range(start, end)
                            if match_return_data_copy_full(piece, i)
                            and i + 4 > end]
                if crossing:
                    end = min(crossing)
            if end == start:
                end = start + 4 if match_return_data_copy_full(piece, start) else start + max_instructions
            result.append(piece[start:end])
            start = end
    return result


BINOPS = {
    0x01: lambda a, b: f"({a} + {b})",
    0x02: lambda a, b: f"(UInt256.mul {a} {b})",
    0x03: lambda a, b: f"(UInt256.sub {a} {b})",
    0x04: lambda a, b: f"(UInt256.div {a} {b})",
    0x05: lambda a, b: f"(UInt256.sdiv {a} {b})",
    0x06: lambda a, b: f"(UInt256.mod {a} {b})",
    0x0A: lambda a, b: f"(UInt256.exp {a} {b})",
    0x10: lambda a, b: f"(UInt256.lt {a} {b})",
    0x11: lambda a, b: f"(UInt256.gt {a} {b})",
    0x12: lambda a, b: f"(UInt256.slt {a} {b})",
    0x13: lambda a, b: f"(UInt256.sgt {a} {b})",
    0x14: lambda a, b: f"(UInt256.eq {a} {b})",
    0x16: lambda a, b: f"(UInt256.land {a} {b})",
    0x17: lambda a, b: f"(UInt256.lor {a} {b})",
    0x18: lambda a, b: f"(UInt256.xor {a} {b})",
    0x1B: lambda a, b: f"(UInt256.shiftLeft {b} {a})",
    0x1C: lambda a, b: f"(UInt256.shiftRight {b} {a})",
    0x0B: lambda a, b: f"(UInt256.signextend {a} {b})",
    0x1A: lambda a, b: f"(UInt256.byteAt {a} {b})",
    0x1D: lambda a, b: f"(UInt256.sar {a} {b})",
}


STATIC_COST = {
    0x00: 0, 0x01: 3, 0x02: 5, 0x03: 3, 0x04: 5, 0x05: 5, 0x06: 5, 0x10: 3, 0x11: 3,
    0x12: 3, 0x13: 3, 0x14: 3, 0x15: 3, 0x16: 3, 0x17: 3, 0x18: 3,
    0x19: 3, 0x1B: 3, 0x1C: 3, 0x30: 2, 0x33: 2, 0x34: 2, 0x35: 3,
    0x36: 2, 0x38: 2, 0x3D: 2, 0x42: 2, 0x43: 2, 0x44: 2, 0x45: 2,
    0x46: 2, 0x50: 2,
    0x56: 8, 0x57: 10, 0x5A: 2, 0x5B: 1, 0x5F: 2,
    0x08: 8, 0x09: 8, 0x0B: 5, 0x1A: 3, 0x1D: 3, 0x1E: 5, 0x40: 20, 0x48: 2,
}


def block_cost(costs: Iterable[str | int]) -> str:
    numeric = 0
    symbolic: list[str] = []
    for cost in costs:
        if isinstance(cost, int):
            numeric += cost
        else:
            symbolic.append(cost)
    terms = ([str(numeric)] if numeric else []) + symbolic
    return "0" if not terms else " + ".join(f"({term})" for term in terms)


@dataclass(frozen=True)
class Step:
    """One line of the rule chain.

    The line has the placeholder ``__DEC__`` for the decode fact and ``__VALID__`` for the proof
    that a jump target is valid.  ``decode`` and ``valid`` are what goes there without a
    disassembly: a decoding tactic and the ``hvalid`` hypothesis.  ``guard`` is the hypothesis
    that bounds a RETURNDATACOPY, and ``gas_hint`` the gas counter before a GAS, if it is exact.
    """
    rule: str
    decode: str = ""
    valid: str | None = None
    guard: str | None = None
    gas_hint: str | None = None


@dataclass
class Summary:
    stack_in: list[str]
    stack_out: list[str]
    mem: str
    aw: str
    world_map: str
    pc: str
    costs: list[str | int]
    proof: list[str]
    existential_counters: bool
    terminal: str | None
    extra_hypotheses: list[tuple[str, str]]
    branch: str | None
    max_stack_prefix: int
    existential_words: list[str]
    last_cursor: str
    codecopies: list[tuple[str, str, str, str, str]]
    mloads: list[tuple[str, str, str]]
    word_writes: list[tuple[str, str, str, str]]
    return_window: tuple[str, str, str] | None
    # one per line of ``proof``
    steps: list[Step]
    # the jump target, if it is a literal
    jump_target: int | None
    # the log series at the end of the block, `logs` at its start
    logs: str = "logs"


def simulate(block: list[Instruction], branch: str | None,
                      decode_proof: str = "(by native_decide)",
             creation_prefix: str | None = None,
             immutable_sites: dict[int, tuple[int, str]] | None = None,
             runtime_suffix: bool = False) -> Summary:
    depth = required_input_depth(block)
    initial = [f"x{i}" for i in range(depth)]
    stack = initial.copy()
    mem = "mem"
    aw = "aw"
    world_map = "σ"
    logs = "logs"
    pc = u256_nat(block[0].pc)
    costs: list[str | int] = []
    proof: list[str] = []
    existential = False
    terminal: str | None = None
    extra_hypotheses: list[tuple[str, str]] = []
    rno = 0
    max_stack_prefix = len(stack)
    existential_words: list[str] = []
    codecopies: list[tuple[str, str, str, str, str]] = []
    mloads: list[tuple[str, str, str]] = []
    word_writes: list[tuple[str, str, str, str]] = []
    return_window: tuple[str, str, str] | None = None
    steps: list[Step] = []
    jump_target: int | None = None
    steps_done = 0
    full_copy_pcs = {
        block[i + 3].pc for i in range(len(block) - 3)
        if match_return_data_copy_full(block, i)
    }

    def require(name: str, proposition: str) -> str:
        """Add an opcode side condition to the enclosing block theorem.

        A repeated named condition (currently ``hperm``) is shared by every
        instruction that needs it.  Per-instruction conditions use fresh names.
        Returning the name keeps the generated step invocation tied to the
        hypothesis introduced in the theorem statement.
        """
        existing = next((term for hyp, term in extra_hypotheses if hyp == name), None)
        if existing is not None:
            if existing != proposition:
                raise ValueError(f"conflicting block hypothesis {name}")
            return name
        extra_hypotheses.append((name, proposition))
        return name

    def emit(line: str, rule: str, **fields: str) -> None:
        """Append a line of the rule chain and its ``Step``."""
        proof.append(line)
        steps.append(Step(rule, legacy_decode, **fields))

    def next_r() -> tuple[str, str]:
        nonlocal rno
        before = f"r{rno}"
        rno += 1
        return before, f"r{rno}"

    def valid_jump(dest: str) -> str:
        """Return the proof term used by JUMP/JUMPI.

        Creation summaries ask callers for membership in the fixed prefix's
        jump table, then lift that fact to the actual prefix-plus-tail code.
        Runtime summaries retain their existing full-code hypothesis.
        """
        nonlocal jump_target
        jump_target = static_word_value(dest) if is_static_word(dest) else None
        if creation_prefix is None:
            return require("hvalid", f"(D_J __CODE__ 0).contains {dest} = true")
        valid = require(
            "hvalid", f"(D_J {creation_prefix} 0).contains {dest} = true"
        )
        return f"(j tail {dest} {valid})"

    index = 0
    narrow_sites = immutable_sites is not None and any(
        width == 20 for width, _ in immutable_sites.values())
    while index < len(block):
        ins = block[index]
        op = ins.opcode
        before, after = next_r()
        decode = decode_proof
        if runtime_suffix:
            decode = (
                "(by append_decode(__TEMPLATE__, suffix, "
                f"(⟨{ins.pc}⟩ : UInt256), {lean_operation(ins)}, "
                f"{lean_decode_arg(ins)}))"
            )
        elif immutable_sites is not None:
            if ins.pc + 1 in immutable_sites:
                decode = (
                    "(by\n"
                    f"    conv_lhs => arg 2; change (⟨{ins.pc}⟩ : UInt256)\n"
                    f"    exact immutableDecode_{ins.pc} immWords)"
                )
            else:
                decode = (
                    f"(by {'immutable_decode_n' if narrow_sites else 'immutable_decode'}(__LAYOUT__, __TEMPLATE__, immWords, "
                    f"(⟨{ins.pc}⟩ : UInt256), UInt8.ofNat {ins.opcode}, "
                    f"{lean_operation(ins)}, {lean_decode_arg(ins)}, "
                    "immutableLayout_inBounds, immutableTemplate_size64))"
                )
        # the decode fact is filled in by `chain_lines`
        legacy_decode, decode = decode, "__DEC__"
        ov = "(by evm_ov)"
        step_pc = ins.size

        if op == 0x5F:
            stack.insert(0, WORD0)
            emit(f"  have {after} := {before}.push0 {decode} {ov}", "push0")
        elif 0x60 <= op <= 0x7F:
            assert ins.argument is not None
            value = (f"(immWords {json.dumps(immutable_sites[ins.pc + 1][1])})"
                     if immutable_sites is not None and ins.pc + 1 in immutable_sites
                     else u256_nat(ins.argument))
            if narrow_sites and immutable_sites is not None \
                    and ins.pc + 1 in immutable_sites:
                value = f"(Layout.siteWord {ins.width} {value})"
            stack.insert(0, value)
            if ins.width in {1, 2, 4, 20}:
                rule = f"push{ins.width}"
                call = f"{before}.{rule} {value} {decode} {ov}"
            else:
                rule = "pushConst"
                call = (
                    f"{before}.pushConst {value} (width := {ins.width}) "
                    f"(op := .PUSH{ins.width}) (by decide) {decode} {ov}"
                )
            emit(f"  have {after} := {call}", rule)
        elif 0x80 <= op <= 0x8F:
            n = op - 0x7F
            stack.insert(0, stack[n - 1])
            emit(f"  have {after} := {before}.dup{n} {decode} {ov}", f"dup{n}")
        elif 0x90 <= op <= 0x9F:
            n = op - 0x8F
            stack[0], stack[n] = stack[n], stack[0]
            emit(f"  have {after} := {before}.swap{n} {decode} {ov}", f"swap{n}")
        elif op in BINOPS:
            a, b = stack.pop(0), stack.pop(0)
            stack.insert(0, BINOPS[op](a, b))
            emit(f"  have {after} := {before}.{ins.name} {decode} {ov}", ins.name)
        elif op == 0x15:
            a = stack.pop(0)
            stack.insert(0, f"(UInt256.isZero {a})")
            emit(f"  have {after} := {before}.iszero {decode} {ov}", "iszero")
        elif op == 0x19:
            a = stack.pop(0)
            stack.insert(0, f"(UInt256.lnot {a})")
            emit(f"  have {after} := {before}.not {decode} {ov}", "not")
        elif op == 0x1E:
            # EIP-7939: before Osaka `0x1e` is an invalid instruction, so the summary
            # holds only for environments at Osaka or later.
            a = stack.pop(0)
            stack.insert(0, f"(UInt256.clz {a})")
            fork = require("hfork", "fork ≥ .osaka")
            emit(f"  have {after} := {before}.clz {fork} {decode} {ov}", "clz")
        elif op in {0x08, 0x09}:
            a, b, c = stack.pop(0), stack.pop(0), stack.pop(0)
            fn = "UInt256.addMod" if op == 0x08 else "UInt256.mulMod"
            stack.insert(0, f"({fn} {a} {b} {c})")
            emit(f"  have {after} := {before}.{ins.name} {decode} {ov}", ins.name)
        elif op == 0x50:
            stack.pop(0)
            emit(f"  have {after} := {before}.pop {decode} {ov}", "pop")
        elif op in {0x30, 0x33, 0x34, 0x36, 0x38, 0x3D, 0x42, 0x43, 0x44, 0x45, 0x46, 0x48}:
            pushed = {
                0x30: "(UInt256.ofNat ee.codeOwner.val)",
                0x33: "(UInt256.ofNat ee.source.val)",
                0x34: "ee.weiValue",
                0x36: "(UInt256.ofNat ee.calldata.size)",
                0x38: "(UInt256.ofNat __CODE__.size)",
                0x3D: "(UInt256.ofNat rdata.size)",
                0x42: "(UInt256.ofNat ee.header.timestamp)",
                0x43: "(UInt256.ofNat ee.header.number)",
                0x44: "ee.header.prevRandao",
                0x45: "(UInt256.ofNat ee.header.gasLimit)",
                0x46: "(UInt256.ofNat Ethereum.chainId)",
                0x48: "(UInt256.ofNat ee.header.baseFeePerGas)",
            }[op]
            stack.insert(0, pushed)
            emit(f"  have {after} := {before}.{ins.name} {decode} {ov}", ins.name)
        elif op == 0x35:
            a = stack.pop(0)
            stack.insert(0, f"(uInt256OfByteArray (ee.calldata.readBytes {a}.toNat 32))")
            emit(f"  have {after} := {before}.calldataload {decode} {ov}", "calldataload")
        elif op == 0x51:
            a = stack.pop(0)
            load = f"(memLoad {a} {mem})"
            mloads.append((a, mem, load))
            stack.insert(0, load)
            costs.append(f"memExpansionCost {aw} {a} {WORD32}")
            aw = f"(M {aw} {a} {WORD32})"
            emit(f"  have {after} := RD.genMload {before} {decode} {ov}", "genMload")
        elif op == 0x52:
            a, b = stack.pop(0), stack.pop(0)
            costs.append(f"memExpansionCost {aw} {a} {WORD32}")
            base = mem
            mem = f"({b}.toByteArray.write 0 {mem} {a}.toNat 32)"
            word_writes.append((b, a, base, mem))
            aw = f"(M {aw} {a} {WORD32})"
            emit(f"  have {after} := RD.genMstore {before} {decode} {ov}", "genMstore")
        elif op == 0x53:
            a, b = stack.pop(0), stack.pop(0)
            costs.append(f"memExpansionCost {aw} {a} {WORD1}")
            mem = f"((⟨#[UInt8.ofNat {b}.toNat]⟩ : ByteArray).write 0 {mem} {a}.toNat 1)"
            aw = f"(M {aw} {a} {WORD1})"
            emit(f"  have {after} := RD.genMstore8 {before} {decode} {ov}", "genMstore8")
        elif op == 0x20:
            a, b = stack.pop(0), stack.pop(0)
            stack.insert(0, f"(keccakWord {a} {b} {mem})")
            costs.append(f"memExpansionCost {aw} {a} {b}")
            costs.append(
                f"30 + 6 * (({b}.toNat + 31) / 32)"
            )
            aw = f"(M {aw} {a} {b})"
            emit(f"  have {after} := RD.genKeccak256 {before} {decode} {ov}", "genKeccak256")
        elif op in {0x37, 0x39}:
            a, b, c = stack.pop(0), stack.pop(0), stack.pop(0)
            source = "ee.calldata" if op == 0x37 else "__CODE__"
            base = mem
            mem = f"({source}.write {b}.toNat {base} {a}.toNat {c}.toNat)"
            if op == 0x39:
                codecopies.append((b, a, c, base, mem))
            costs.append(f"memExpansionCost {aw} {a} {c}")
            costs.append(f"3 + 3 * (({c}.toNat + 31) / 32)")
            aw = f"(M {aw} {a} {c})"
            rule = "genCalldatacopy" if op == 0x37 else "genCodecopy"
            emit(f"  have {after} := RD.{rule} {before} {decode} {ov}", rule)
        elif op == 0x5E:
            a, b, c = stack.pop(0), stack.pop(0), stack.pop(0)
            mem = f"({mem}.write {b}.toNat {mem} {a}.toNat {c}.toNat)"
            costs.append(f"mcopyExpansionCost {aw} {a} {b} {c}")
            costs.append(f"3 + 3 * (({c}.toNat + 31) / 32)")
            aw = f"(Mmcopy {aw} {a} {b} {c})"
            emit(f"  have {after} := RD.genMcopy {before} {decode} {ov}", "genMcopy")
        elif op == 0x3E:
            a, b, c = stack.pop(0), stack.pop(0), stack.pop(0)
            mem = f"(rdata.write {b}.toNat {mem} {a}.toNat {c}.toNat)"
            costs.append(f"memExpansionCost {aw} {a} {c}")
            costs.append(f"3 + 3 * (({c}.toNat + 31) / 32)")
            aw = f"(M {aw} {a} {c})"
            if ins.pc in full_copy_pcs:
                # `RETURNDATACOPY(0, 0, RETURNDATASIZE)`: the bound holds for any return data
                guard = "(returnDataCopyFullGuard rdata)"
                guard_name = (
                    "(by\n"
                    "    have hz : UInt256.ofNat 0 = (⟨0⟩ : UInt256) := by decide\n"
                    "    simpa only [hz] using returnDataCopyFullGuard rdata)"
                )
            else:
                guard = guard_name = require(
                    f"hguard{sum(name.startswith('hguard') for name, _ in extra_hypotheses)}",
                    f"{b}.toNat + {c}.toNat ≤ rdata.size",
                )
            emit(
                f"  have {after} := RD.genReturndatacopy {before} {decode} {guard_name} {ov}",
                "genReturndatacopy", guard=guard,
            )
        elif op == 0x54:
            slot = stack.pop(0)
            stack.insert(0, f"({world_map}.get? ee.codeOwner |>.option {WORD0} (fun ac => ac.storage.getD {slot} {WORD0}))")
            emit(f"  obtain ⟨_, _, {after}⟩ := RD.sload {before} {decode} {ov}", "sload")
            existential = True
        elif op == 0x55:
            slot, value = stack.pop(0), stack.pop(0)
            perm = require("hperm", "ee.perm = true")
            emit(f"  obtain ⟨_, _, {after}⟩ := RD.sstore {before} {perm} {decode} {ov}", "sstore")
            world_map = f"(sstoreAccountMap ee.codeOwner {world_map} {slot} {value})"
            existential = True
        elif op == 0x5C:
            slot = stack.pop(0)
            stack.insert(0, f"({world_map}.get? ee.codeOwner |>.option {WORD0} (fun ac => ac.tstorage.getD {slot} {WORD0}))")
            emit(f"  have {after} := {before}.tload {decode} {ov}", "tload")
        elif op == 0x5D:
            slot, value = stack.pop(0), stack.pop(0)
            perm = require("hperm", "ee.perm = true")
            world_map = f"(tstoreAccountMap ee.codeOwner {world_map} {slot} {value})"
            emit(f"  have {after} := {before}.tstore {perm} {decode} {ov}", "tstore")
        elif op == 0x3B:
            target = stack.pop(0)
            stack.insert(0, f"(extCodeSizeWord {world_map} {target})")
            emit(f"  obtain ⟨_, _, {after}⟩ := {before}.extcodesize {decode} {ov}", "extcodesize")
            existential = True
        elif op in {0x31, 0x3F}:
            target = stack.pop(0)
            word = "balanceWord" if op == 0x31 else "extCodeHashWord"
            stack.insert(0, f"({word} {world_map} {target})")
            emit(f"  obtain ⟨_, _, {after}⟩ := {before}.{ins.name} {decode} {ov}", ins.name)
            existential = True
        elif op == 0x40:
            n = stack.pop(0)
            stack.insert(0, f"(blockHashWord ee {n})")
            emit(f"  have {after} := {before}.blockhash {decode} {ov}", "blockhash")
        elif op == 0x5A:
            if existential:
                gas_word = f"gasWord{len(existential_words)}"
                existential_words.append(gas_word)
                stack.insert(0, gas_word)
                # Earlier warm/cold operations hide the current counter values
                # behind existential eliminations.  RD.gas still determines the
                # pushed word from that hidden C; leave the theorem's gas-word
                # witness for Lean to infer from the resulting cursor.
                emit(f"  have {after} := RD.genGas {before} {decode} {ov}", "genGas")
            else:
                cumulative = block_cost(costs)
                stack.insert(0, f"((g.subNat (C + ({cumulative}) + 2)).toUInt256)")
                hint = f"C + ({cumulative})"
                emit(
                    f"  have {after} := RD.genGas "
                    f"(RD.normalizeCounters (k' := k + {steps_done}) "
                    f"(C' := {hint}) {before} (by omega) (by omega)) "
                    f"{decode} {ov}",
                    "genGas", gas_hint=hint,
                )
        elif op == 0x5B:
            emit(f"  have {after} := {before}.jumpdest {decode} {ov}", "jumpdest")
        elif op == 0x56:
            dest = stack.pop(0)
            valid = valid_jump(dest)
            emit(f"  have {after} := {before}.jump {decode} __VALID__ {ov}", "jump", valid=valid)
            pc = dest
        elif op == 0x57:
            dest, cond = stack.pop(0), stack.pop(0)
            if branch == "taken":
                cond_hyp = require("hcond", f"{cond} ≠ {u256_nat(0)}")
                valid = valid_jump(dest)
                emit(f"  have {after} := {before}.jumpiT {decode} {cond_hyp} __VALID__ {ov}",
                     "jumpiT", valid=valid)
                pc = dest
            elif branch == "fallthrough":
                cond_hyp = require("hcond", f"{cond} = {u256_nat(0)}")
                emit(f"  have {after} := {before}.jumpiNT {decode} {cond_hyp} {ov}", "jumpiNT")
            else:
                raise AssertionError("JUMPI requires a branch")
        elif op == 0x00:
            emit(f"  exact {before}.stop {decode} {ov}", "stop")
            terminal = f"RDret fork __CODE__ g s0 {world_map} ByteArray.empty {logs}"
            break
        elif op == 0xFE:
            emit(f"  exact RD.invalid {before} {decode}", "invalid")
            terminal = "RDinvalid fork __CODE__ g s0"
            break
        elif op in {0xF3, 0xFD}:
            off, length = stack.pop(0), stack.pop(0)
            if op == 0xF3:
                return_window = (off, length, mem)
                emit(f"  exact RD.genRet {before} {decode} {ov}", "genRet")
                terminal = (
                    f"RDret fork __CODE__ g s0 {world_map} "
                    f"({mem}.readWithPadding {off}.toNat {length}.toNat) {logs}"
                )
            else:
                emit(f"  exact RD.genRev {before} {decode} {ov}", "genRev")
                terminal = "RDrev fork __CODE__ g s0"
            break
        elif op in {0xA0, 0xA1, 0xA2, 0xA3, 0xA4}:
            count = {0xA0: 2, 0xA1: 3, 0xA2: 4, 0xA3: 5, 0xA4: 6}[op]
            vals = [stack.pop(0) for _ in range(count)]
            off, length = vals[0], vals[1]
            perm = require("hperm", "ee.perm = true")
            costs.append(f"memExpansionCost {aw} {off} {length}")
            topics = count - 2
            costs.append(
                f"375 + 8 * {length}.toNat" if topics == 0
                else f"375 + 8 * {length}.toNat + {topics} * 375"
            )
            logs = (f"({logs}.push (logEntry ee #[{', '.join(vals[2:])}] "
                    f"{mem} {off} {length}))")
            aw = f"(M {aw} {off} {length})"
            rule = f"gen{ins.name.capitalize()}"
            emit(f"  have {after} := RD.{rule} {before} {decode} {perm} {ov}", rule)
        else:
            raise ValueError(f"no generator rule for {ins.name} at pc {ins.pc}")

        if op not in {0x0A, 0x20, 0x31, 0x37, 0x39, 0x3B, 0x3E, 0x3F, 0x51, 0x52, 0x53, 0x54,
                      0x55, 0x5C, 0x5D, 0x5E, 0xA0, 0xA1, 0xA2, 0xA3, 0xA4, 0xF3, 0xFD}:
            costs.append(3 if 0x60 <= op <= 0x9F else STATIC_COST.get(op, 0))
        elif op == 0x0A:
            # The exponent is the second popped operand; the generated RD rule carries this term.
            costs.append("expGasCost " + b)
        elif op in {0x51, 0x52, 0x53}:
            costs.append(3)
        elif op == 0x5C:
            costs.append("Ctload")
        elif op == 0x5D:
            costs.append("Ctstore")

        if op not in {0x56} and not (op == 0x57 and branch == "taken"):
            # Every instruction in a discovered block has a concrete byte offset.  Keep
            # fallthrough cursors canonical instead of accumulating a large UInt256 sum.
            pc = u256_nat(ins.pc + step_pc)

        max_stack_prefix = max(max_stack_prefix, len(stack))
        index += 1
        steps_done += 1

    return Summary(initial, stack, mem, aw, world_map, pc, costs, proof, existential,
                   terminal, extra_hypotheses, branch, max_stack_prefix, existential_words,
                   f"r{rno}", codecopies, mloads, word_writes, return_window, steps,
                   jump_target, logs)


@dataclass(frozen=True)
class Disassembly:
    """The disassembly of a contract, for generating rule chains.

    ``module`` is the namespace of the bytecode file (`<M>.Bytecode` or `<M>.CreationBytecode`)
    and ``import_module`` the Lean module to import, if it has a different name.  ``where`` maps
    the offset of an instruction to the offset of its section and its index in that section.
    """
    module: str
    where: dict[int, tuple[int, int]]
    # `tail` for creation code, `suffix` for a Vyper runtime, `None` if nothing follows the code
    tail: str | None = None
    # with a tail, sections from this offset on are not covered (`lim` in the bytecode file)
    limit: int | None = None
    # the number of complete instructions in the section at `limit` (see `decodes_last`)
    last_count: int = 0
    import_module: str | None = None

    @property
    def lean_import(self) -> str:
        return self.import_module or self.module

    @staticmethod
    def of(module: str, code: bytes, tail: str | None = None,
           import_module: str | None = None) -> "Disassembly":
        where = section_positions(code)
        limit = None
        last_count = 0
        if tail is not None:
            ends: dict[int, int] = {}
            for pc, (section, _) in where.items():
                op = code[pc]
                ends[section] = pc + 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
            limit = min((sec for sec, end in ends.items() if end > len(code)),
                        default=len(code) + 1)
            last_count = sum(1 for sec, _ in where.values() if sec == limit) - 1
        return Disassembly(module, where, tail, limit, last_count, import_module)


def lean_source(module: str) -> Path:
    """The source file of a module of this package."""
    return (ROOT / Path(*module.split("."))).with_suffix(".lean")


def disassembly_of_module(import_module: str, code: bytes,
                          tail: str | None = None) -> Disassembly:
    """The disassembly in the Lean module ``import_module``.  The namespace is read from the
    file, and is the module name if the file is not a bytecode file."""
    found = read_bytecode_file(lean_source(import_module))
    if found is not None and found.followed_by != tail:
        raise ValueError(f"the bytecode file {import_module} is followed by "
                         f"{found.followed_by!r}, the code mode by {tail!r}")
    return Disassembly.of(found.namespace if found else import_module, code, tail, import_module)


def directory_disassembly(directory: Path, module: str, code: bytes, creation: bool = False,
                          tail: str | None = None) -> Disassembly | None:
    """The disassembly of the runtime (`Bytecode.lean`) or creation code (`CreationBytecode.lean`)
    of a contract directory, or ``None`` if that file is missing or is not a bytecode file.
    ``tail`` has to match the file: creation code always has a `tail`, and a Vyper runtime with
    immutables has ``tail="suffix"``."""
    stem = "CreationBytecode" if creation else "Bytecode"
    found = read_bytecode_file(directory / f"{stem}.lean")
    if found is None:
        return None
    tail = "tail" if creation else tail
    if found.followed_by != tail:
        raise ValueError(f"{directory / stem}.lean is followed by {found.followed_by!r}, "
                         f"the code mode by {tail!r}")
    return Disassembly.of(found.namespace, code, tail, f"{module}.{stem}")


def bytecode_imports(directory: Path, module: str, creation: bool = False) -> list[str]:
    """The module of the directory's runtime (or creation) bytecode file, if the file exists."""
    stem = "CreationBytecode" if creation else "Bytecode"
    return [f"{module}.{stem}"] if (directory / f"{stem}.lean").exists() else []


def section_positions(code: bytes) -> dict[int, tuple[int, int]]:
    """Offset -> (section offset, index in section).  Sections start at 0 and at every JUMPDEST."""
    where: dict[int, tuple[int, int]] = {}
    pc = start = index = 0
    while pc < len(code):
        op = code[pc]
        if op == 0x5B and pc != 0:
            start, index = pc, 0
        where[pc] = (start, index)
        index += 1
        pc += 1 + (op - 0x5F if 0x60 <= op <= 0x7F else 0)
    return where


@dataclass(frozen=True)
class ChainFacts:
    """What the rule chain of a block takes from the disassembly.

    ``start`` is a proof of `Decodes code σ (UInt256.ofNat pc) is` for the first instruction of
    the block.  ``valid`` is a proof that the literal jump target is a valid jump destination, or
    ``None`` if the target is not a literal or does not start a section.
    """
    start: str
    valid: str | None


def chain_facts(block: list[Instruction], summary: Summary, disassembly: Disassembly | None,
                words: str) -> ChainFacts | None:
    """The facts for a block, or ``None`` if the disassembly does not cover it.  ``words`` is the
    argument of the bytecode file's theorems (` immWords`, ` tail` or ` suffix`)."""
    if disassembly is None or block[0].pc not in disassembly.where:
        return None
    section, index = disassembly.where[block[0].pc]
    decodes = f"{disassembly.module}.decodes_code{words} (t := {section}) rfl"
    if disassembly.limit is not None and section >= disassembly.limit:
        # the section that ends in a truncated push: only its complete instructions
        if section != disassembly.limit or index + len(block) > disassembly.last_count:
            return None
        decodes = f"{disassembly.module}.decodes_last{words}"
    # the block starts inside a section (a JUMPI fall-through, or a long block that was split)
    start = (decodes if index == 0 and not decodes.startswith(f"{disassembly.module}.decodes_last")
             else f"({decodes}).drop {index} {block[0].pc} rfl")
    valid = None
    target = summary.jump_target
    if target is not None and disassembly.where.get(target, (None, None))[1] == 0:
        # the target starts a section, so it is a JUMPDEST
        valid = f"({disassembly.module}.jumpdest_code{words} (t := {target}) rfl rfl)"
    return ChainFacts(start, valid)


def peel_step(ins: Instruction, step: Step) -> str:
    """The step past ``ins``: `next w rfl`, where `w` is its width.  `pushConst` states the width
    as `Nat.succ n`, so the step does too."""
    if 0x60 <= ins.opcode <= 0x7F:
        if step.rule == "pushConst":
            return f"next (Nat.succ {ins.width}) rfl"
        return f"next {ins.size} rfl"
    return "next 1 rfl"


def chain_lines(block: list[Instruction], summary: Summary, facts: ChainFacts | None,
                valid: str | None = None) -> list[str]:
    """The rule chain with its decode facts filled in.  With ``facts`` they come from the
    disassembly, one instruction at a time; otherwise from the decoding tactics.  ``valid``
    replaces the statement's ``hvalid`` in a JUMP/JUMPI."""
    lines = [f"  have d0 := {facts.start}"] if facts is not None else []
    for k, (line, step) in enumerate(zip(summary.proof, summary.steps)):
        line = line.replace("__DEC__", f"d{k}.head" if facts is not None else step.decode)
        if step.valid is not None:
            line = line.replace("__VALID__", valid or step.valid)
        lines.append(line)
        if facts is not None and k + 1 < len(summary.steps):
            lines.append(f"  have d{k + 1} := d{k}.{peel_step(block[k], step)}")
    return lines


def render_summary(prefix: str, code_term: str, block: list[Instruction], summary: Summary,
                   creation_code: bool = False,
                   creation_code_size: int | None = None,
                   immutable_sites: dict[int, tuple[int, str]] | None = None,
                   layout_term: str | None = None,
                   runtime_suffix: bool = False,
                   disassembly: Disassembly | None = None) -> str:
    name = summary_name(prefix, block, summary.branch)
    xs = " ".join(summary.stack_in)
    xbinder = f" {{{xs} : UInt256}}" if xs else ""
    tail_param = "{tail : ByteArray} " if creation_code else ""
    immutable_param = ("{immWords : String → UInt256} "
                       if immutable_sites is not None else "")
    suffix_param = "{suffix : ByteArray} " if runtime_suffix else ""
    params = (
        f"{tail_param}{immutable_param}{suffix_param}{{ee : ExecutionEnv}} {{g : Sat256}} {{s0 : State}} {{mem : ByteArray}} "
        f"{{aw : UInt256}} {{rdata : ByteArray}} "
        f"{{σ : AccountMap}} "
        f"{{k C : ℕ}}{xbinder} {{R : List UInt256}}"
    )
    effective_code_term = (f"({code_term} ++ suffix)"
                           if runtime_suffix else
                           f"({layout_term}.{'runtimeN' if any(width == 20 for width, _ in immutable_sites.values()) else 'runtime'} {code_term} immWords)"
                           if immutable_sites is not None else
                           f"({code_term} ++ tail)" if creation_code else code_term)
    assumptions: list[str] = []
    if any(ins.opcode != 0xFE for ins in block):
        assumptions.append(f"(hstack : R.length + {summary.max_stack_prefix} ≤ 1024)")
    assumptions.extend(
        f"({name} : {term.replace('__CODE__', effective_code_term).replace('__TEMPLATE__', code_term)})"
        for name, term in summary.extra_hypotheses
    )

    input_rd = (
        f"RD fork {effective_code_term} ee g s0 {u256_nat(block[0].pc)} {stack_term(summary.stack_in)} "
        f"mem aw rdata σ k C logs"
    )
    assumptions.append(f"(h : {input_rd})")

    final_defs: FinalValueDefs | None = None
    if summary.terminal:
        result = summary.terminal
    else:
        final_defs = render_final_value_defs(name, summary, effective_code_term,
                                             creation_code, immutable_sites is not None,
                                             runtime_suffix)
        result_rd = (
            f"RD fork {effective_code_term} ee g s0 {summary.pc} {final_defs.stack} "
            f"{final_defs.memory} {summary.aw} rdata {summary.world_map}"
        )
        if summary.existential_counters:
            word_binders = "" if not summary.existential_words else (
                "(" + " ".join(summary.existential_words) + " : UInt256) "
            )
            result = f"∃ {word_binders}(k' C' : ℕ), {result_rd} k' C' {summary.logs}"
        else:
            result = (
                f"{result_rd} (k + {len(block)}) "
                f"(C + ({block_cost(summary.costs)})) {summary.logs}"
            )
    result = result.replace("__CODE__", effective_code_term)

    words = (f" {disassembly.tail}" if disassembly is not None and disassembly.tail
             else " immWords" if immutable_sites is not None else "")
    facts = chain_facts(block, summary, disassembly, words)
    if facts is not None and facts.valid is not None:
        # the literal jump target is looked up in the disassembly
        assumptions = [a for a in assumptions if not a.startswith("(hvalid :")]
        summary = replace(summary, extra_hypotheses=[
            (hyp, term) for hyp, term in summary.extra_hypotheses if hyp != "hvalid"])

    lines = []
    if final_defs is not None:
        lines.extend(final_defs.lines)
        if final_defs.lines:
            lines.append("")
    lines.extend([
        f"/-- Automatically generated RD summary for bytecode block at pc {block[0].pc}. -/",
        f"theorem {name} {params}",
    ])
    lines.extend(f"    {a}" for a in assumptions)
    lines.append(f"    : {result} := by")
    lines.append("  let r0 := h")
    proof = chain_lines(block, summary, facts, facts.valid if facts is not None else None)
    if creation_code and any("hcreationCodeSize" in line for line in proof):
        if creation_code_size is None:
            raise ValueError("creation code size is required in creation mode")
        lines.append(
            f"  have hcreationCodeSize : {code_term}.size = {creation_code_size} := "
            "by native_decide"
        )
    lines.extend(line.replace("__CODE__", effective_code_term)
                 .replace("__TEMPLATE__", code_term).replace("__LAYOUT__", layout_term or "")
                 for line in proof)
    if not summary.terminal:
        # The offset at the end of the chain is a sum, or the jump target.  It is definitionally equal
        # to the literal in the statement, so the last fact closes the goal.
        last = summary.last_cursor
        if summary.existential_counters:
            witnesses = ["_"] * len(summary.existential_words) + ["_", "_", last]
            lines.append(f"  exact ⟨{', '.join(witnesses)}⟩")
        else:
            lines.append(f"  exact RD.normalizeCounters {last} (by omega) (by omega)")
        lines.append("")
        lines.extend(
            render_packed_summary(name, params, assumptions, effective_code_term, summary,
                                  final_defs)
        )
    return "\n".join(lines)


def render_packed_summary(base_name: str, params: str, assumptions: list[str],
                          effective_code_term: str, summary: Summary,
                          final_defs: FinalValueDefs) -> list[str]:
    packed_name = f"{base_name}_packed"
    result_rd = (
        f"RD fork {effective_code_term} ee g s0 {summary.pc} {final_defs.stack} "
        f"{final_defs.memory} aw' rdata {summary.world_map}"
    )
    word_binders = "" if not summary.existential_words else (
        "(" + " ".join(summary.existential_words) + " : UInt256) "
    )
    result = f"∃ {word_binders}(aw' : UInt256) (k' C' : ℕ), {result_rd} k' C' {summary.logs}"
    result = result.replace("__CODE__", effective_code_term)
    call_args = []
    if any(a.startswith("(hstack :") for a in assumptions):
        call_args.append("hstack")
    call_args.extend(name for name, _ in summary.extra_hypotheses)
    call_args.append("h")
    theorem_call = f"{base_name} {' '.join(call_args)}"

    lines = [
        f"/-- Packed RD summary for bytecode block with abstract final counters and active words. -/",
        f"theorem {packed_name} {params}",
    ]
    lines.extend(f"    {a}" for a in assumptions)
    lines.append(f"    : {result} := by")
    if summary.existential_counters:
        unpacked_witnesses = summary.existential_words + ["k0", "C0", "h0"]
        lines.append(f"  obtain ⟨{', '.join(unpacked_witnesses)}⟩ := {theorem_call}")
        lines.append("  obtain ⟨k', C', h'⟩ := RD.pack h0")
        packed_witnesses = summary.existential_words + ["_", "k'", "C'", "h'"]
        lines.append(f"  exact ⟨{', '.join(packed_witnesses)}⟩")
    else:
        lines.append(f"  obtain ⟨k', C', h'⟩ := RD.pack ({theorem_call})")
        lines.append("  exact ⟨_, k', C', h'⟩")
    return lines


def static_word_value(term: str) -> int | None:
    if term == WORD0:
        return 0
    match = re.fullmatch(r"\(UInt256\.ofNat (\d+)\)", term)
    return int(match.group(1)) if match else None


def same_word_term(left: str, right: str) -> bool:
    value = static_word_value(left)
    return left == right or (value is not None and value == static_word_value(right))


def vyper_chain(block: list[Instruction], summary: Summary, layout_term: str,
                disassembly: Disassembly | None) -> list[str]:
    """The rule chain of a Vyper immutable summary.  The statement keeps its ``hvalid``."""
    facts = chain_facts(block, summary, disassembly, f" ({layout_term}.suffixWords immWords)")
    if facts is not None:
        facts = replace(facts, valid=None)
    return chain_lines(block, summary, facts)


def render_vyper_suffix_return(prefix: str, code_term: str, block: list[Instruction],
                               summary: Summary, layout_term: str,
                               suffix_size: int, code_size: int,
                               disassembly: Disassembly | None = None) -> str | None:
    """Render an exact copy and return of the whole Vyper immutable suffix."""
    if summary.stack_in or summary.extra_hypotheses or summary.existential_counters:
        return None
    if len(summary.codecopies) != 1 or block[-1].opcode != 0xF3:
        return None
    src, dest, length, base, write = summary.codecopies[0]
    if (static_word_value(src) != code_size or static_word_value(length) != suffix_size
            or base != "mem" or summary.mem != write):
        return None
    expected = (f"RDret fork __CODE__ g s0 σ ({write}.readWithPadding "
                f"{dest}.toNat {length}.toNat) logs")
    if summary.terminal != expected:
        return None
    name = summary_name(prefix, block, summary.branch)
    code = f"({code_term} ++ {layout_term}.suffixWords immWords)"
    suffix = f"{layout_term}.suffixWords immWords"
    lines = ["/-- Return the complete Vyper immutable suffix. -/",
             f"theorem {name} {{immWords : String → UInt256}}",
             "    {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}",
             "    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}",
             f"    (hstack : R.length + {summary.max_stack_prefix} ≤ 1024)",
             f"    (h : RD fork {code} ee g s0 {u256_nat(block[0].pc)} R mem aw rdata σ k C logs) :",
             f"    RDret fork {code} g s0 σ ({suffix}) logs := by",
             f"  have hcode : {code_term}.size = {code_size} := by decide +kernel",
             f"  have hsize : ({suffix}).size = {layout_term}.size :=",
             f"    Reasoning.VyperImmutables.Layout.suffixWords_size {layout_term} immWords",
             f"  have hread : ({write.replace('__CODE__', code)}.readWithPadding "
             f"{dest}.toNat {length}.toNat) = ({suffix}) := by",
             f"    simpa [{layout_term}, hcode] using",
             f"      Reasoning.VyperImmutables.Layout.codecopy_read_suffix "
             f"(layout := {layout_term}) (template := {code_term})",
             f"      (mem := mem) (suffix := {suffix}) hsize (by decide) {dest}.toNat",
             "  let r0 := h"]
    for step in vyper_chain(block, summary, layout_term, disassembly):
        step = step.replace("__TEMPLATE__, suffix,",
                            f"__TEMPLATE__, {layout_term}.suffixWords immWords,")
        step = step.replace("__CODE__", code).replace("__TEMPLATE__", code_term)
        if step.startswith("  exact "):
            step = f"  have {summary.last_cursor} := " + step[len("  exact "):]
        lines.append(step)
    lines += [f"  have hraw := {summary.last_cursor}",
              "  rw [hread] at hraw",
              "  exact hraw"]
    return "\n".join(lines)


def render_vyper_scalar_return(prefix: str, code_term: str, block: list[Instruction],
                               summary: Summary, layout_term: str,
                               scalar_slots: dict[int, str], code_size: int,
                               disassembly: Disassembly | None = None) -> str | None:
    """Render an exact 32-byte suffix copy followed by RETURN as one word-byte theorem."""
    if summary.stack_in or summary.extra_hypotheses or summary.existential_counters:
        return None
    if len(summary.codecopies) != 1 or block[-1].opcode != 0xF3:
        return None
    src, dest, length, base, write = summary.codecopies[0]
    key = scalar_slots.get(static_word_value(src))
    if not key or static_word_value(length) != 32 or base != "mem" or summary.mem != write:
        return None
    expected = (f"RDret fork __CODE__ g s0 σ ({write}.readWithPadding "
                f"{dest}.toNat {length}.toNat) logs")
    if summary.terminal != expected:
        return None
    name = summary_name(prefix, block, summary.branch)
    code = f"({code_term} ++ {layout_term}.suffixWords immWords)"
    word = f"immWords {json.dumps(key)}"
    named_write = f"(({word}).toByteArray.write 0 mem {dest}.toNat 32)"
    ident = re.sub(r"[^A-Za-z0-9_]", "_", key)
    module = layout_term.rsplit(".", 1)[0]
    lines = [f"/-- Return the Vyper scalar immutable `{key}`. -/",
             f"theorem {name} {{immWords : String → UInt256}}",
             "    {ee : ExecutionEnv} {g : Sat256} {s0 : State} {mem : ByteArray}",
             "    {aw : UInt256} {rdata : ByteArray} {σ : AccountMap} {k C : ℕ} {R : List UInt256}",
             f"    (hstack : R.length + {summary.max_stack_prefix} ≤ 1024)",
             f"    (h : RD fork {code} ee g s0 {u256_nat(block[0].pc)} R mem aw rdata σ k C logs) :",
             f"    RDret fork {code} g s0 σ ({word}).toByteArray logs := by",
             f"  have hcode : {code_term}.size = {code_size} := by decide +kernel",
             f"  have hcopy : {write.replace('__CODE__', code)} = {named_write} := by",
             f"    simpa [hcode] using {module}.immutableCopyWord_{ident} immWords mem {dest}.toNat",
             f"  have hread : ({named_write}.readWithPadding {dest}.toNat {length}.toNat) =",
             f"      ({word}).toByteArray := by",
             f"    simpa using Reasoning.VyperImmutables.copy_word_read ({word}) mem {dest}.toNat",
             "  let r0 := h"]
    for step in vyper_chain(block, summary, layout_term, disassembly):
        step = step.replace("__TEMPLATE__, suffix,",
                            f"__TEMPLATE__, {layout_term}.suffixWords immWords,")
        step = step.replace("__CODE__", code).replace("__TEMPLATE__", code_term)
        if step.startswith("  exact "):
            step = f"  have {summary.last_cursor} := " + step[len("  exact "):]
        lines.append(step)
    lines += [f"  have hraw := {summary.last_cursor}",
              "  rw [hcopy] at hraw",
              "  rw [hread] at hraw",
              "  exact hraw"]
    return "\n".join(lines)


def render_vyper_scalar_summary(prefix: str, code_term: str, block: list[Instruction],
                                summary: Summary, layout_term: str,
                                scalar_slots: dict[int, str], code_size: int,
                                disassembly: Disassembly | None = None) -> str:
    """Render named Vyper suffix copies in the original block theorem."""
    if summary.terminal:
        direct = render_vyper_scalar_return(prefix, code_term, block, summary,
                                            layout_term, scalar_slots, code_size, disassembly)
        if direct is not None:
            return direct
    name = summary_name(prefix, block, summary.branch)
    code = f"({code_term} ++ {layout_term}.suffixWords immWords)"
    search = " ".join(([summary.terminal] if summary.terminal else
                       [stack_term(summary.stack_out), summary.mem, summary.pc,
                        summary.aw, summary.world_map, block_cost(summary.costs),
                        summary.logs]) +
                      [term for _, term in summary.extra_hypotheses])
    copies = []
    for src, dest, length, base, write in summary.codecopies:
        key = scalar_slots.get(static_word_value(src))
        if key and static_word_value(length) == 32 and write in search:
            copies.append((write, key, base, dest, src))
    copies.sort(key=lambda item: len(item[0]), reverse=True)
    loads = []
    for addr, mem, load in summary.mloads:
        source = next((item for item in copies if item[0] == mem and
                       same_word_term(item[3], addr)), None)
        if source and load in search:
            loads.append((load, source[1], source[2], addr))
    loads.sort(key=lambda item: len(item[0]), reverse=True)

    def named_copies(term: str) -> str:
        for write, key, base, dest, _ in copies:
            term = term.replace(write,
                f'((immWords {json.dumps(key)}).toByteArray.write 0 {base} {dest}.toNat 32)')
        return term

    def named(term: str) -> str:
        term = named_copies(term)
        for load, key, _, _ in loads:
            term = term.replace(named_copies(load), f'(immWords {json.dumps(key)})')
        return term.replace("__CODE__", code)

    returned_word = None
    if summary.return_window is not None:
        off, length, returned_mem = summary.return_window
        for value, dest, base, write in reversed(summary.word_writes):
            if (returned_mem == write and same_word_term(off, dest)
                    and static_word_value(length) == 32):
                returned_word = (value, dest, base, write, off, length)
                break

    valued = replace(summary, stack_out=[named(term) for term in summary.stack_out],
                     mem=named(summary.mem), pc=named(summary.pc), aw=named(summary.aw),
                     world_map=named(summary.world_map), logs=named(summary.logs))
    final_defs = (None if summary.terminal else
                  render_final_value_defs(name, valued, code, False, immutable_code=True))
    params = ("{immWords : String → UInt256} {ee : ExecutionEnv} {g : Sat256} "
              "{s0 : State} {mem : ByteArray} {aw : UInt256} {rdata : ByteArray} "
              "{σ : AccountMap} {k C : ℕ}")
    if summary.stack_in:
        params += f" {{{' '.join(summary.stack_in)} : UInt256}}"
    params += " {R : List UInt256}"
    assumptions = [f"(hstack : R.length + {summary.max_stack_prefix} ≤ 1024)"]
    assumptions.extend(f"({hyp} : {named(term)})"
                       for hyp, term in summary.extra_hypotheses)
    assumptions.append(f"(h : RD fork {code} ee g s0 {u256_nat(block[0].pc)} "
                       f"{stack_term(summary.stack_in)} mem aw rdata σ k C logs)")
    if summary.terminal:
        result = named(summary.terminal)
        if returned_word is not None:
            value, _, _, write, off, length = returned_word
            read = f"({write}.readWithPadding {off}.toNat {length}.toNat)"
            result = result.replace(named(read), f"({named(value)}).toByteArray")
    else:
        result_rd = (f"RD fork {code} ee g s0 {valued.pc} {final_defs.stack} {final_defs.memory} "
                     f"{valued.aw} rdata {valued.world_map}")
    if not summary.terminal and summary.existential_counters:
        word_binders = (f"({' '.join(summary.existential_words)} : UInt256) "
                        if summary.existential_words else "")
        result = f"∃ {word_binders}(k' C' : ℕ), {result_rd} k' C' {valued.logs}"
    elif not summary.terminal:
        result = (f"{result_rd} (k + {len(block)}) "
                  f"(C + ({named(block_cost(summary.costs))})) {valued.logs}")
    lines = (final_defs.lines + ([""] if final_defs.lines else [])
             if final_defs is not None else [])
    lines += [f"/-- Vyper scalar immutable summary for block at pc {block[0].pc}. -/",
              f"theorem {name} {params}"]
    lines += [f"    {assumption}" for assumption in assumptions]
    lines += [f"    : {result} := by",
              f"  have hcode : {code_term}.size = {code_size} := by decide +kernel"]
    for i, (write, key, base, dest, _) in enumerate(copies):
        ident = re.sub(r"[^A-Za-z0-9_]", "_", key)
        lines += [f"  have hcopy{i} : {write.replace('__CODE__', code)} = "
                  f"((immWords {json.dumps(key)}).toByteArray.write 0 "
                  f"{base.replace('__CODE__', code)} {dest}.toNat 32) := by",
                  f"    simpa [hcode] using {layout_term.rsplit('.', 1)[0]}.immutableCopyWord_{ident} "
                  f"immWords ({base.replace('__CODE__', code)}) {dest}.toNat"]
    for i, (load, key, base, addr) in enumerate(loads):
        ident = re.sub(r"[^A-Za-z0-9_]", "_", key)
        lines += [f"  have hload{i} : {load.replace('__CODE__', code)} = "
                  f"immWords {json.dumps(key)} := by",
                  f"    simpa [hcode] using {layout_term.rsplit('.', 1)[0]}.immutableLoad_{ident} "
                  f"immWords ({base.replace('__CODE__', code)}) {addr}"]
        lines += [f"  try simp only [hcopy{j}] at hload{i}"
                  for j in range(len(copies))]
    changed_hyps = []
    for hyp, term in summary.extra_hypotheses:
        if named(term) == term.replace("__CODE__", code):
            continue
        changed_hyps.append(hyp)
        lines += [f"  have {hyp}_raw : {term.replace('__CODE__', code)} := by"]
        lines += [f"    try simp only [hcopy{i}]" for i in range(len(copies))]
        lines += [f"    try simp only [hload{i}]" for i in range(len(loads))]
        lines.append(f"    exact {hyp}")
    lines.append("  let r0 := h")
    for step in vyper_chain(block, summary, layout_term, disassembly):
        for hyp in changed_hyps:
            step = re.sub(rf"\b{re.escape(hyp)}\b", f"{hyp}_raw", step)
        step = step.replace("__TEMPLATE__, suffix,",
                            f"__TEMPLATE__, {layout_term}.suffixWords immWords,")
        if summary.terminal and step.startswith("  exact "):
            step = f"  have {summary.last_cursor} := " + step[len("  exact "):]
        lines.append(step.replace("__CODE__", code).replace("__TEMPLATE__", code_term))
    last = summary.last_cursor
    if summary.terminal or summary.existential_counters:
        lines.append(f"  have hraw := {last}")
    else:
        raw_result_rd = (f"RD fork {code} ee g s0 {summary.pc} "
                         f"{stack_term(summary.stack_out)} {summary.mem} {summary.aw} "
                         f"rdata {summary.world_map}").replace("__CODE__", code)
        raw_result = (f"{raw_result_rd} (k + {len(block)}) "
                      f"(C + ({block_cost(summary.costs)})) {summary.logs}").replace("__CODE__", code)
        lines += [f"  have hraw : {raw_result} := by",
                  f"    exact RD.normalizeCounters {last} (by omega) (by omega)"]
    lines += [f"  try simp only [hcopy{i}] at hraw" for i in range(len(copies))]
    lines += [f"  try simp only [hload{i}] at hraw" for i in range(len(loads))]
    if returned_word is not None:
        value, dest, base, write, off, length = returned_word
        lines += [f"  have hread : ({named(write)}.readWithPadding "
                  f"{off}.toNat {length}.toNat) = ({named(value)}).toByteArray := by",
                  f"    simpa using Reasoning.VyperImmutables.copy_word_read "
                  f"({named(value)}) ({named(base)}) {dest}.toNat",
                  "  rw [hread] at hraw"]
    def_names = ([f"{name}_{kind}" for kind in ("stack", "memory")
                  if f"def {name}_{kind}" in "\n".join(final_defs.lines)]
                 if final_defs is not None else [])
    if def_names:
        lines.append(f"  simp only [{', '.join(def_names)}]")
    if summary.terminal:
        lines.append("  exact hraw")
    elif summary.existential_counters:
        # The gas words come from `RD.genGas` inside `hraw`; Lean infers the witnesses.
        witnesses = ", ".join(["_"] * len(summary.existential_words) + ["_", "_", "hraw"])
        lines.append(f"  exact ⟨{witnesses}⟩")
    else:
        lines.append("  exact hraw")
    if not summary.terminal:
        lines.append("")
        lines.extend(render_packed_summary(name, params, assumptions, code, valued, final_defs))
    return "\n".join(lines)


def unsupported_boundary_comment(ins: Instruction, code_size: int) -> str:
    successor = ins.pc + ins.size
    resume = (
        f" Summaries resume at pc {successor} from a fresh symbolic RD state."
        if successor < code_size and ins.opcode not in TERMINATORS else ""
    )
    return (
        f"/- Unsupported instruction boundary at pc {ins.pc}: {ins.name} "
        f"(0x{ins.opcode:02x}). No RD transition is asserted.{resume} -/"
    )


def generate_unit_records(code: bytes, prefix: str, code_term: str,
                          fail_on_unsupported: bool = False, keep_metadata: bool = False,
                          max_summary_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
                          creation_code: bool = False,
                          immutable_sites: dict[int, tuple[int, str]] | None = None,
                          layout_term: str | None = None,
                          runtime_suffix: bool = False,
                          vyper_scalar_slots: dict[int, str] | None = None,
                          vyper_layout_term: str | None = None,
                          vyper_suffix_size: int | None = None,
                          disassembly: Disassembly | None = None) -> list[GeneratedUnit]:
    """Generate theorem/comment units with index metadata and no module wrapper."""
    if runtime_suffix and (creation_code or immutable_sites is not None or layout_term is not None):
        raise ValueError("runtime suffix and other patch modes are separate")
    if immutable_sites is not None and not layout_term:
        raise ValueError("immutable mode requires an imported Lean layout term")
    if (vyper_scalar_slots is not None or vyper_suffix_size is not None) and (
            not runtime_suffix or not vyper_layout_term):
        raise ValueError("Vyper immutable mode requires a runtime suffix and layout term")
    if disassembly is not None and immutable_sites is not None and any(
            w != 32 for w, _ in immutable_sites.values()):
        raise ValueError("disassembly mode covers 32-byte immutables only")
    if (disassembly is not None
            and (disassembly.tail is None) != (not (creation_code or runtime_suffix))):
        raise ValueError("disassembly mode: the bytecode file's tail does not match the code "
                         "mode")
    prefix = lean_ident(prefix)
    analyzed_code = code if keep_metadata else strip_solidity_metadata(code)
    discovered_blocks = blocks(disassemble(analyzed_code))
    unsupported = [
        ins for block in discovered_blocks for ins in block if not instruction_is_supported(ins)
    ]
    if fail_on_unsupported and unsupported:
        found = ", ".join(
            f"pc {ins.pc}: {ins.name} (0x{ins.opcode:02x})" for ins in unsupported
        )
        raise ValueError(f"unsupported instructions: {found}")

    units: list[GeneratedUnit] = []
    for block in discovered_blocks:
        for piece in bounded_supported_segments(
            block, max_summary_instructions
        ):
            if isinstance(piece, Instruction):
                units.append(GeneratedUnit(unsupported_boundary_comment(piece, len(analyzed_code))))
                continue
            branches: list[str | None] = (
                ["taken", "fallthrough"] if piece[-1].opcode == 0x57 else [None]
            )
            pcs = tuple(ins.pc for ins in piece)
            for branch in branches:
                decode_proof = "(by native_decide)"
                creation_prefix = None
                if creation_code:
                    creation_prefix = code_term
                    decode_proof = (
                        "(by exact d tail _ _ _ (by native_decide) "
                        "(by rw [hcreationCodeSize]; native_decide) (by native_decide))"
                    )
                summary = simulate(piece, branch,
                                   decode_proof, creation_prefix, immutable_sites,
                                   runtime_suffix)
                name = summary_name(prefix, piece, branch)
                theorem_names = (name,) if summary.terminal else (name, f"{name}_packed")
                scalar_copy = (vyper_scalar_slots is not None and
                               any(static_word_value(src) in vyper_scalar_slots and
                                   static_word_value(length) == 32
                                   for src, _, length, _, _ in summary.codecopies))
                suffix_return = (render_vyper_suffix_return(
                    prefix, code_term, piece, summary, vyper_layout_term,
                    vyper_suffix_size, len(code), disassembly)
                    if vyper_suffix_size is not None and
                    summary.terminal else None)
                rendered = (suffix_return if suffix_return is not None else
                            render_vyper_scalar_summary(
                                prefix, code_term, piece, summary, vyper_layout_term,
                                vyper_scalar_slots, len(code), disassembly) if scalar_copy else
                            render_summary(prefix, code_term, piece, summary, creation_code,
                                           len(code) if creation_code else None, immutable_sites,
                                           layout_term, runtime_suffix, disassembly))
                units.append(GeneratedUnit(
                    rendered,
                    theorem_names,
                    pcs,
                ))
    return units


def generate_units(code: bytes, prefix: str, code_term: str,
                   fail_on_unsupported: bool = False, keep_metadata: bool = False,
                   max_summary_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
                   creation_code: bool = False,
                   immutable_sites: dict[int, tuple[int, str]] | None = None,
                   layout_term: str | None = None,
                   runtime_suffix: bool = False,
                   vyper_scalar_slots: dict[int, str] | None = None,
                   vyper_layout_term: str | None = None,
                   vyper_suffix_size: int | None = None,
                   disassembly: Disassembly | None = None) -> list[str]:
    """Generate theorem/comment units without a Lean module wrapper."""
    return [
        unit.text for unit in generate_unit_records(
            code, prefix, code_term, fail_on_unsupported, keep_metadata,
            max_summary_instructions, creation_code, immutable_sites, layout_term,
            runtime_suffix, vyper_scalar_slots, vyper_layout_term, vyper_suffix_size,
            disassembly
        )
    ]


def render_immutable_helpers(code: bytes, code_term: str, layout_term: str,
                             units: list[Unit], sites: dict[int, tuple[int, str]]) -> list[str]:
    """Emit local decode proofs for the instructions used by this module."""
    if any(width == 20 for width, _ in sites.values()):
        return render_immutable_helpers_n(code, code_term, layout_term, units, sites)
    used_pcs = {pc for unit in units if isinstance(unit, GeneratedUnit)
                for pc in unit.pcs if pc + 1 in sites}
    instructions = {ins.pc: ins for ins in disassemble(code)}
    site_entries = ", ".join(
        f"({off}, {width}, {json.dumps(key)})"
        for off, (width, key) in sites.items()
    )
    output = [
        "theorem immutableLayout_sites :",
        f"    {layout_term}.sites = [{site_entries}] := by native_decide",
        "",
        "theorem immutableLayout_inBounds :",
        f"    {layout_term}.inBounds {code_term} = true := by native_decide",
        "",
        "theorem immutableTemplate_size64 :",
        f"    {code_term}.size < 2 ^ 64 := by native_decide",
        "",
        "theorem immutableRuntime_size (immWords : String → UInt256) :",
        f"    ({layout_term}.runtime {code_term} immWords).size = {code_term}.size := by",
        "  exact Layout.runtime_size_of_bounds immutableLayout_inBounds",
        "",
    ]
    for pc in sorted(used_pcs):
        ins = instructions[pc]
        pc_term = f"(⟨{pc}⟩ : UInt256)"
        is_site = pc + 1 in sites
        if is_site:
            off = pc + 1
            width, key = sites[off]
            site_list = list(sites.items())
            index = next(i for i, (site_off, _) in enumerate(site_list) if site_off == off)
            def writes(entries: list[tuple[int, tuple[int, str]]]) -> str:
                return "[" + ", ".join(
                    f"({site_off}, immWords {json.dumps(site_key)})"
                    for site_off, (_, site_key) in entries
                ) + "]"
            before = writes(site_list[:index])
            after = writes(site_list[index + 1:])
            output += [
                f"theorem immutableDecode_{pc} (immWords : String → UInt256) :",
                f"    decode ({layout_term}.runtime {code_term} immWords) {pc_term} =",
                f"      some (.Push .PUSH{width}, some (immWords {json.dumps(key)}, {width})) := by",
                f"  exact Layout.decodeSite (pc := {pc_term}) (words := immWords)",
                f"    {off} {json.dumps(key)} {before} {after}",
                "    (by native_decide) (immutableRuntime_size immWords)",
                "    (by native_decide) (by native_decide)",
                "    (by simp [Layout.writes, immutableLayout_sites, WindowDisjointFromWrites,",
                "      UInt256.toNat, UInt256.size]; try native_decide)",
                "    (by native_decide) (by rfl)",
                "    (by",
                "      rw [writeCascade_size]",
                "      · simp [writeCascadeSize]; try native_decide",
                "      · simp [WriteGapsOk]; try native_decide)",
                "    (by simp [WindowDisjointFromWrites]; try native_decide)",
                "",
            ]
    return output


def render_immutable_helpers_n(code: bytes, code_term: str, layout_term: str,
                               units: list[Unit],
                               sites: dict[int, tuple[int, str]]) -> list[str]:
    """Emit decode proofs for mixed PUSH20/PUSH32 layouts."""
    used_pcs = {pc for unit in units if isinstance(unit, GeneratedUnit)
                for pc in unit.pcs if pc + 1 in sites}
    entries = list(sites.items())

    def site_list(items: list[tuple[int, tuple[int, str]]]) -> str:
        return "[" + ", ".join(
            f"({off}, {width}, {json.dumps(key)})"
            for off, (width, key) in items
        ) + "]"

    output = [
        "theorem immutableLayout_sites :",
        f"    {layout_term}.sites = {site_list(entries)} := by native_decide",
        "",
        "theorem immutableLayout_inBounds :",
        f"    {layout_term}.inBoundsN {code_term} = true := by native_decide",
        "",
        "theorem immutableTemplate_size64 :",
        f"    {code_term}.size < 2 ^ 64 := by native_decide",
        "",
        "theorem immutableRuntime_size (immWords : String → UInt256) :",
        f"    ({layout_term}.runtimeN {code_term} immWords).size = {code_term}.size := by",
        "  exact Layout.runtimeN_size_of_bounds immutableLayout_inBounds",
        "",
    ]
    for pc in sorted(used_pcs):
        off = pc + 1
        width, key = sites[off]
        index = next(i for i, (site_off, _) in enumerate(entries) if site_off == off)
        before, after = entries[:index], entries[index + 1:]
        pc_term = f"(⟨{pc}⟩ : UInt256)"
        output += [
            f"theorem immutableDecode_{pc} (immWords : String → UInt256) :",
            f"    decode ({layout_term}.runtimeN {code_term} immWords) {pc_term} =",
            f"      some (.Push .PUSH{width}, some (Layout.siteWord {width} (immWords {json.dumps(key)}), {width})) := by",
            f"  exact Layout.decodeSite{width if width == 20 else '32N'}",
            f"    (pc := {pc_term}) (words := immWords) {off} {json.dumps(key)}",
            f"    {site_list(before)} {site_list(after)}",
            "    (by native_decide) immutableLayout_inBounds immutableTemplate_size64",
            "    (by native_decide) (by native_decide)",
            "    (by simpa [immutableLayout_sites]) (by native_decide)",
            "",
        ]
    return output


def render_module(prefix: str, imports: list[str], units: list[Unit],
                  creation_code: bool = False,
                  code_term: str | None = None,
                  immutable_sites: dict[int, tuple[int, str]] | None = None,
                  code: bytes | None = None,
                  layout_term: str | None = None,
                  runtime_suffix: bool = False,
                  max_rec_depth: int | None = None,
                  namespace: str | None = None,
                  disassembly: Disassembly | None = None) -> str:
    """Wrap generated units as an independently elaboratable Lean module."""
    prefix = lean_ident(prefix)
    namespace = namespace or f"{prefix}Blocks"
    output = ["import Reasoning.Reach"]
    if creation_code or runtime_suffix:
        output.append("import Reasoning.Initcode")
    if immutable_sites is not None:
        output.append("import Reasoning.Immutables")
    # a bytecode file that is also in `imports` is imported only once
    output.extend(f"import {module}" for module in imports
                  if disassembly is None or module != disassembly.lean_import)
    if disassembly is not None:
        output += [f"import {disassembly.lean_import}"]
    output += ["", "variable {fork : Ethereum.Fork} {logs : Ethereum.LogSeries}", "",
               "open Stele ABI Ethereum Ethereum.EVM",
               "open Reasoning.Theory Reasoning.Reach", "",
               f"namespace {namespace}", ""]
    if max_rec_depth is not None:
        output += [f"set_option maxRecDepth {max_rec_depth}", ""]
    elif runtime_suffix or (disassembly is not None and immutable_sites is None):
        # block proofs look their section up in the tree
        output += ["set_option maxRecDepth 10000", ""]
    if immutable_sites is not None:
        if code_term is None or code is None or not layout_term:
            raise ValueError("immutable mode requires template code and an imported Lean layout term")
        output += ["open Reasoning.Immutables", "set_option maxRecDepth 10000", ""]
        helpers = render_immutable_helpers(code, code_term, layout_term, units,
                                           immutable_sites)
        if disassembly is not None:
            # The bytecode file already states the layout facts in this namespace.  Only the decode
            # lemmas of immutable pushes are kept, for blocks proved without the disassembly.
            cut = next((i for i, line in enumerate(helpers)
                        if line.startswith("theorem immutableDecode_")), len(helpers))
            helpers = (helpers[cut:] if any("immutableDecode_" in unit_text(unit)
                                            for unit in units) else [])
        output += helpers
    if creation_code:
        if code_term is None:
            raise ValueError("code term is required in creation mode")
        if any("exact d tail" in unit_text(unit) for unit in units):
            # the decoding tactic, for summaries proved without the disassembly
            output.append(
                f"private abbrev d := Reasoning.Theory.decode_append_left_of_decode {code_term}")
        output += [
            f"private abbrev j := Reasoning.Theory.D_J_contains_append_left {code_term}",
            "",
        ]
    for unit in units:
        output += [unit_text(unit), ""]
    output += [f"end {namespace}", ""]
    return "\n".join(output)


def generate(code: bytes, prefix: str, code_term: str, imports: list[str],
             fail_on_unsupported: bool = False, keep_metadata: bool = False,
             max_summary_instructions: int = MAX_SUMMARY_INSTRUCTIONS,
             creation_code: bool = False,
             immutable_sites: dict[int, tuple[int, str]] | None = None,
             layout_term: str | None = None,
             runtime_suffix: bool = False,
             namespace: str | None = None) -> str:
    """Generate a single Lean module. Use ``write_outputs`` for file sharding."""
    units = generate_unit_records(code, prefix, code_term, fail_on_unsupported,
                                  keep_metadata, max_summary_instructions,
                                  creation_code, immutable_sites, layout_term,
                                  runtime_suffix)
    return render_module(prefix, imports, units, creation_code, code_term,
                         immutable_sites, code, layout_term, runtime_suffix,
                         namespace=namespace)


def top_level_item_start(line: str) -> bool:
    return (
        line.startswith("/--")
        or line.startswith("/- Unsupported")
        or line.startswith("def ")
        or line.startswith("noncomputable def ")
        or line.startswith("theorem ")
        or line.startswith("end ")
    )


def theorem_span(lines: list[str], theorem: str) -> tuple[int, int]:
    start = next(
        index for index, line in enumerate(lines)
        if re.match(rf"^theorem {re.escape(theorem)}\b", line)
    )
    end = len(lines)
    for index in range(start + 1, len(lines)):
        if top_level_item_start(lines[index]):
            end = index
            break
    while end > start + 1 and lines[end - 1] == "":
        end -= 1
    return start + 1, end


def find_unit_start(lines: list[str], unit: Unit, cursor: int) -> tuple[int, int]:
    unit_lines = unit_text(unit).splitlines()
    first_line = unit_lines[0]
    start = next(index for index in range(cursor, len(lines)) if lines[index] == first_line)
    return start + 1, start + len(unit_lines)


def module_index_entries(file_name: str, module_text: str,
                         units: list[Unit]) -> list[IndexEntry]:
    lines = module_text.splitlines()
    entries: list[IndexEntry] = []
    cursor = 0
    for unit in units:
        unit_start, cursor = find_unit_start(lines, unit, cursor)
        if not isinstance(unit, GeneratedUnit):
            continue
        for theorem in unit.theorem_names:
            _, end = theorem_span(lines, theorem)
            entries.append(IndexEntry(theorem, file_name, unit_start, end, unit.pcs))
    return entries


def render_index(entries: list[IndexEntry]) -> str:
    return "\n".join(
        f"{entry.theorem}\t{entry.file}:{entry.start_line}-{entry.end_line}\t"
        f"{' '.join(str(pc) for pc in entry.pcs)}"
        for entry in entries
    ) + ("\n" if entries else "")


def default_index_output(output: Path) -> Path:
    return output.with_suffix(".index")


def shard_units(units: list[Unit], shard_size: int) -> list[list[Unit]]:
    """Group units with at most ``shard_size`` summary theorems per group."""
    if shard_size <= 0:
        raise ValueError("shard size must be positive")
    shards: list[list[Unit]] = []
    current: list[Unit] = []
    summaries = 0
    for unit in units:
        is_summary = "/-- Automatically generated RD summary" in unit_text(unit)
        if is_summary and summaries == shard_size:
            shards.append(current)
            current = []
            summaries = 0
        current.append(unit)
        summaries += int(is_summary)
    if current or not shards:
        shards.append(current)
    return shards


def write_outputs(output: Path, prefix: str, imports: list[str], units: list[Unit],
                  shard_size: int | None, creation_code: bool = False,
                  code_term: str | None = None,
                  index_output: Path | None = None,
                  immutable_sites: dict[int, tuple[int, str]] | None = None,
                  code: bytes | None = None,
                  layout_term: str | None = None,
                  runtime_suffix: bool = False,
                  max_rec_depth: int | None = None,
                  namespace: str | None = None,
                  disassembly: Disassembly | None = None) -> list[Path]:
    index_entries: list[IndexEntry] = []
    if shard_size is None:
        module_text = render_module(prefix, imports, units, creation_code,
                                    code_term, immutable_sites, code, layout_term,
                                    runtime_suffix, max_rec_depth, namespace, disassembly)
        output.write_text(module_text, encoding="utf-8")
        index_entries.extend(module_index_entries(output.name, module_text, units))
        (index_output or default_index_output(output)).write_text(
            render_index(index_entries), encoding="utf-8"
        )
        return [output]

    shards = shard_units(units, shard_size)
    width = max(3, len(str(len(shards))))
    suffix = output.suffix or ".lean"
    paths: list[Path] = []
    for index, shard in enumerate(shards, 1):
        path = output.with_name(f"{output.stem}_{index:0{width}d}{suffix}")
        module_text = render_module(prefix, imports, shard, creation_code,
                                    code_term, immutable_sites, code, layout_term,
                                    runtime_suffix, max_rec_depth, namespace, disassembly)
        path.write_text(module_text, encoding="utf-8")
        index_entries.extend(module_index_entries(path.name, module_text, shard))
        paths.append(path)
    (index_output or default_index_output(output)).write_text(
        render_index(index_entries), encoding="utf-8"
    )
    return paths


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("bytecode", nargs="?", type=Path,
                        help="raw binary, hex text, or solc JSON; use - for stdin")
    parser.add_argument("--hex", dest="hex_bytecode", help="bytecode as a hexadecimal string")
    parser.add_argument("--name", required=True, help="Lean-safe prefix for generated declarations")
    parser.add_argument("--namespace", help="Lean namespace (default: NAMEBlocks)")
    parser.add_argument("--code-term", required=True,
                        help="ByteArray term provided by the imported bytecode module")
    parser.add_argument("--bytecode-import", required=True,
                        help="Lean module containing --code-term")
    parser.add_argument("--import", dest="imports", action="append", default=[],
                        help="additional Lean module import")
    parser.add_argument("--output", "-o", type=Path, required=True,
                        help="output .lean file; its stem is used for sharded filenames")
    parser.add_argument("--index-output", type=Path,
                        help="sidecar theorem index path (default: OUTPUT with .index suffix)")
    parser.add_argument("--shard-size", type=int,
                        help="maximum summary theorems per output file")
    parser.add_argument("--fail-on-unsupported", action="store_true",
                        help="reject bytecode containing an instruction without a generator rule")
    parser.add_argument("--allow-unsupported", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--keep-metadata", action="store_true",
                        help="treat length-suffixed solc CBOR metadata bytes as executable code")
    parser.add_argument("--max-summary-instructions", type=int,
                        default=MAX_SUMMARY_INSTRUCTIONS,
                        help="split long supported runs after this many instructions (default: 64)")
    parser.add_argument("--creation-code", action="store_true",
                        help="quantify an arbitrary constructor-argument tail and summarize "
                             "--code-term ++ tail, lifting decodes and jumps from --code-term")
    parser.add_argument("--layout-term",
                        help="imported Lean Layout term for immutable-aware runtime summaries")
    parser.add_argument("--disassembly",
                        help="Lean module of the code's bytecode file (scripts/gen_bytecode.py), "
                             "e.g. <M>.Bytecode: the summaries' rule chains take their decode "
                             "facts and literal jump destinations from its disassembly, "
                             "without native_decide; its namespace is read from the file")
    parser.add_argument("--runtime-suffix", action="store_true",
                        help="summarize template ++ arbitrary appended runtime data")
    args = parser.parse_args(argv)
    if (args.bytecode is None) == (args.hex_bytecode is None):
        parser.error("provide exactly one of BYTECODE or --hex")
    if args.creation_code and (args.layout_term is not None or args.runtime_suffix):
        parser.error("--creation-code and runtime patch modes are separate")
    if args.runtime_suffix and args.layout_term is not None:
        parser.error("--runtime-suffix and --layout-term are separate modes")
    try:
        code = (parse_bytecode_text(args.hex_bytecode) if args.hex_bytecode is not None
                else read_bytecode(args.bytecode, args.code_term))
        imports = [args.bytecode_import, *args.imports]
        layout_term = args.layout_term
        immutable_sites = (read_lean_layout(layout_term, imports, code)
                           if layout_term is not None else None)
        disassembly = (disassembly_of_module(args.disassembly, code,
                                             "tail" if args.creation_code else
                                             "suffix" if args.runtime_suffix else None)
                       if args.disassembly is not None else None)
        units = generate_unit_records(code, args.name, args.code_term,
                                      args.fail_on_unsupported, args.keep_metadata,
                                      args.max_summary_instructions,
                                      args.creation_code, immutable_sites,
                                      layout_term, args.runtime_suffix, disassembly=disassembly)
        paths = write_outputs(args.output, args.name, imports, units,
                              args.shard_size, args.creation_code, args.code_term,
                              args.index_output, immutable_sites, code,
                              layout_term, args.runtime_suffix, namespace=args.namespace,
                              disassembly=disassembly)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    if args.shard_size is not None:
        for path in paths:
            print(path)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
