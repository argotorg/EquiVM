# Reasoning/ — structure

Shared, contract-agnostic infrastructure for proving that compiled EVM bytecode refines its Stele
specification. Every per-contract proof in `Examples/` is assembled from these
files plus contract-specific facts (bytecode literals, selectors, storage layout).

Most declarations are in `Reasoning.Theory`. The EVM trace layer (`RD`, `evm_run`,
`SolcRoutines.lean`, and the `RD.*` lemma halves of `Solc.lean` and `Dispatch.lean`) is in
`Reasoning.Reach`. `SteleArithmetic.lean` includes the nested `Reasoning.Theory.RpowB` and
`Reasoning.Theory.RpowBase` namespaces for the two source-variable conventions.
`Immutables.lean` uses `Reasoning.Immutables` for immutable layouts and decoding.
`JumpDest.lean` has no namespace (it defines a tactic and an attribute).
`Disassembly/` is in `Reasoning.Disassembly`; it builds on the decoding of a contract's bytecode into a
checked disassembly, which is in `EVM/Disassembly/` (namespace `EVM.Disassembly`): `Instr`, `scan`,
`cut` and `Checked bytes sections` (`Basic.lean`), what `Checked` gives about the deployed code
`filled bytes σ table` (`Sound.lean`: `Decodes`, `Checked.decodes_lookup`,
`Checked.jumpdest_iff`), the table as a search tree (`Tree.lean`), the untrusted functions a
bytecode file runs with `eval%` to compute its tree (`Compute.lean`: `sectionsOf`,
`Tree.ofSections`, the `ToExpr` instances), and the whole `JUMPDEST` set (`JumpTable.lean`: `Checked.D_J_filled`,
`Checked.contains_eq`).

Some existing helpers use `native_decide`; refactors should not introduce additional axiom
dependencies.

## Files

| File | Contents |
|---|---|
| `Stepping.lean` | Base layer. Trace drivers — `initState` (the fresh EVM state), the `Ξ`-to-iterator bridge (`Xi_*_of_X`), single-step peeling (`X_peel`, `stepContinue`, `stepOOG`, `stepHalt*`) — plus one lemma per opcode (`<op>_xstep`) evaluating a single `Xstep` to an explicit gas-guarded successor state (`st<Op>` definitions). |
| `EVMWord.lean` | `UInt256` arithmetic: no-wrap `toNat` lemmas, bitwise normalization, unsigned comparisons, signed `SLT`, `compare` order instances, the word-rounding used by solc memory allocation. |
| `SteleBody.lean` | The Stele side: `ExecTransitionBody`/`ExecStmt`/`ExecBlock` lemmas. Non-payable guard, call wrappers (external/checked/low-level/delegate), loop rules, block sequencing (`execBlock_append`), locals lookup, storage-access collapse through either a specified backend read/write or a Solidity-layout leaf. |
| `Memory.lean` | Byte-level memory: little-endian word arithmetic, `MSTORE`/`MLOAD` read-write facts, scratch memory for mapping hashes, selector extraction, calldata decode coupling, mapping-slot keccak facts, and the `keccak_size` theorem. |
| `Reach.lean` | The EVM trace layer. `RD` (reached-or-out-of-gas invariant), one forward step lemma per opcode (`RD.<op>`), `CALL`/`STATICCALL` with the callee treated as an opaque `Θ` result, terminal forms `RDret`/`RDrev` with the `reEquiv_*` case builders for `runtimeRefinementFor` and the `reEquivElim` eliminators, `Cursor`/`RDc`, and the `evm_run` macro that chains steps with auto-discharged decode/overflow side conditions. |
| `ABI.lean` | Calldata decoding and return-value encoding: per-shape decode lemmas (address/uint256/bool/bytes32/string/dynamic-array combinations), decode-mode variants, failure cases (short, huge, non-canonical), return encodings, and the log of an `emit` with elementary arguments (`emitLog?_words`). |
| `ABICalldata.lean` | The calldata of a call with elementary arguments is the selector and one word for each argument (`encodeCallWithSelector?_size`); the calldata decoder binds the parameter names of a transition only (`decodeCalldata_get?_none`). |
| `MemCascade.lean` | Word-write cascades, sparse writes, scratch-memory shapes, and read/size preservation, including two-word preimages written in either order. |
| `JumpDest.lean` | The `@[valid_jumps]` attribute and `jump_dest` tactic discharging jump-target validity: rewrite by the contract's `@[valid_jumps]` equation (membership as a lookup in the tree of the contract's sections; a bytecode file written with `gen_bytecode.py --valid-jumps`, proved by `EVM/Disassembly/JumpTable.lean`), then `decide +kernel`. A bytecode file also gives each destination through its `jumpdest_code`. |
| `Disassembly/Immutables.lean` | The code the block summaries name (`fooBytecode`, or `layout.runtime fooBytecode words`) is the sections' filled code, from a closed check. |
| `Disassembly/Appended.lean` | The disassembly's facts for code followed by arbitrary data (`creationBytecode ++ tail`, a Vyper `template ++ suffix`): sections that end inside the code decode the same, and their `JUMPDEST`s stay valid jump destinations. |
| `Disassembly/Facts.lean` | The generic lemmas behind the theorems of a generated `Bytecode.lean` / `CreationBytecode.lean` (`decodes_code`, `jumpdest_code`, `decodes_last`, `@[valid_jumps]`). |
| `Initcode.lean` | Constructor-time facts: decode of the initcode prefix, jump-table survival, constructor-argument arithmetic. |
| `Solc.lean` | Compiler-emitted code shapes, proved once: selector dispatch, ABI length checks, free-memory-pointer and revert memory, the 160-bit address mask, getter/store routines, reentrancy locks, checked arithmetic, event logs, high-level call combinators. |
| `Storage.lean` | Storage maps: `ExtTreeMap` lookup/update facts, `StorageLoc` load/store for the Solidity value encodings, the bytes/string storage layout, account-map equality/`EVMStateEquiv` with `SLOAD`/`SSTORE` preservation. |
| `TransientStorage.lean` | Direct `tstorage` scalar load/store facts, account-map update and `EVMStateEquiv` lemmas, and Stele transient read, assignment, and delete helpers. |
| `Dispatch.lean` | Stele dispatcher facts: `dispatchMsg` as a list walk (`dispatchList`), single-transition instances, `SingleSelectorDispatch`, and the `RDret`/`RDrev.reEquiv*` bridges that connect a finished trace to the equivalence statement. |
| `ExternalCall.lean` | The `CALL` ↔ Stele `externalCall` boundary: both sides invoke the same `Θ`, so results coincide (`callCoincides`); transport of call results across equivalent account maps and substate changes. |
| `Constructor.lean` | Skeletons for constructor (creation-code) equivalence proofs. |
| `WordArithmetic.lean` | Further signed and unsigned word bounds, masks, shifts, rounding, and compiler guard arithmetic. |
| `HeapMemory.lean` | Heap prefixes and cursors, allocation invariants, dynamic tuple and return-data layouts, and dynamic revert payloads. |
| `ABIComposite.lean` | Shared ABI type aliases, strict and legacy scalar-tuple decoders, dynamic-value decoders, and calldata word reads. |
| `ABIViews.lean` | ABI word views, tuple encoders, packed tuple memory and hashes, calldata bounds, selector extraction, and return-value decoding. |
| `PackedStorage.lean` | Packed address, bool, uint8, and uint48 locations, masks, loads, and stores. |
| `TransientPackedStorage.lean` | Direct `tstorage` counterparts for packed bool, address, and uint48 loads, stores, and clears. |
| `StorageLoops.lean` | Index and account-map facts for sequential storage clearing and copying, including prefix composition and repeated stores. |
| `BytecodePatching.lean` | Immutable-word encoding, bytecode splicing, preserved decode windows, and jump destinations. |
| `Immutables.lean` | Named immutable layouts, runtime construction, preserved decode windows, and decoding of patched PUSH20/PUSH32 operands for generated block summaries. |
| `SolcRoutines.lean` | Bytecode-parameterized getter, authorization, storage-update, checked-arithmetic, and revert routines. |
| `SteleArithmetic.lean` | Source arithmetic expressions, checked and wrapping operations, local-variable frames, and exponentiation-frame evaluation facts. |
| `SteleEffects.lean` | What a Stele body can do to the EVM state: a relation that holds across the storage assignments and external calls of a body holds across the body (`ExecStmt.effects`, `ExecBlock.effects`, `ExecFuncBody.effects`). An assignment to an elementary storage location writes one slot, and the write changes no code and no balance. |
| `SteleAccounts.lean` | A Stele execution keeps every account (`ExecStmt.keepsAccounts`, `ExecBlock.keepsAccounts`), for the Solidity storage backend; `stele_effects` proves the condition on a concrete body. |
| `SteleBlocks.lean` | Blocks that run to their end: a run of `s₁ ++ s₂` taken apart at `s₂` (`execBlock_append_inv`), blocks without `return`, `break`, `continue` and loops that fall through (`ExecBlock.falls`), and statements that change no state (`Quiet`, `ExecBlock.quiet`). |
| `Vyper.lean` | Vyper mapping-slot hashes with `baseSlot ++ key` preimages, including both scratch-memory write orders and address keys; full-word scalar storage reads and writes through a Vyper layout. Nested mappings use the same hash helper at each level. |

## Dependencies

External: `Ethereum.*` (evmlean — EVM semantics and opcode lemmas), `Stele` (the spec language and
its semantics), `ABI.Decode`, and Mathlib.

Within `Reasoning/`, imports flow upward:

```
Stepping   EVMWord ── SteleBody
    │         │
    ├── Memory ── MemCascade
    │      │
    │      ├── ABI
    │      └── Reach
    │           │
    └───────── Solc
                │
            Storage
             ├── Dispatch      (also Reach)
             └── ExternalCall  (also SteleBody)

Constructor ← Reach, SteleBody     Initcode ← EVMWord     JumpDest ← (Ethereum only)
```

The remaining extension modules have distinct responsibilities:

- `ABIComposite` extends `ABI` with tuple and dynamic decoders; `ABIViews` connects those
  encodings to compiler word operations and calldata guards. `ABICalldata` uses the encoder and
  the decoder of the `ABI` library with the word facts of `Memory`.
- `MemCascade` builds on `Memory`. `Solc` also imports it for scratch-memory layouts;
  `HeapMemory` adds heap invariants and dynamic layouts above `Solc`.
- `PackedStorage` extends `Storage`. `WordArithmetic` supplies the higher-level word bounds
  used by compiler and storage proofs, with `SteleBody` and `Initcode` also available.
- `TransientStorage` extends `Storage` and `SteleBody`; `TransientPackedStorage` extends it with
  the pure masks and field layouts from `PackedStorage`.
- `BytecodePatching` uses `Initcode`, `MemCascade`, and `Stele.Immutables` to connect bytecode
  splices to word writes and preserve decoding.
- `Immutables` uses `MemCascade` and `Reach` to prove decoding rules for named immutable layouts
  consumed by generated block summaries.
- `SolcRoutines` combines compiler primitives with heap, packed-storage, and word facts.
- `SteleArithmetic` combines source evaluation, ABI types, and word arithmetic. Its `RpowB`
  and `RpowBase` namespaces retain the two local-variable conventions for exponentiation.
- `SteleEffects` combines `SteleBody` and `Storage` with the balances and slot values of
  `EVM.Accounts`. `SteleAccounts` is the instance for the presence of accounts, with the calls
  covered by `ExternalCall` (`EVM.Presence`). `SteleBlocks` extends `SteleBody`.
- `StorageLoops` combines storage updates and word arithmetic for clearing and copying loops.
- `Vyper` combines the generic memory and storage facts with `Stele.VyperLayout`; it does not
  depend on a particular contract or bytecode.

Basic memory bounds and byte-array conversions live in `Memory`; write-cascade facts live in
`MemCascade`; compiler allocation and mapping-memory facts live in `Solc`. State projections
live in `Storage`, code-size/precompile facts in `ExternalCall`, and elementary source evaluation
in `SteleBody`. This keeps those facts beside their definitions instead of collecting them in
separate files by the contract from which they were extracted.

These modules do not import `Examples`. Contract-specific bytecode, selectors,
and storage layouts stay with their proofs. Where a proof is extracted from a concrete source
configuration, the original theorem remains as a specialization of the shared result.

## What belongs in the library

Extend the module that owns the relevant definitions when its dependencies permit it. A new
module should introduce a coherent abstraction or a necessary dependency layer. Before adding
a theorem, look for an existing statement with the same hypotheses and conclusion. Existing
public names for duplicate statements can remain as short applications of one shared proof.

A shared declaration should state a reusable property and have a name that describes that
property independently of its originating contract. For example, an address-word bound or an
ABI tuple encoder belongs here under an address or encoding name. Contract names and names of
individual contract operations should not be used to name shared facts.

Accepting arbitrary words or byte arrays is not sufficient by itself. A lemma can still encode
one contract's concrete memory layout, return buffer, fee constants, or local-variable program.
Keep those specializations in the owning contract directory. In particular:

- Revert-memory lemmas for particular buffer sizes and free-pointer values stay beside the
  corresponding contract traces. The parameterized memory and revert rules remain shared.
- Fixed decimal values, fee calculations, and the Pow example's concrete loop stay with their
  contract proofs.

Constants dictated by EVM, ABI, or a reusable compiler convention, such as 32-byte words,
160-bit addresses, and ABI field offsets, can appear in shared rules. The distinction is the
source of the constraint and the rule's reuse, rather than the absence of numeric literals.

## Where to look

- Run one opcode of a concrete trace → `Reach` (`RD.<op>`, with the decode fact from the bytecode file's `decodes_code`); `Stepping` (`<op>_xstep`) underneath.
- Word arithmetic side condition → `EVMWord`, `WordArithmetic`.
- Memory bounds, byte conversions, and basic read/write facts → `Memory`.
- Write cascades, scratch shapes, and sparse writes → `MemCascade`.
- Compiler memory conventions → `Solc`; heap allocation and dynamic layouts → `HeapMemory`.
- Decode calldata / encode a return value → `ABI`, `ABIComposite`, `ABIViews`,
  `ABICalldata`.
- A code shape the compiler emits → `Solc`, `SolcRoutines`.
- Storage, state projections, and account-map equality → `Storage`; packed values →
  `PackedStorage`; transient scalar facts → `TransientStorage`, `TransientPackedStorage`;
  clearing and copying loops → `StorageLoops`; Vyper mapping hashes and full-word leaves → `Vyper`.
- Code-size guards and precompile results → `ExternalCall`.
- Elementary source evaluation → `SteleBody`; arithmetic and exponentiation frames →
  `SteleArithmetic`.
- What a function body can do to the EVM state → `SteleEffects`, `SteleAccounts`; taking a body
  apart at a statement → `SteleBlocks`.
- The log of an event → `ABI` (`emitLog?_words`) and `Reach` (`logEntry_words`).
- Immutable bytecode patching and decode preservation → `BytecodePatching`.
- Named immutable layouts and generated-summary decoding → `Immutables`.
- Selector dispatch, connecting a trace to `runtimeRefinement` → `Dispatch`.
- An external call inside a function body → `ExternalCall` (EVM side: `RD.call` in `Reach`;
  Stele side: `SteleBody`).
- Constructor proofs → `Constructor`, `Initcode`.
- Jump-target validity → `JumpDest`.

## Build

`lake build Reasoning` builds the Reasoning modules. A bare `lake build` builds only `Stele`
(the default target) — use explicit targets.

After changing shared lemmas, check their callers with
`lake build Reasoning Examples EquiVM`.
