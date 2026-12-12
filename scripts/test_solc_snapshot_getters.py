import shutil
import tempfile
import unittest
from pathlib import Path

from solc_pure_encoders import compile_asts
from solc_snapshot_getters import generate_getters, project_getters


@unittest.skipUnless(shutil.which("solc"), "solc required for typed AST tests")
class SnapshotGetterTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "Packed.sol").write_text("""
                pragma solidity ^0.8.20;
                uint32 constant DEFAULT_LIMIT = uint32(1) << 20;
                library Packed {
                    struct Words { mapping(uint256 => uint256) words; }
                    struct Directory { mapping(bytes32 => bytes32) values; mapping(bytes32 => uint256) index; }
                    function lookup(Directory storage self, bytes32 key) internal view returns (bool, bytes32) {
                        bytes32 value = self.values[key];
                        if (value == bytes32(0)) return (self.index[key] != 0, bytes32(0));
                        else return (true, value);
                    }
                    function resolve(Directory storage self, uint256 id) internal view returns (bool, address) {
                        (bool present, bytes32 word) = lookup(self, bytes32(id));
                        return (present, address(uint160(uint256(word))));
                    }
                    function at(Words storage self, uint256 i) internal view returns (uint16 result) {
                        unchecked {
                            uint256 word = self.words[i / 16];
                            uint256 offset = (i & 15) * 16;
                            result = uint16(word >> offset);
                        }
                    }
                }
            """)
            (root / "Sample.sol").write_text("""
                pragma solidity ^0.8.20;
                import "./Packed.sol";
                contract Sample {
                    using Packed for Packed.Words;
                    using Packed for Packed.Directory;
                    Packed.Directory directory;
                    function owner(uint256 key) public view returns (address result) {
                        (, result) = directory.resolve(key);
                    }
                    function present(uint256 key) public view returns (bool) {
                        (bool found,) = directory.resolve(key);
                        return found;
                    }
                    function checkedPair() internal view returns (uint256, bool) { return (id + id, enabled); }
                    function externalPair() internal view returns (uint32, bool) { return (this.limit(msg.sender), enabled); }
                    function discardSum() external view returns (bool result) { (, result) = checkedPair(); }
                    function discardCall() external view returns (bool result) { (, result) = externalPair(); }
                    function otherTarget(uint256 key) external view returns (address result) {
                        address other;
                        (, other) = directory.resolve(key);
                    }
                    struct Rule { bool active; uint32 limit; }
                    mapping(address => Rule) rules;
                    mapping(address => Packed.Words) history;
                    mapping(bytes32 => uint256) indexes;
                    uint32 fallbackLimit;
                    function limit(address user) public view returns (uint32) {
                        Rule memory r = rules[user];
                        if (r.active) return r.limit;
                        else return fallbackLimit;
                    }
                    function at(address user, uint256 index) external view returns (uint256) {
                        return history[user].at(index);
                    }
                    function contains(address account) external view returns (bool) {
                        return indexes[bytes32(uint256(uint160(account)))] != 0;
                    }
                    bytes32 constant KEY = keccak256("abc");
                    bytes32 constant DEFAULT = 0x00;
                    function member(bytes32 key) public view returns (bool) {
                        if (key == DEFAULT) return this.limit(msg.sender) > 0;
                        return indexes[key] != 0;
                    }
                    function fixedKey() external view returns (bool) { return member(KEY); }
                    function defaultKey() external view returns (bool) { return member(DEFAULT); }
                    function sameKey() external view returns (bool) {
                        return KEY == keccak256(hex"616263");
                    }
                    function withElse() external view returns (bool) {
                        if (KEY != keccak256(hex"616263")) return true;
                        else return false;
                        return indexes[KEY] != 0;
                    }
                    function lowBits() external view returns (uint256) {
                        return uint256(uint8(fallbackLimit));
                    }
                    function current(address user) public view returns (uint32) {
                        uint32 local = limit(user);
                        return local > fallbackLimit ? local : fallbackLimit;
                    }
                    enum Mode { First, Second }
                    Mode mode;
                    uint256 id;
                    bool enabled;
                    uint256 constant VERSION = 2;
                    function effectiveLimit() internal view returns (uint32) {
                        return fallbackLimit == 0 ? DEFAULT_LIMIT : fallbackLimit;
                    }
                    function configHash() external view returns (bytes32) {
                        return keccak256(abi.encodePacked(id, VERSION, uint256(effectiveLimit()),
                                                          uint256(mode), uint256(enabled ? 1 : 0)));
                    }
                    function narrow() external view returns (bytes32) {
                        return keccak256(abi.encodePacked(id, fallbackLimit));
                    }
                    function repeated() external view returns (bytes32) {
                        return keccak256(abi.encode(id, id));
                    }
                    modifier guarded() { require(fallbackLimit > 0); _; }
                    function checked() external view guarded returns (uint32) { return fallbackLimit; }
                    function unsafeProduct(uint256 i) external view returns (uint256) { return i * 2; }
                    function externalCall(address user) public view returns (uint32) { return this.limit(user); }
                    function zeroDivisor(uint256 i) external view returns (uint256) { return i / fallbackLimit; }
                    function total(address user) public view returns (uint256) {
                        return id + rules[user].limit;
                    }
                    function indirect(address user) external view returns (uint256) { return total(user); }
                    function wrapping() external view returns (uint256) { unchecked { return id + id; } }
                    function narrowSum() external view returns (uint32) { return fallbackLimit + fallbackLimit; }
                    function conditional() external view returns (uint256) {
                        if (enabled) return id + id;
                        else return id;
                    }
                    function ignores(uint256) internal view returns (uint256) { return id; }
                    function discarded(address user) external view returns (uint256) { return ignores(total(user)); }
                    function recursive() public view returns (uint256) { return recursive(); }
                }
            """)
            cls.trees = compile_asts("solc", root, "Sample.sol", [])

    def project(self, *names):
        return project_getters(self.trees, "Sample.sol", "Sample", list(names))

    def test_inlines_storage_library_and_retains_both_sources(self):
        getters, sources = self.project("at")
        self.assertEqual(sources, ["Packed.sol", "Sample.sol"])
        text = generate_getters(getters, {"history.words": "history_words"})
        self.assertIn("view.«history_words» arg0 (UInt256.ofNat (arg1 / 16))", text)
        self.assertIn(">>> ((arg1 &&& 15) * 16)) % 2 ^ 16", text)

    def test_selects_tuple_value_including_zero_and_truncates_to_address(self):
        getters, sources = self.project("owner")
        self.assertEqual(sources, ["Packed.sol", "Sample.sol"])
        text = generate_getters(getters, {"directory.values": "values"})
        self.assertIn("(AccountAddress.ofNat ((view.«values» (UInt256.ofNat arg0)).toNat % 2 ^ 160))", text)

    def test_tuple_flag_still_observes_membership_for_a_zero_value(self):
        getters, _ = self.project("present")
        readers = {"directory.values": "values", "directory.index": "index"}
        text = generate_getters(getters, readers)
        self.assertIn("if ((view.«values» (UInt256.ofNat arg0)) == (UInt256.ofNat 0))", text)
        self.assertIn("then ((view.«index» (UInt256.ofNat arg0)).toNat != 0) else true", text)

    def test_reject_unsupported_tuple_components_even_when_discarded(self):
        for name in ("discardSum", "discardCall", "otherTarget"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.project(name)

    def test_branch_through_internal_call_and_struct_local(self):
        getters, _ = self.project("current")
        text = generate_getters(getters, {"rules.active": "active", "rules.limit": "limit",
                                          "fallbackLimit": "fallbackLimit"})
        self.assertIn("if (view.«active» arg0) then (view.«limit» arg0) else (view.«fallbackLimit»)", text)
        self.assertIn(" > (view.«fallbackLimit»)", text)

    def test_casts_preserve_low_bits_and_address_keys(self):
        getters, _ = self.project("contains", "lowBits")
        text = generate_getters(getters, {"indexes": "indexes", "fallbackLimit": "fallbackLimit"})
        self.assertIn("(view.«indexes» (UInt256.ofNat arg0.val)).toNat != 0", text)
        self.assertIn("(view.«fallbackLimit») % 2 ^ 8", text)

    def test_specialize_fixed_key_without_skipping_unknown_or_live_guards(self):
        getters, _ = self.project("fixedKey", "sameKey")
        text = generate_getters(getters, {"indexes": "indexes"})
        key = int("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45", 16)
        self.assertIn(f"(view.«indexes» (UInt256.ofNat {key})).toNat != 0", text)
        self.assertIn(" : Bool :=\n  true", text)
        for name in ("member", "defaultKey", "withElse"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.project(name)

    def test_hash_preserves_effective_inputs_and_fixed_words(self):
        getters, sources = self.project("configHash")
        self.assertEqual(sources, ["Packed.sol", "Sample.sol"])
        fields = ["id", "fallbackLimit", "mode", "enabled"]
        text = generate_getters(getters, {k: k for k in fields})
        self.assertIn("structure ConfigHashInput where\n  «id» : UInt256\n  «fallbackLimit» : Nat"
                      "\n  «mode» : Nat\n  «enabled» : Bool", text)
        self.assertIn("input.«id».toByteArray ++\n    (UInt256.ofNat 2).toByteArray", text)
        self.assertIn("if input.«enabled» then 1 else 0", text)
        self.assertIn("then 1048576 else (view.«fallbackLimit»)", text)
        self.assertIn("view.«configHashInput».hash", text)

    def test_hash_rejects_non_words_and_ambiguous_inputs(self):
        with self.assertRaisesRegex(ValueError, "full ABI words"):
            self.project("narrow")
        getters, _ = self.project("repeated")
        with self.assertRaisesRegex(ValueError, "distinct snapshot field"):
            generate_getters(getters, {"id": "id"})

    def test_final_storage_sum_retains_overflow_check_and_arguments(self):
        getters, _ = self.project("total", "indirect")
        readers = {"id": "id", "rules.limit": "limit"}
        text = generate_getters(getters, readers)
        self.assertIn("(view.«id»).toNat + (view.«limit» arg0)", text)
        self.assertIn("let sum := view.«indirectSum» arg0", text)
        self.assertIn("if sum < 2 ^ 256 then some sum else none", text)
        with self.assertRaisesRegex(ValueError, "distinct sum name"):
            generate_getters(getters, {**readers, "other": "totalSum"})
        for name in ("wrapping", "narrowSum", "conditional", "discarded"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.project(name)

    def test_reject_unsupported_bodies(self):
        for name in ("checked", "unsafeProduct", "externalCall", "zeroDivisor", "recursive"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                self.project(name)

    def test_reject_missing_or_ambiguous_reader(self):
        getters, _ = self.project("contains")
        with self.assertRaisesRegex(ValueError, "requires a snapshot reader"):
            generate_getters(getters, {})
        with self.assertRaisesRegex(ValueError, "duplicate getter"):
            generate_getters(getters, {"indexes": "contains"})


if __name__ == "__main__":
    unittest.main()
