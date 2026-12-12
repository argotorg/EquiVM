import shutil
import tempfile
import unittest
from pathlib import Path

from solc_pure_encoders import (byte_parts, compile_asts, compile_units, generate, project_encoders,
                                returned_expression)
from solc_struct_codecs import abi_fields, generate_struct


class PureEncoderTests(unittest.TestCase):
    def test_nested_bytes_encoding_keeps_inner_tuple_as_one_argument(self):
        payload = {"type": "bytes", "parameter": "payload"}
        inner = {"type": "bytes", "builtin": "abi.encode", "args": [payload]}
        outer = {"type": "bytes", "builtin": "abi.encode", "args": [inner]}
        output = generate([{"name": "wrap", "parameters": [{"name": "payload", "type": "bytes"}], "body": outer}],
                          "Example.Encoding")
        self.assertIn("ABI.TypedEncode.bytesTail ((UInt256.ofNat (32)).toByteArray", output)
        self.assertIn("ABI.TypedEncode.bytesTail payload)", output)

    def test_packed_words_preserve_hash_domain_and_order(self):
        expr = {"builtin": "abi.encodePacked", "args": [
            {"type": "bytes32", "keccakLiteral": "01ff"},
            {"type": "bytes32", "parameter": "root"},
            {"type": "uint256", "parameter": "n"}]}
        self.assertEqual(byte_parts(expr), ["KEC ⟨#[1, 255]⟩", "(root).toByteArray", "(n).toByteArray"])

    def test_packed_non_words_rejected(self):
        for ty in ("address", "bytes1", "bytes"):
            with self.assertRaisesRegex(ValueError, "unsupported packed field"):
                byte_parts({"builtin": "abi.encodePacked", "args": [{"type": ty, "parameter": "x"}]})

    def test_preimage_is_used_by_digest_and_cannot_shadow_an_encoder(self):
        payload = {"type": "bytes", "parameter": "data"}
        fn = {"name": "digest", "parameters": [{"name": "data", "type": "bytes"}],
              "body": {"type": "bytes32", "builtin": "keccak256", "args": [payload]}}
        self.assertNotIn("digestInput", generate([fn], "Example"))
        text = generate([fn], "Example", with_preimages=True)
        self.assertIn("def digestInput (data : ByteArray) : ByteArray :=", text)
        self.assertIn("KEC (digestInput data)", text)
        other = {**fn, "name": "digestInput", "body": payload}
        for encoders in ([fn, other], [other, fn]):
            with self.assertRaisesRegex(ValueError, "duplicate Lean encoder"):
                generate(encoders, "Example", with_preimages=True)

    @unittest.skipUnless(shutil.which("solc"), "solc required for typed AST test")
    def test_select_ast_and_interface_abi_in_one_compilation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "I.sol").write_text("interface I { function read() external view returns (address); }")
            (root / "Impl.sol").write_text("""
                import "./I.sol";
                contract Impl is I {
                    function read() external view returns (address) { return address(this); }
                }
            """)
            outputs = {"I.sol": {"I": ["abi"]}, "Impl.sol": {"": ["ast"], "Impl": ["abi"]}}
            result = compile_units("solc", root, outputs.keys(), [], outputs)
            self.assertEqual(result["contracts"]["I.sol"]["I"]["abi"], result["contracts"]["Impl.sol"]["Impl"]["abi"])
            self.assertNotIn("ast", result["sources"]["I.sol"])
            self.assertEqual(result["sources"]["Impl.sol"]["ast"]["nodeType"], "SourceUnit")
            (root / "I.sol").write_text("interface I {")
            with self.assertRaisesRegex(ValueError, "ParserError"):
                compile_units("solc", root, outputs.keys(), [], outputs)

    @unittest.skipUnless(shutil.which("solc"), "solc required for typed AST test")
    def test_solc_hash_tag_and_result_cast(self):
        with tempfile.TemporaryDirectory() as tmp:
            unit = "Example.sol"
            (Path(tmp) / unit).write_text("""
                pragma solidity ^0.8.20;
                bytes4 constant TAG = bytes4(keccak256("transfer(address,uint256)"));
                library Example {
                    function digest(bytes32 item) internal pure returns (uint256) {
                        return uint256(keccak256(abi.encode(TAG, item)));
                    }
                    function truncate(bytes32 item) internal pure returns (bytes4) {
                        return bytes4(item);
                    }
                }
            """)
            asts = compile_asts("solc", Path(tmp), unit, [])
        encoders = project_encoders(asts, unit, "Example", {"digest"})
        text = generate(encoders, "Example", with_preimages=True)
        self.assertIn(f"UInt32.ofNat {0xa9059cbb}", text)
        self.assertIn("Array.replicate 28 0", text)
        self.assertIn("def digest (item : UInt256) : UInt256 :=", text)
        with self.assertRaisesRegex(ValueError, "unsupported expression"):
            project_encoders(asts, unit, "Example", {"truncate"})

    @unittest.skipUnless(shutil.which("solc"), "solc required for typed AST test")
    def test_hash_to_low_address_and_abi_uint_widths(self):
        with tempfile.TemporaryDirectory() as tmp:
            unit = "Example.sol"
            (Path(tmp) / unit).write_text("""
                pragma solidity ^0.8.20;
                library Example {
                    function fields(bytes32 tag, uint32 size, bytes32 data) internal pure returns (bytes memory) {
                        return abi.encode(tag, size, data);
                    }
                    function low(bytes memory data) internal pure returns (address) {
                        return address(uint160(uint256(keccak256(bytes.concat(bytes32(0), data)))));
                    }
                    function high(bytes memory data) internal pure returns (address) {
                        return address(bytes20(keccak256(data)));
                    }
                }
            """)
            asts = compile_asts("solc", Path(tmp), unit, [])
        text = generate(project_encoders(asts, unit, "Example", {"fields", "low"}), "Example")
        self.assertIn("(size : UInt32)", text)
        self.assertIn("tag.toByteArray ++\n    (UInt256.ofNat (size.toNat)).toByteArray ++\n    data.toByteArray", text)
        self.assertIn("AccountAddress.ofUInt256 (uInt256OfByteArray (KEC (", text)
        self.assertIn("(UInt256.ofNat 0).toByteArray ++\n      data", text)
        with self.assertRaisesRegex(ValueError, "unsupported expression"):
            project_encoders(asts, unit, "Example", {"high"})

    @unittest.skipUnless(shutil.which("solc"), "solc required for typed AST test")
    def test_contract_encoders_only_use_concrete_pure_bodies(self):
        with tempfile.TemporaryDirectory() as tmp:
            root, unit = Path(tmp), "Receipt.sol"
            (root / unit).write_text("""
                contract Base {
                    function inherited() internal pure returns (bytes memory) { return abi.encode(); }
                }
                contract Receipt is Base {
                    function _commit(bytes32 a, bytes32 b) internal pure returns (bytes32) {
                        return keccak256(abi.encodePacked(a, b));
                    }
                    function vary() internal virtual pure returns (bytes memory) { return abi.encode(); }
                    function read() internal view returns (bytes memory) { return abi.encode(msg.sender); }
                    modifier guard() { _; }
                    function guarded() internal pure guard returns (bytes memory) { return abi.encode(); }
                }
            """)
            trees = compile_asts("solc", root, unit, [])
        with self.assertRaisesRegex(ValueError, "expected one library"):
            project_encoders(trees, unit, "Receipt", {"_commit"})
        encoders = project_encoders(trees, unit, "Receipt", {"_commit"}, kind="contract")
        text = generate(encoders, "Sample.Receipt", with_preimages=True)
        self.assertIn("def _commitInput (a : UInt256) (b : UInt256)", text)
        self.assertIn("KEC (_commitInput a b)", text)
        for name in ("inherited", "vary", "read", "guarded"):
            with self.subTest(name=name), self.assertRaises(ValueError):
                project_encoders(trees, unit, "Receipt", {name}, kind="contract")

    def test_multi_statement_body_is_rejected(self):
        fn = {"body": {"statements": [{"nodeType": "IfStatement"}, {"nodeType": "Return"}]}}
        with self.assertRaisesRegex(ValueError, "expected one statement"):
            returned_expression(fn, {})


class StructCodecTests(unittest.TestCase):
    def test_argument_list_omits_outer_offset_only(self):
        fields = [{"name": "tag", "type": "bytes4"}, {"name": "data", "type": "bytes"}]
        text = generate_struct("Call", fields, argument_list=True, with_hash=False)
        self.assertIn("«tag» : UInt32", text)
        self.assertIn("(UInt256.ofNat (64)).toByteArray", text)
        self.assertNotIn("(UInt256.ofNat (32)).toByteArray", text)
        self.assertNotIn("def Call.hash", text)
        self.assertIn("(UInt256.ofNat (32)).toByteArray", generate_struct("Call", fields))
        self.assertNotIn("replicate", generate_struct("Tag", fields[:1], packed=True))

    def test_zero_value_is_optional_and_keeps_array_lengths(self):
        fields = [{"name": name, "type": ty} for name, ty in [
            ("number", "uint256"), ("owner", "address"), ("enabled", "bool"), ("tag", "bytes4"),
            ("slots", "uint256[3]"), ("payload", "bytes"), ("values", "bytes32[]")]]
        original = generate_struct("Packet", fields)
        output = generate_struct("Packet", fields, with_zero=True)
        self.assertNotIn("Packet.zero", original)
        self.assertEqual(output.split("def Packet.encoding")[1], original.split("def Packet.encoding")[1])
        self.assertIn("""def Packet.zero : Packet where
  «number» := UInt256.ofNat 0
  «owner» := AccountAddress.ofNat 0
  «enabled» := false
  «tag» := 0
  «slots» := Vector.replicate 3 (UInt256.ofNat 0)
  «payload» := ByteArray.empty
  «values» := []""", output)

    def test_zero_projection_conflict_only_when_requested(self):
        fields = [{"name": "zero", "type": "uint8"}]
        self.assertIn("«zero» : UInt8", generate_struct("Example", fields))
        with self.assertRaisesRegex(ValueError, "conflicts with a field"):
            generate_struct("Example", fields, with_zero=True)

    def test_dynamic_offsets_include_inline_arrays(self):
        output = generate_struct("Example", [
            {"name": "words", "type": "uint256[4]"},
            {"name": "left", "type": "bytes"},
            {"name": "right", "type": "uint256[]"},
        ])
        self.assertIn("(UInt256.ofNat (32)).toByteArray", output)
        self.assertIn("(UInt256.ofNat (192)).toByteArray", output)
        self.assertIn("(UInt256.ofNat (192 + tail_left.size)).toByteArray", output)

    def test_abi_struct_shape_can_occur_at_more_than_one_entry_point(self):
        fields = [{"name": "number", "type": "uint16"}]
        inputs = [{"name": name, "type": "tuple", "internalType": "struct Test.Data",
                   "components": fields} for name in ("left", "right")]
        self.assertEqual(abi_fields([{"inputs": inputs}], "Test.Data"), fields)
        self.assertIn(".extract 30 32", generate_struct("Data", fields, packed=True))

    def test_fixed_byte_is_left_aligned(self):
        fields = [{"name": "tag", "type": "bytes1"}, {"name": "keys", "type": "bytes32[]"}]
        output = generate_struct("Example", fields)
        self.assertIn("⟨#[value.«tag»]⟩ : ByteArray) ++ ⟨Array.replicate 31 0⟩", output)
        self.assertIn("(UInt256.ofNat (64)).toByteArray", output)

    def test_unsupported_packed_bytes_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "unsupported packed ABI type bytes"):
            generate_struct("Example", [{"name": "payload", "type": "bytes"}], packed=True)


if __name__ == "__main__":
    unittest.main()
