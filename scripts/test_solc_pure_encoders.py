import unittest

from solc_pure_encoders import byte_parts, generate, returned_expression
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

    def test_multi_statement_body_is_rejected(self):
        fn = {"body": {"statements": [{"nodeType": "IfStatement"}, {"nodeType": "Return"}]}}
        with self.assertRaisesRegex(ValueError, "expected one statement"):
            returned_expression(fn, {})


class StructCodecTests(unittest.TestCase):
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
