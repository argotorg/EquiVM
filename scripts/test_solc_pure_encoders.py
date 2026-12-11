import unittest

from solc_pure_encoders import generate, returned_expression


class PureEncoderTests(unittest.TestCase):
    def test_nested_bytes_encoding_keeps_inner_tuple_as_one_argument(self):
        payload = {"type": "bytes", "parameter": "payload"}
        inner = {"type": "bytes", "builtin": "abi.encode", "args": [payload]}
        outer = {"type": "bytes", "builtin": "abi.encode", "args": [inner]}
        output = generate([{"name": "wrap", "parameters": [{"name": "payload", "type": "bytes"}], "body": outer}],
                          "Example.Encoding")
        self.assertIn("ABI.TypedEncode.bytesTail ((UInt256.ofNat (32)).toByteArray", output)
        self.assertIn("ABI.TypedEncode.bytesTail payload)", output)

    def test_multi_statement_body_is_rejected(self):
        fn = {"body": {"statements": [{"nodeType": "IfStatement"}, {"nodeType": "Return"}]}}
        with self.assertRaisesRegex(ValueError, "expected one statement"):
            returned_expression(fn, {})


if __name__ == "__main__":
    unittest.main()
