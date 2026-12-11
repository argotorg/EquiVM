import unittest

from solc_snapshot_readers import generate


class SnapshotReaderTests(unittest.TestCase):
    def setUp(self):
        self.layout = {
            "storage": [
                {"label": "owner", "type": "addr", "slot": "3", "offset": 1},
                {"label": "allowance", "type": "outer", "slot": "5", "offset": 0},
                {"label": "data", "type": "bytes", "slot": "6", "offset": 0},
            ],
            "types": {
                "addr": {"encoding": "inplace", "label": "address", "numberOfBytes": "20"},
                "word": {"encoding": "inplace", "label": "uint256", "numberOfBytes": "32"},
                "outer": {"encoding": "mapping", "key": "addr", "value": "inner"},
                "inner": {"encoding": "mapping", "key": "addr", "value": "word"},
                "bytes": {"encoding": "bytes", "label": "bytes", "numberOfBytes": "32"},
            },
        }

    def test_packed_address(self):
        output = generate(self.layout, "Sample.Snapshot", ["owner"])
        self.assertIn("def readOwner (accounts : AccountMap) (owner : AccountAddress) :", output)
        self.assertIn("slot := (UInt256.ofNat 3), offset := 1, size := 20", output)
        self.assertIn("type := .address", output)

    def test_nested_mapping(self):
        output = generate(self.layout, "Sample.Snapshot", ["allowance"])
        self.assertIn("(key0 : AccountAddress) (key1 : AccountAddress) :\n    UInt256", output)
        self.assertIn("solidityMappingSlot (UInt256.ofNat 5) (UInt256.ofNat key0.val)", output)
        self.assertIn("solidityMappingSlot slot0 (UInt256.ofNat key1.val)", output)

    def test_unsupported_requested_field(self):
        with self.assertRaisesRegex(ValueError, "data: unsupported storage type bytes"):
            generate(self.layout, "Sample.Snapshot", ["data"])

    def test_ambiguous_name(self):
        self.layout["storage"].append(self.layout["storage"][0])
        with self.assertRaisesRegex(ValueError, "owner: expected one storage entry, found 2"):
            generate(self.layout, "Sample.Snapshot", ["owner"])


if __name__ == "__main__":
    unittest.main()
