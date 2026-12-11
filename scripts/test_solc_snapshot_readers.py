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

    def test_location_inputs_retain_key_types_without_an_account(self):
        output = generate(self.layout, "Sample", ["allowance", "allowance.@inputs"],
                          anchored=True, with_view=True)
        self.assertIn("def inputsAllowance (baseSlot : UInt256) (key0 : AccountAddress) "
                      "(key1 : AccountAddress) :\n    List ByteArray", output)
        self.assertIn("[(UInt256.ofNat key0.val).toByteArray ++ "
                      "(baseSlot + (UInt256.ofNat 5)).toByteArray,", output)
        self.assertIn("(UInt256.ofNat key1.val).toByteArray ++ slot0.toByteArray]", output)
        self.assertNotIn("view.read inputsAllowance", output)

    def test_dynamic_key_bytes_are_not_padded(self):
        self.layout["types"]["outer"]["key"] = "bytes"
        output = generate(self.layout, "Sample", ["allowance.@inputs"])
        self.assertIn("let slot0 := uInt256OfByteArray (KEC (key0 ++ (UInt256.ofNat 5).toByteArray))", output)
        self.assertIn("[key0 ++ (UInt256.ofNat 5).toByteArray,", output)

    def test_raw_boolean_preserves_the_packed_byte(self):
        self.layout["types"]["flag"] = {"encoding": "inplace", "label": "bool", "numberOfBytes": "1"}
        self.layout["storage"].append({"label": "flag", "type": "flag", "slot": "3", "offset": 21})
        output = generate(self.layout, "Sample", ["flag.@raw"], with_view=True)
        self.assertIn("offset := 21, size := 1", output)
        self.assertIn("type := .int (.uint ⟨8, by decide⟩)", output)
        self.assertIn("abbrev View.«flag_raw» (view : View) := view.read readFlag_Raw", output)

    def test_reject_invalid_observations(self):
        with self.assertRaisesRegex(ValueError, "no mapping or array hashes"):
            generate(self.layout, "Sample", ["owner.@inputs"])
        with self.assertRaisesRegex(ValueError, "unsupported storage type"):
            generate(self.layout, "Sample", ["data.@raw"])

    def test_bytes_and_anchored_location(self):
        output = generate(self.layout, "Sample.Snapshot", ["data", "data.@slot"], anchored=True)
        self.assertIn("solidityStorageBytesUnchecked load (baseSlot + (UInt256.ofNat 6))", output)
        self.assertIn("def slotData (baseSlot : UInt256)", output)

    def test_mapping_to_struct_then_array(self):
        types = self.layout["types"]
        types["inner"]["value"] = "config"
        types["config"] = {"encoding": "inplace", "members": [
            {"label": "values", "type": "array", "slot": "1", "offset": 0},
        ]}
        types["array"] = {"encoding": "dynamic_array", "base": "word"}
        output = generate(self.layout, "Sample.Snapshot", ["allowance.values.[].@word"])
        self.assertIn("solidityMappingSlot slot0 (UInt256.ofNat key1.val)", output)
        self.assertIn("solidityBytesDataBaseSlot (slot1 + (UInt256.ofNat 1)) + index2", output)

        output = generate(self.layout, "Sample", ["allowance.values.[].@inputs"])
        self.assertIn("(_index2 : UInt256)", output)
        self.assertIn("(slot1 + (UInt256.ofNat 1)).toByteArray]", output)

    def test_reject_packed_array_elements(self):
        self.layout["types"]["array"] = {"encoding": "dynamic_array", "base": "bool"}
        self.layout["types"]["bool"] = {"encoding": "inplace", "label": "bool", "numberOfBytes": "1"}
        self.layout["storage"].append({"label": "flags", "type": "array", "slot": "7", "offset": 0})
        with self.assertRaisesRegex(ValueError, "packed dynamic array elements are unsupported"):
            generate(self.layout, "Sample.Snapshot", ["flags.[]"])

    def test_view_binds_the_account_and_retains_mapping_keys(self):
        output = generate(self.layout, "Sample.Snapshot", ["owner", "allowance", "data.@slot"],
                          anchored=True, with_view=True)
        self.assertIn("reader view.accountMap view.storageOwner view.baseSlot", output)
        self.assertIn("abbrev View.«owner» (view : View) := view.read readOwner", output)
        self.assertIn("abbrev View.«allowance» (view : View) := view.read readAllowance", output)
        self.assertNotIn("abbrev View.«data»", output)

    def test_view_names_can_be_relative_to_a_wrapper_struct(self):
        self.layout["types"]["struct"] = {"encoding": "inplace", "members": [
            {"label": "owner", "type": "addr", "slot": "0", "offset": 0},
        ]}
        self.layout["storage"].append({"label": "state", "type": "struct", "slot": "7", "offset": 0})
        output = generate(self.layout, "Sample.Snapshot", ["state.owner"], view_root="state")
        self.assertIn("abbrev View.«owner» (view : View) := view.read readState_Owner", output)

    def test_ambiguous_name(self):
        self.layout["storage"].append(self.layout["storage"][0])
        with self.assertRaisesRegex(ValueError, "owner: expected one storage entry, found 2"):
            generate(self.layout, "Sample.Snapshot", ["owner"])


if __name__ == "__main__":
    unittest.main()
