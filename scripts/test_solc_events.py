import unittest

from solc_events import generate_event


def event(*inputs):
    return {"type": "event", "name": "Seen", "anonymous": False, "inputs": list(inputs)}


class EventTests(unittest.TestCase):
    def test_dynamic_indexed_values_are_raw_words_in_declaration_order(self):
        source = event(
            {"name": "_key", "type": "bytes", "indexed": True},
            {"name": "memo", "type": "string", "indexed": False},
            {"name": "", "type": "tuple[]", "indexed": True,
             "components": [{"type": "address"}, {"type": "uint256"}]},
        )
        code = "\n".join(generate_event(source, with_view=True))
        self.assertIn('KEC "Seen(bytes,string,(address,uint256)[])".toUTF8', code)
        self.assertIn("[topic, keyTopic, word2]", code)
        self.assertIn("| [keyTopic, word2], data => some ⟨fromLog data, keyTopic, word2⟩", code)
        self.assertIn("| _, _ => none", code)

    def test_no_indexed_words(self):
        self.assertNotIn("emissions", "\n".join(generate_event(event())))
        code = "\n".join(generate_event(event(), with_view=True))
        self.assertIn("List LogEntry → List View", code)
        self.assertIn("| [], data => some (fromLog data)", code)

    def test_ambiguous_names(self):
        fields = [{"type": "address", "name": n, "indexed": True} for n in ("_to", "to", "a$b")]
        self.assertIn("[topic, toTopic, word1, word2]", "\n".join(generate_event(event(*fields))))

    def test_invalid_shapes(self):
        indexed = {"type": "bytes32", "indexed": True}
        for item in [dict(event(), type="function"), dict(event(), anonymous=True),
                     event(*([indexed] * 4)), event({"type": "address"}), event(dict(indexed, indexed=1))]:
            with self.subTest(entry=item), self.assertRaises(ValueError):
                generate_event(item)
