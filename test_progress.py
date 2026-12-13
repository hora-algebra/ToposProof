"""Keep the independent programme totals visible and in sync."""
from pathlib import Path
import unittest

import progress


ROOT = Path(__file__).resolve().parent
README, FIRST, SECOND = ((ROOT / p).read_text(encoding="utf-8")
                         for p in ("README.md", "MILESTONES.md", "NEXT.md"))


class Progress(unittest.TestCase):
    def test_published_totals(self):
        readme, second, results = progress.updated(README, FIRST, SECOND)
        self.assertEqual(README, readme)
        self.assertEqual(SECOND, second)
        self.assertEqual(results[0][1:], ["12 / 12", "50 / 50", "25 / 25", "25 / 25", "**100 / 100**"])

    def test_no_carry_over(self):
        empty = SECOND.replace("- [x] ", "- [ ] ")
        _, _, results = progress.updated(README, FIRST, empty)
        self.assertEqual(results[1][1:], ["0 / 10", "0 / 34", "0 / 33", "0 / 33", "**0 / 100**"])
        _, _, partial = progress.updated(README, FIRST, empty.replace("- [ ] ", "- [x] ", 1))
        self.assertEqual(partial[1][1], "0 / 10")
        self.assertEqual(partial[1][-1], "**3 / 100**")
        _, _, done = progress.updated(README, FIRST, empty.replace("- [ ] ", "- [x] "))
        self.assertEqual(done[1][1], "10 / 10")
        self.assertEqual(done[1][-1], "**100 / 100**")

    def test_bad_summaries(self):
        for bad in (SECOND.replace("**3**", "**2**", 1),
                    SECOND.replace("### P8", "### P7", 1),
                    SECOND.replace("**3**", "**?**", 1)):
            with self.assertRaises(ValueError):
                progress.updated(README, FIRST, bad)
        with self.assertRaises(ValueError):
            progress.updated(README.replace("<!-- scores -->", ""), FIRST, SECOND)
