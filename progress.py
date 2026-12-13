"""Check the two independent acceptance tables. Run with --write to refresh the summaries."""
import argparse
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
ORDER = ("P", "G", "R")
TITLES = ("Platform", "General relativity", "Representations")
PROGRAMMES = (("First", "MILESTONES.md", (6, 3, 3)), ("Second", "NEXT.md", (4, 3, 3)))


def score(source, counts):
    found = re.split(r"^### ([PGR]\d+)\n", source, flags=re.M)
    rows = {}
    for key, body in zip(found[1::2], found[2::2], strict=True):
        if key in rows:
            raise ValueError("duplicate milestone " + key)
        heading = re.match(r"\s*\*\*.+? · (\d+) points\*\*", body)
        tests = [line for line in body.splitlines() if line.startswith("- [")]
        checks = [re.match(r"^- \[([ x])\] \*\*([1-9]\d*)\*\* \S", line) for line in tests]
        if not heading or not checks or not all(checks):
            raise ValueError("malformed score for " + key)
        total = sum(int(m[2]) for m in checks)
        if total != int(heading[1]):
            raise ValueError("weights differ from heading for " + key)
        rows[key] = (sum(int(m[2]) for m in checks if m[1] == "x"), total)
    if tuple(sum(k[0] == t for k in rows) for t in ORDER) != counts:
        raise ValueError("unexpected number of milestones")
    if sum(x[1] for x in rows.values()) != 100:
        raise ValueError("milestone weights must add to 100")
    return rows


def summary(label, path, rows):
    closed = sum(n == w for n, w in rows.values())
    points = sum(n for n, _ in rows.values())
    tracks = []
    for key in ORDER:
        selected = [s for k, s in rows.items() if k[0] == key]
        tracks.append(f"{sum(n for n, _ in selected)} / {sum(w for _, w in selected)}")
    return [f"[{label}]({path})", f"{closed} / {len(rows)}", *tracks, f"**{points} / 100**"]


def table(results):
    header = ["Programme", "Milestones complete", *TITLES, "Accepted points"]
    columns = [header, ["---", *(["---:"] * (len(header)-1))], *results]
    return "\n".join("| " + " | ".join(row) + " |" for row in columns)


def replace_one(pattern, repl, text):
    updated, n = re.subn(pattern, repl, text, flags=re.M)
    if n != 1:
        raise ValueError("expected one summary matching " + pattern)
    return updated


def updated(readme, first, second):
    results = [summary(label, path, score(text, counts))
               for (label, path, counts), text in zip(PROGRAMMES, (first, second), strict=True)]
    readme = replace_one(r"(?s:<!-- scores -->.*?<!-- /scores -->)",
                         "<!-- scores -->\n" + table(results) + "\n<!-- /scores -->", readme)
    current = results[1]
    for title, value in zip(TITLES, current[2:5], strict=True):
        second = replace_one(r"^(\| " + title + r" \| [^|]+ \| )\d+ / \d+ \|$",
                             lambda m: m[1] + value + " |", second)
    second = replace_one(r"^\| Total \| .* \|$",
                         f"| Total | {current[1].replace(' / ', ' of ')} milestones | "
                         f"{current[-1].strip('*')} |", second)
    return readme, second, results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    paths = [ROOT / p for p in ("README.md", "MILESTONES.md", "NEXT.md")]
    texts = [p.read_text(encoding="utf-8") for p in paths]
    readme, second, results = updated(*texts)
    print(table(results))
    for i, content in [(0, readme), (2, second)]:
        if content != texts[i]:
            if not args.write:
                raise SystemExit(f"Stale summary in {paths[i].name}")
            paths[i].write_text(content, encoding="utf-8")


if __name__ == "__main__":
    main()
