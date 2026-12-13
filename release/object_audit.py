"""Calculate object-language assumptions directly from checked proof trees."""
from pathlib import Path
import hashlib
import json
import sys

ROOT = Path(__file__).resolve().parents[1]
if __name__ == "__main__":
    sys.path.insert(0, str(ROOT))

from developments import sdg, tangent
import theory as th
import toposproof as tp


def digest(data):
    canonical = json.dumps(data, separators=(",", ":"), sort_keys=True).encode()
    return hashlib.sha256(canonical).hexdigest()


def summarize(label, t, cert):
    report, core = th.verify(t, cert)
    tp.replay(core)
    key = report["theorem"]
    axioms = report["dependencies"][key]
    if axioms != sorted(cert["assumptions"]):
        raise ValueError(f"{key} differs from checked dependencies")
    print(label, key, digest(core), " ".join(axioms) or "none")


def audit(label, spec, book):
    theory = th.Theory(spec)
    rows = [th.compiled_row(theory, row) for row in book["theorems"]]
    print(label, "declaration-hash", digest(spec))
    for row in rows:
        cert = th.seal(theory, rows, row["name"])
        summarize(label, theory, cert)


def main():
    print("Object audit. Columns are theory, target, SHA-256 of closed core, used axioms.")
    for p in sorted((ROOT / "examples").glob("*.json")):
        core = tp.compile_source(tp.load(p))
        tp.replay(core)
        print("pure", p.stem, digest(core), "none")
    d = ROOT / "examples/theories"
    src = th.Theory(tp.load(d / "idempotent.json"))
    dst = th.Theory(tp.load(d / "retraction.json"))
    cert = th.compile_book(src, tp.load(d / "image.json"))
    summarize("idempotent", src, cert)
    i = th.Interpretation(src, dst, tp.load(d / "split.json"))
    summarize("retraction", dst, i.translate(cert))
    audit("sdg", sdg.sdg(), sdg.book())
    audit("tangent", tangent.tangent(), tangent.book())


if __name__ == "__main__":
    main()
