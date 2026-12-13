"""Small additive signature for a portable idempotent splitting theorem."""
import argparse
import json

from prooflib import Book, app, arr, atom, eq, forall, hyp

V = atom("V")
END = arr(V, V)
Z = "vzero"


def vs(*names):
    return [(x, V) for x in names]


def plus(x, y):
    return app("plus", x, y)


def minus(x, y):
    return app("minus", x, y)


def additive(f, op=plus):
    x, y = "x", "y"
    return forall(vs(x, y), eq(app(f, op(x, y)), op(app(f, x), app(f, y))))


def idem(f):
    return forall(vs("x"), eq(app(f, app(f, "x")), app(f, "x")))


def signature():
    return {Z: V, "plus": arr(V, V, V), "minus": arr(V, V, V)}


def small():
    x, y = "x", "y"
    axioms = {
        "v_zero": forall(vs(x), eq(plus(Z, x), x)),
        "sub_self": forall(vs(x), eq(minus(x, x), Z)),
        "sub_add": forall(vs(x, y), eq(plus(minus(x, y), y), x)),
        "add_sub": forall(vs(x, y), eq(minus(plus(x, y), y), x)),
    }
    return dict(sorts=["V"], operations=signature(), axioms=axioms)


def prove_split(b):
    """Two-sided inverse laws. Fixed points are exactly image elements."""
    f, v, k, w = "e", "v", "k", "w"
    ev = app(f, v)
    u = minus(v, ev)
    # The left conjunct gives the inverse at v, with its two membership proofs.
    add, sub, idem_f = additive(f), additive(f, minus), idem(f)
    ev_fixed = hyp(0, idem_f).at(v)
    in_kernel = hyp(1, sub).at(v, ev).then(
        ev_fixed.under(lambda z: minus(ev, z)), b["sub_self"].at(ev))
    split = in_kernel.both(ev_fixed).both(b["sub_add"].at(v, ev)).generalize(*vs(v))

    # Conversely, both projections of k + w compute as required.
    ker, fixed = eq(app(f, k), Z), eq(app(f, w), w)
    right = hyp(4, add).at(k, w).then(
        hyp(1, ker).under(lambda z: plus(z, app(f, w))),
        b["v_zero"].at(app(f, w)), hyp(0, fixed))
    left = right.under(lambda z: minus(plus(k, w), z)).then(b["add_sub"].at(k, w))
    recover = left.both(right).intro(ker, fixed).generalize(*vs(k, w))
    b.add("split", split.both(recover).intro(add, sub, idem_f).generalize((f, END)))


def book():
    b = Book(small()["axioms"])
    prove_split(b)
    return b.source()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("part", choices=["theory", "book"])
    print(json.dumps({"theory": small, "book": book}[p.parse_args().part]()))
