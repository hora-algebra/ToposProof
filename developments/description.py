"""A separately tracked axiom schema justified in all elementary toposes."""
from prooflib import app, arr, eq, exists, forall, fresh, imp


def functional(a, b, r):
    x = fresh(r)
    y = fresh(r, x)
    z = fresh(r, x, y)
    total = forall([(x, a)], exists(y, b, app(r, x, y)))
    unique = forall([(x, a), (y, b), (z, b)],
                    imp(app(r, x, y), imp(app(r, x, z), eq(y, z))))
    return ["conj", total, unique]


def realizes(a, r, f):
    x = fresh(r, f)
    return forall([(x, a)], app(r, x, app(f, x)))


def description(a, b):
    return forall([("rel", arr(a, b, "Prop"))],
                  imp(functional(a, b, "rel"),
                      exists("fn", arr(a, b), realizes(a, "rel", "fn"))))
