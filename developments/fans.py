"""Coordinate presentations of the finite infinitesimal fans D(2) and D(3)."""
from prooflib import app, arr, atom, eq, exists, forall, imp
from .ring import I, O, R, add, mul, vars_r
from .sdg import D, i, sdg

ORIGIN = "o"
W = {2: atom("W2"), 3: atom("W3")}
# Output coordinate j is the indicated input coordinate, or the origin for 0.
FACES = {"flip": (2, 1), "front": (1, 2, 0), "back": (0, 1, 2),
         "repeatL": (1, 1, 2), "repeatR": (1, 2, 2)}


def proj(n, j, z):
    return app(f"p{n}{j}", z)


def axis(n, j, d):
    return app(f"ax{n}{j}", d)


def diag(n, d):
    return app(f"diag{n}", d)


def scale(a, d):
    return app("scale", a, d)


def impl(hs, result):
    for h in reversed(hs):
        result = imp(h, result)
    return result


def conjunction(ps):
    return ps[0] if len(ps) == 1 else ["conj", ps[0], conjunction(ps[1:])]


def fan_theory():
    spec = sdg()
    ops, ax = spec["operations"], spec["axioms"]
    a, b, d, z, t = "a", "b", "d", "z", "t"
    spec["sorts"].extend(["W2", "W3"])
    ops.update(o=D, scale=arr(R, D, D), both=arr(R, W[2], W[2]), lin=arr(R, R, W[2], D))
    ax["inc_origin"] = eq(i(ORIGIN), O)
    ax["inc_scale"] = forall([(a, R), (d, D)], eq(i(scale(a, d)), mul(a, i(d))))
    ax["inc_lin"] = forall([(a, R), (b, R), (z, W[2])], eq(
        i(app("lin", a, b, z)),
        add(mul(a, i(proj(2, 1, z))), mul(b, i(proj(2, 2, z))))))
    for n in W:
        js = range(1, n + 1)
        ops[f"diag{n}"] = arr(D, W[n])
        for j in js:
            ops[f"p{n}{j}"] = arr(W[n], D)
            ops[f"ax{n}{j}"] = arr(D, W[n])
            ax[f"diag{n}_{j}"] = forall([(d, D)], eq(proj(n, j, diag(n, d)), d))
            for k in js:
                ax[f"ax{n}{k}_{j}"] = forall([(d, D)], eq(
                    proj(n, j, axis(n, k, d)), d if j == k else ORIGIN))
        ax[f"ext{n}"] = forall([(z, W[n]), (t, W[n])], impl(
            [eq(proj(n, j, z), proj(n, j, t)) for j in js], eq(z, t)))
        xs = [f"d{j}" for j in js]

        def orthogonal(terms):
            return conjunction([eq(mul(i(x), i(y)), O)
                                for k, x in enumerate(terms) for y in terms[k+1:]])

        ax[f"orthogonal{n}"] = forall([(z, W[n])], orthogonal([proj(n, j, z) for j in js]))
        ax[f"covers{n}"] = forall([(x, D) for x in xs], imp(orthogonal(xs), exists(
            z, W[n], conjunction([eq(proj(n, j, z), xs[j-1]) for j in js]))))

    for name, coords in FACES.items():
        n = len(coords)
        ops[name] = arr(W[2], W[n])
        for j, k in enumerate(coords, 1):
            ax[f"{name}_{j}"] = forall([(z, W[2])], eq(
                proj(n, j, app(name, z)), proj(2, k, z) if k else ORIGIN))
    for j in (1, 2):
        ax[f"both_{j}"] = forall([(a, R), (z, W[2])], eq(
            proj(2, j, app("both", a, z)), scale(a, proj(2, j, z))))
    return spec


def prove_scale(b):
    a, c, d, o = "a", "c", "d", ORIGIN
    monic, inc, iz = b["monic"], b["inc_scale"], b["inc_origin"]

    def descend(name, relation, *vs):
        _, x, y = relation.goal
        return b.add(name, monic.at(x[2], y[2]).apply(relation).generalize(*vs))

    descend("scale_origin", inc.at(a, o).then(iz.under(lambda w: mul(a, w)),
            b["mul_zero"].at(a), iz.symm()), (a, R))
    descend("scale_zero", inc.at(O, d).then(b["zero_mul"].at(i(d)), iz.symm()), (d, D))
    descend("scale_one", inc.at(I, d).then(b["mul_one"].at(i(d))), (d, D))
    descend("scale_comp", inc.at(c, scale(a, d)).then(
        inc.at(a, d).under(lambda w: mul(c, w)),
        b["mul_assoc"].at(c, a, i(d)).symm(),
        b["mul_comm"].at(c, a).under(lambda w: mul(w, i(d))),
        inc.at(mul(a, c), d).symm()), *vars_r(a, c), (d, D))

    for k in (1, 2, 0):
        point = axis(2, k, d) if k else diag(2, d)
        rule = f"ax2{k}" if k else "diag2"
        l, r = [b[f"{rule}_{j}"].at(d).under(i) for j in (1, 2)]
        if k == 1:
            r = r.then(iz)
        if k == 2:
            l = l.then(iz)
        left = l.under(lambda w: add(mul(a, w), mul(c, i(proj(2, 2, point)))))
        right = r.under(lambda w: add(mul(a, l.goal[2]), mul(c, w)))
        partial = b["inc_lin"].at(a, c, point).then(left, right)
        if k == 1:
            partial = partial.then(b["mul_zero"].at(c).under(lambda w: add(mul(a, i(d)), w)),
                                   b["add_zero_right"].at(mul(a, i(d))))
        elif k == 2:
            partial = partial.then(b["mul_zero"].at(a).under(lambda w: add(w, mul(c, i(d)))),
                                   b["add_zero"].at(mul(c, i(d))))
        else:
            partial = partial.then(b["dist_right"].at(a, c, i(d)).symm())
        target = {1: a, 2: c, 0: add(a, c)}[k]
        descend(f"lin_{rule}", partial.then(inc.at(target, d).symm()), *vars_r(a, c), (d, D))


def prove_fans(b):
    """Derive the diagram identities from their coordinate equations."""
    a, d, o = "a", "d", ORIGIN
    for n in W:
        for k in range(1, n + 1):
            ps = [b[f"ax{n}{k}_{j}"].at(o).then(b[f"diag{n}_{j}"].at(o).symm())
                  for j in range(1, n + 1)]
            b.add(f"origin{n}{k}", b[f"ext{n}"].at(axis(n, k, o), diag(n, o)).apply(*ps))

    for k in (1, 2, 0):
        source = f"ax2{k}" if k else "diag2"
        p = app(source, d)
        qs = []
        for j in (1, 2):
            q = b[f"both_{j}"].at(a, p).then(
                b[f"{source}_{j}"].at(d).under(lambda w: scale(a, w)))
            if k and k != j:
                q = q.then(b["scale_origin"].at(a))
            qs.append(q.then(b[f"{source}_{j}"].at(scale(a, d)).symm()))
        both = b["ext2"].at(app("both", a, p), app(source, scale(a, d))).apply(*qs)
        b.add(f"both_{source}", both.generalize((a, R), (d, D)))

    for name, coords in FACES.items():
        n = len(coords)
        # Some composites land on a doubled face rather than an axis.
        targets = {"flip": ("ax22", "ax21", "diag2"),
                   "front": ("ax31", "ax32", ("repeatL", "ax21")),
                   "back": ("ax32", "ax33", ("repeatR", "ax22")),
                   "repeatL": (None, "ax33", "diag3"),
                   "repeatR": ("ax31", None, "diag3")}

        def coordinate(face, point, j):
            rule = b[f"{face}_{j}"].at(app(point, d))
            m = FACES[face][j-1]
            return rule.then(b[f"{point}_{m}"].at(d)) if m else rule

        for point, target in zip(("ax21", "ax22", "diag2"), targets[name]):
            if target is None:
                continue
            ps = []
            for j in range(1, n + 1):
                lhs = coordinate(name, point, j)
                rhs = (coordinate(*target, j) if type(target) is tuple
                       else b[f"{target}_{j}"].at(d))
                ps.append(lhs.then(rhs.symm()))
            dst = app(target[0], app(target[1], d)) if type(target) is tuple else app(target, d)
            fact = b[f"ext{n}"].at(app(name, app(point, d)), dst).apply(*ps)
            b.add(f"{name}_{point}", fact.generalize((d, D)))
