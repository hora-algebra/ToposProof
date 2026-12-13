# From the Bianchi identities to source balance

[G1](../MILESTONES.md#g1) · [Transport, contractions and the first identity](geometry.md) · [Smooth semantics](smooth-model.md)

The [field theorem](../developments/equation.py) recovers the source balance even when the two couplings vary. It uses the measured curvature of a connection on a coordinate object. The proof first determines the change of the Ricci and scalar traces under infinitesimal transport. It then differentiates the field equation and compares coefficients.

Write $V=R^J$, let $D$ be the square-zero infinitesimals and suppress their inclusion into $R$. A chart here is the full object $V$. Write $x$ for a point, $k$ for a direction, $d$ for an element of $D$ and $y=x+dk$. All variables are internal. The statements include changes of stage under the [smooth interpretation](smooth-model.md).

## Differentiating the transport observation

Let $\Gamma_x(a,r)$ be bilinear and torsion-free throughout the chart. Write $C_x(a,b,r)$ for the difference coefficient of [the two paths](geometry.md). In the convention of the [first Bianchi identity](geometry.md#connection-field-and-first-bianchi-identity), $C_x(a,b,r)$ represents $R(a,b)r$. Use $L=\Gamma_x(k,-)$ and $P=1-dL$. Let $T$ denote the covariant derivative of $C$.

$$
\begin{aligned}
T_x(k,a,b,r)={}&\partial_k C_x(a,b,r)+L(C_x(a,b,r))\\
&-C_x(La,b,r)-C_x(a,Lb,r)-C_x(a,b,Lr).
\end{aligned}
$$

[Variation](../developments/variation.py) constructs the successive coefficients by KL and proves that the two differentiations of $\Gamma$ in constant directions commute. [Identities](../developments/identities.py) proves existence and uniqueness of the curvature and then of its covariant derivative. The [second identity](../developments/second.py) is

$$
T_x(k,a,b,r)+T_x(a,b,k,r)+T_x(b,k,a,r)=0.
$$

It follows from the cyclic cancellations in the formula for the variation of curvature. The proof uses torsion-freeness at the neighbouring points as well as at $x$.

[Parallel](../developments/parallel.py) checks both inverse laws for $P$ and $1+dL$. [Carried](../developments/carried.py) gives the interpretation of the four correction terms,

$$
C_y(Pa,Pb,Pr)=P(C_x(a,b,r))+d\,T_x(k,a,b,r).
$$

Suppose a bilinear pairing $B$ satisfies $B_y(Pv,Pw)=B_x(v,w)$. [Holonomy](../developments/holonomy.py) compares the isometries along the two paths and uses uniqueness of the mixed coefficient to prove that $C_x(a,b,-)$ is skew-adjoint. [Adjoint](../developments/adjoint.py) carries this equality along an edge to obtain skew-adjointness of $T_x(k,a,b,-)$.

## Contracting in a moving frame

The theorem uses a linear summation operation with interchange of double sums, a resolution $(e_i,q_i)$ by linear forms, and vectors $f_i$ such that $B_x(f_i,v)=q_i(v)=B_x(v,f_i)$. Resolution means $t(v)=\sum_i q_i(v)t(e_i)$ for every linear form $t$. These conditions allow $f_i$ to differ from $e_i$.

Let $A_x(v,w)$ be the trace of $a\mapsto C_x(a,w,v)$, and let $z_x$ be the trace of an endomorphism $H$ satisfying $B_x(v,Hw)=A_x(v,w)$. The [trace law](../developments/trace.py) tests every frame. [Moving](../developments/moving.py) carries the frame to $(Pe_i,q_i\circ P^{-1})$ and the duals to $Pf_i$. This accounts for the variation of the inverse metric in the second trace.

[TraceField](../developments/trace_field.py) computes the coefficient $Q$ in $A_y(Pv,Pw)=A_x(v,w)+dQ(k,v,w)$ and the coefficient in the scalar trace,

$$
Q(k,v,w)=\sum_a q_a(T_x(k,e_a,w,v)),\qquad
z_y=z_x+d\sum_i Q(k,f_i,e_i).
$$

[Contracted](../developments/contracted.py) uses cyclicity, skew in the two curvature directions and skew-adjointness in the last slot. After interchanging the two sums the two contributions are equal. [Balance](../developments/balance.py) combines these results to give

$$
z_y=z_x+d\,\bigl(\operatorname{div} A(k)+\operatorname{div} A(k)\bigr),\qquad
\operatorname{div} A(k)=\sum_i Q(e_i,f_i,k).
$$

The derivation needs no division by two. The inputs to `contracted_field` are [the chart and trace laws](../developments/balance.py) and the defining edge equation for $Q$. The separate theorem `unique_covariant_ricci` supplies this $Q$. Neither Bianchi identity, nor trilinearity of $C$, nor a formula for $T$ is a premise of the combined result.

## The field law and its consequences

Let $h$ satisfy $h+h=1$. Take scalar fields $\Lambda,\kappa$ and a two-slot field $S$. The [field law](../developments/conservation.py) is the following equality for every $x,v,w$,

$$
A_x(v,w)+(\Lambda_x-hz_x)B_x(v,w)=\kappa_x S_x(v,w).
$$

Write $W(k,v,w)$ for the unique coefficient of $d$ in $S_y(Pv,Pw)$, and $u(k)$ for that in $\kappa_y$. The [product calculation](../developments/stress.py) and [Einstein contraction](../developments/einstein.py) give the exact conclusion of `variable_source`,

$$
\Lambda_y=\Lambda_x+d\left(\sum_i u(e_i)S_x(f_i,k)+
   \kappa_x\sum_i W(e_i,f_i,k)\right).
$$

Under stationarity of $\kappa$ at $x$, meaning $\kappa_{x+dk}=\kappa_x$ for all $k,d$, the first term drops out. If $\Lambda$ is stationary too, KL gives $\kappa_x\operatorname{div}S=0$. The theorem `conserved_source` assumes a unit $\kappa_x$ and concludes existence and uniqueness of the source coefficient and its vanishing divergence. [The cancellation step](../developments/conservation.py) needs only $\kappa_x r=0\Rightarrow r=0$. A square-zero coupling with that property forces $1=0$. No use is made of a field axiom on the smooth line.

This result concerns local differential conservation for a source satisfying the stated equation. It does not specify dynamics of matter, solve the equations for an arbitrary source, construct a global spacetime or imply existence of a conserved global energy.

## Reproduction

Use Lean 4.37.0-rc1, the Lake manifest at each revision and CPython 3.13.5. In a fresh source archive of the revision in each row, run `lake exe cache get`, then `python3 -I -S -B gravity/geometry.py` followed by the indicated arguments.

| Source | Arguments | Lean targets |
|---|---|---:|
| [8f09307](https://github.com/hora-algebra/ToposProof/tree/8f09307c809387790a6b4468086a21da1c48e16d) | `Second Variation Identities --packed --jobs 1` | 12 |
| [653eea2](https://github.com/hora-algebra/ToposProof/tree/653eea29be3b59c49bdf7f5cea80b60428a9b636) | `Parallel Carried Holonomy --packed --jobs 2` | 9 |
| [0a973b9](https://github.com/hora-algebra/ToposProof/tree/0a973b990a005cfbdcd8207c06434fd0ec9d7726) | `Adjoint Contracted Moving Rates TraceField --packed --jobs 1` | 19 |
| [6760707](https://github.com/hora-algebra/ToposProof/tree/676070756a3d35f9072d2af2ff43fd7cbe9e375f) | `Balance --packed --jobs 1` | 3 |
| [d54d8f0](https://github.com/hora-algebra/ToposProof/tree/d54d8f03500b4408100ad5c8b6979814ca1bc7bd) | `Stress Einstein Conservation --packed --jobs 1` | 12 |
| [ed6d7af](https://github.com/hora-algebra/ToposProof/tree/ed6d7af95ad3ae5c9f135fa32bc0631a396c78ff) | `Equation --packed --jobs 1` | 3 |

For an independent object-language check at `ed6d7af`, run

```sh
python3 -B -m unittest -q
out=$(mktemp -d)
python3 -B -m developments.equation theory > "$out/theory.json"
python3 -B -m developments.equation book > "$out/book.json"
python3 -I -S -B link.py "$out/theory.json" "$out/book.json" variable_source constant_source conserved_source
```

The 253 TPW/1 packets occupy 1,659,161 bytes with plan digest `d89e494cacece00d96da79b1a15a83822e0fa9f4a518f490a49ad7427ee926fb`. They include much of the 218-packet `Balance` plan. The [driver](../gravity/geometry.py) pins each plan separately. `Equation` uses the eight ring laws, square-zero, coverage, KL, unique description for the slope map, and `two_halves`. `Balance` omits `two_halves`. See [description and signature details](geometry.md#local-data).

The 102 Python tests passed. They include [failures of cyclicity](../test_bianchi.py), [a torsion-free nonmetric example](../test_parallel.py), [a nonorthogonal basis](../test_conservation.py), [a square-zero cancellation check and a comparison of the full indexed field formulas](../test_einstein.py).

All **58 exported targets** in the six runs passed, each with the generic interpretation and the smooth interpretation. [Selected output](bianchi-replay.txt) gives the checked plans and target names. Each run rebuilt 181 modules and audited 5,344 declarations including 1,761 public theorems and nine compiler tag readers. The additional unused axiom and unsafe declaration were both rejected. Host reports for the generic and specialized results contained only `propext`, `Classical.choice` and `Quot.sound`. The [trust boundary](link.md) includes Lean and compiled dependencies. Matching each formula to the intended mathematical statement still requires review.

The specialized results at these pins validate the signature for every sheaf interpreting $J$. The hypotheses inside the geometric implications are still present. [The metric comparison](levi-civita.md) explains how the coordinate construction supplies the edge-isometry condition. The [smooth model tests](smooth-model.md) separately address the interpretation of infinitesimals and the gluing of tangent paths.
