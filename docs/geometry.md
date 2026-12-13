# From infinitesimal transport to two traces

[G1, second test](../MILESTONES.md#g1) · [Metric compatibility](levi-civita.md) · [Source balance](bianchi.md) · [Tangent fibres](axiomatic-sdg.md) · [Smooth model](smooth-model.md) · [Earlier coordinate conventions](../GR/Basic.lean)

The central result here is `chart_curvature`. Let $V=R^J$ be a coordinate space and let $\Gamma$ assign a bilinear map $V\times V\to V$ to each point. Two orders of infinitesimal parallel transport determine a **unique trilinear tensor** at every point. The definition quantifies over squares with an arbitrary mixed velocity. The proof computes the answer, eliminates the mixed velocity, and proves linearity of the answer. No curvature operation, derivative operator or curvature tensor axiom occurs in the signature.

These are local theorems in the intuitionistic [ToposProof language](core.md). The proof generators write ordinary terms and inference trees. The proofs can be checked without choosing a model. Instantiating them in [smooth sheaves](smooth-model.md) and comparing them to the older Lean development are separate tests.

## Local data

Use a commutative ring object $R$ with unit, its square-zero subobject $i:D\to R$, and the Kock–Lawvere isomorphism $R\times R\to R^D$. We suppress $i$ in arithmetic. An origin $o$ with $i(o)=0$ follows from square-zero coverage. The [signature](../developments/jets.py) also has an index object $J$ and a scalar $h_2$ with $h_2+h_2=1$. The proofs only retain operations' required laws. In particular the factor $h_2$ enters the Levi-Civita argument and plays no role in the transport sign.

Constructing a slope function uses the **unique description** instance for a total functional relation from $R^D$ to $R$. The input `describe` remains visible in the linked premise list. [Description.lean](../metatheory/Description.lean) proves its validity in every elementary topos. This step never selects an element of an arbitrary inhabited subobject. The internal arguments use no excluded middle, general choice or natural numbers object. Existence of a frame or inverse is internal and can be local.

### Differentiation in coordinates

For $f:V\to R$ and $x:V$, [`unique_differential`](../developments/differential.py) derives

$$
\exists!\,L:V\to R,\quad \forall v:V,\ d:D,\quad f(x+dv)=f(x)+dL(v).
$$

It also proves $L(v+rw)=L(v)+rL(w)$. The uniqueness clause compares **all** maps satisfying the expansion. The proof uses the two-variable germ $F(d,e)=f(x+dv+e(rw))$. On the diagonal, the $de$ term disappears. More precisely, for any $B:D\to R$ KL gives $dB(d)=dB(o)$. Apply this to the slope of $e\mapsto F(d,e)$ and recover the sum of the two axial slopes. The rescaled point $dr$ belongs to $D$ by coverage. For a family of individual rays one must supply joint extensions with the specified axes and diagonal. A function on the chart supplies them by the displayed construction.

[`coordinate_operator`](../developments/partial.py) packages the directional derivatives into a unique arrow $L:V\to R^V\to R^V$. Its expansion implies additivity and Leibniz. The points $x+du+ev$ and $x+ev+du$ coincide. Expanding $f$ in both orders and cancelling the coefficients of the two independent infinitesimals proves $L_u L_v f=L_v L_u f$ for constant directions. No commutation law is an input. These results are for the full coordinate object. The ray version exposes the local extension condition separately.

## Perfect metrics and Lorentz frames

Fix a summation map $s:R^J\to R$. In four coordinates its specification is $s(v)=(v_0+v_1)+(v_2+v_3)$ at four given labels. Write $g^\flat(v)_i=\sum_jg_{ij}v_j$. The [metric predicates](../developments/metric.py) specify a symmetric $g$ with a symmetric $h$ whose matrix operation is a two-sided inverse of $g^\flat$. Write $B(v,w)=\sum_i v_i g^\flat(w)_i$. The Lorentz condition asks for four vectors with Gram matrix $\operatorname{diag}(-1,1,1,1)$ and explicitly requires

$$
v=-B(e_0,v)e_0+B(e_1,v)e_1+B(e_2,v)e_2+B(e_3,v)e_3.
$$

This avoids inferring spanning from a determinant in an unspecified ring. `spacetime_separates` proves that equality of all pairings implies equality of vectors. It uses only the frame part of the hypotheses. The calculation of the connection also applies to signatures other than Lorentzian.

Take a family $g_{i,d,j,k}$ symmetric in $j,k$ with $g_{i,o,j,k}=g_{jk}$. [`levi_civita_from_paths`](../developments/jets.py) produces the unique jet $g_{i,d,j,k}=g_{jk}+d\,A_{ijk}$ together with a unique array of connection vectors $\Gamma_{ij}$ such that

$$
\Gamma_{ij}=\Gamma_{ji},\qquad
A_{ijk}=(g^\flat\Gamma_{ij})_k+(g^\flat\Gamma_{ik})_j.
$$

KL injectivity gives $A_{ijk}=A_{ikj}$. In this commuting frame, [`koszul_forced`](../developments/koszul.py) recovers $(g^\flat\Gamma_{ij})_k=h_2(A_{ijk}+A_{jik}-A_{kij})$ from the two displayed conditions. Raising the last slot constructs the candidate. `christoffel_law` proves both conditions, and injectivity of lowering finishes uniqueness. The calculation assumes perfectness at the centre. The path family need only agree there and be symmetric along the rays.

### From coefficients to a connection field

The local construction extends to a bilinear map on $V$. Take a linear summation functional $s$ and a standard dual frame $(e_i,p_i)$ with $p_i(v)=v_i$ and $\sum_j(e_i)_jv_j=v_i$. For any array of vectors $A_{ij}$, [`unique_extension`](../developments/extension.py) proves that there is a unique bilinear $G$ with $G(e_i,e_j)=A_{ij}$. Its value at $u,v$ is $\sum_i u_i\sum_jv_j A_{ij}$, with sums taken in each component. To prove uniqueness, compare the component forms of two candidates on each frame vector and apply the reconstruction law twice.

[`lc_from_paths`](../developments/levi.py) applies this extension to the Christoffel array. The swapped bilinear map agrees on the frame and hence everywhere. Thus $G(u,v)=G(v,u)$ for **all** vectors. Now let $g:V\to R^{J\times J}$ be a pointwise perfect field. At $x$ use the metric data $g(x+d e_i)_{jk}$. The preceding construction gives a unique $G$ at every $x$. [`levi_civita_field`](../developments/chart.py) applies functional description to this graph and obtains a unique arrow $F:V\to(V\to V\to V)$ satisfying the local law throughout the chart. The second description instance `describe_connection`, like `describe`, is validated by [unique description in every elementary topos](../metatheory/Description.lean).


## Curvature from the two orders of transport

At the base point write $G=\Gamma_x$ and $K(a,d)=\Gamma_{x+da}$. The [connection jet](../developments/directions.py) satisfies

$$
K(a,d)(b,r)=G(b,r)+dP(a,b,r).
$$

It is built from KL slopes. Bilinearity gives linearity of $P$ in the last two slots. [Joint germs](../developments/connection.py) give linearity in $a$ by the diagonal argument. For a field of bilinear maps on the coordinate space the construction verifies all these inputs. Symmetry of the two slots of the connection propagates to the corresponding two slots of $P$.

Consider $x+da+eb+de\,c$. The order $d$ then $e$ gives the [route](../developments/transport.py)

$$
U=r-dG(a,r)-eK(a,d)\bigl(b+dc,\ r-dG(a,r)\bigr).
$$

Let $W$ be the route with $(a,d)$ and $(b,e)$ interchanged, keeping $c$ fixed. The sign convention is **second route minus first route**. The proof gives

$$
\begin{aligned}
W-U &= de\, C(a,b,r),\\
C(a,b,r) &=P(a,b,r)-P(b,a,r)\\
&\quad + G(a,G(b,r))-G(b,G(a,r)).
\end{aligned}
$$

The corner terms $G(c,r)$ agree and cancel. Applying KL uniqueness twice shows that all observations determine the coefficient uniquely. There is no division by $d$, $e$ or $de$. [`curvature_trilinear`](../developments/tensorial.py) derives trilinearity from the formula. [`transport_tensor` and `chart_curvature`](../developments/observed.py) assemble a single $C$ working simultaneously for every $a,b,c,r,d,e$. Uniqueness compares any other operation satisfying those observations, including one whose linearity has not been established.

## The contractions

A [finite dual frame](../developments/trace.py) consists of vectors $e_i$ and linear forms $p_i$ with $t(v)=\sum_i p_i(v)t(e_i)$ for every linear form $t$. The trace of a linear $L$ is $\sum_i p_i(L e_i)$. Expanding $p_i\circ L$ in a second frame, exchanging sums and reconstructing the other trace proves independence of the frame. [`four_fubini`](../developments/summation.py) derives the exchange law from the four-term specification and the associative and commutative laws of addition. It does not require a decidable equality operation on $J$.

The [internal definitions](../developments/contraction.py) use the value in every dual frame. First take the trace of $a\mapsto C(a,w,v)$ to define $\operatorname{Ric}(v,w)$. Then take the trace of the endomorphism $L$ determined by $g^\flat(Lw)_i=\operatorname{Ric}(e_i,w)$. With the coordinate projections $p_i(v)=v_i$ the formulas are

$$
\operatorname{Ric}(v,w)=\sum_a C(e_a,w,v)_a,\qquad
\operatorname{Scal}=\sum_i\sum_j h_{ij}\operatorname{Ric}(e_i,e_j).
$$

The last reordering uses symmetry of $h$. It does not assume symmetry of Ricci. [`both_contractions`](../developments/ricci.py) derives existence and uniqueness from the four-term sum, the dual frame condition with coordinate projections, trilinearity of $C$ and perfectness of $g$. It first proves that the Ricci operator is linear, that its trace is bilinear in $v,w$, and that raising an index gives a linear map.

## Scope

The metric construction gives a bilinear connection field in a commuting coordinate frame. The transport proof also works for independently supplied bilinear connection fields. The trace theorem takes a tensor together with the coordinate data above. Frame independence of a trace does not by itself prove descent of the connection under arbitrary coordinate changes. The G2 and G3 tests require additional proofs in a concrete model and comparison with smooth geometry. The earlier [Lean study](gr-results.md) fixes useful conventions. Its results earn no credit for these object-language derivations.

## Reproduction

Use CPython 3.13.5 and the pinned Lean 4.37.0-rc1 and mathlib setup in the [smooth model record](smooth-model.md#reproduction). From the root of [dd33626](https://github.com/hora-algebra/ToposProof/tree/dd33626c40fe80649e12585c3719cb0d96fe7a82) run

```sh
python3 -B -m unittest -q
python3 -I -S -B gravity/geometry.py Metric Transport Trace Contraction --packed --jobs 2
python3 -I -S -B gravity/geometry.py Directions Differential Partial --packed --jobs 2
python3 -I -S -B gravity/geometry.py Ricci Connection Tensor Observed --packed --jobs 1
```

[geometry.py](../gravity/geometry.py) fixes each target list and the SHA-256 digest of its [link report](link.md). It rechecks every source theorem, selects the dependency closure of the targets, emits TPW/1 packets, emits corresponding Lean derivations and verifies each interpretation. `--packed` is optional. Check the byte counts **within each book**. The books share results and their counts overlap.

| Book | Packets | Bytes | Selected checks |
|---|---:|---:|---|
| Metric | 32 | 68,368 | `levi_civita_from_paths`, `spacetime_separates`, `christoffel_law`, `koszul_forced` |
| Transport | 41 | 90,032 | `square_transport`, `unique_curvature`, `freeze_square` |
| Trace | 15 | 45,278 | `trace_in_four`, `traced`, `trace_in_frame`, `sum_scale` |
| Contraction | 16 | 72,890 | `unique_ricci`, `unique_scalar`, `ricci_components`, `scalar_components` |
| Directions | 50 | 113,716 | `connection_jet`, `rate_torsion_free`, `curvature_from_paths` |
| Differential | 26 | 47,773 | `linear_differential`, `diagonal_sum`, `unique_differential` |
| Partial | 46 | 80,649 | `coordinate_operator`, `partial_linear`, `partial_sum`, `partial_product`, `partial_commutes` |
| Ricci | 34 | 187,949 | `ricci_bilinear`, `both_contractions` |
| Connection | 32 | 68,919 | `field_based`, `field_bilinear`, `field_joint`, `base_bilinear`, `rate_trilinear` |
| Tensor | 20 | 72,393 | `computed_tensor` |
| Observed | 83 | 288,035 | `transport_tensor`, `chart_curvature` |

To reproduce only the axiomatic calculation, use Python alone. For example

```sh
work=$(mktemp -d)
python3 -B -m developments.observed theory > "$work/input.json"
python3 -B -m developments.observed book > "$work/proof.json"
python3 -I -S -B link.py "$work/input.json" "$work/proof.json" transport_tensor chart_curvature
```

This gives digest `639cd9f2426e74cfb51c4cc905d896965e1e9b8e534a5a79850480036ad46d7a`. For the assumptions of one theorem request only that target. In the transport book `square_transport` uses square-zero and ring identities with the displayed jet and shift hypotheses. Uniqueness additionally uses KL. For the metric book, the jet construction uses KL and unique description. Constructing the connection from a given symmetric jet uses ring laws and `two_halves`. In `both_contractions` the only signature axioms used are associativity and commutativity of both operations and distributivity. All frame, perfectness, linearity, germ and regularity conditions remain visible inside formulas.

[Tests](../test_geometry.py) change the order of the two paths, transpose the inputs of the Ricci operation, remove linearity, omit the two-parameter extension condition, replace a mixed derivative by a repeated derivative and delete required axioms. Each attempted reuse of the proof fails. Early versions of two source constructors shadowed free parameters of the supplied terms. The checker rejected those uses. The corrected constructors preserve the old indexed statements and packet hashes.

### Recorded results

The Python suite at `dd33626` passed 76 tests. All **36 targets** in the table passed both the arbitrary-model check and the smooth-sheaf specialization. The three commands used separate fresh source archives. The middle geometry run (`Directions Differential Partial`) used [a1f9832](https://github.com/hora-algebra/ToposProof/tree/a1f983292e4806013e94bf030ac810b8bb7b2668) with the same three plan digests. The first and last geometry runs used `dd33626`. Each rebuilt 181 Lean modules, auditing 5,344 declarations including 1,761 public theorems and nine compiler runtime tags. The two additional fixtures with an unexpected axiom and an unsafe declaration both failed as expected. The generic and smooth theorem reports used only `propext`, `Classical.choice` and `Quot.sound` in the Lean host. The [replay boundary](link.md) includes the Lean kernel, compiled dependencies and the reviewed correspondence of source names with formulas. The Python front end is not a verified program.

One earlier test harness returned a nonzero shell status even on a trivial command after logging success. The recorded geometry runs explicitly captured the interpreter's exit status. Each returned zero.

The specialization quantifies over an arbitrary sheaf interpreting the index object. It validates the signature axioms. In particular, conditional results about four coordinates remain conditional on the summation and frame hypotheses. Instantiating the four labels and verifying these hypotheses is part of G2.

### Connection field and first Bianchi identity

The orientation of the two paths also fixes the order of the curvature arguments. Write $S(a,b,r)=P(a,b,r)+G(a,G(b,r))$. Then $C(a,b,r)=S(a,b,r)-S(b,a,r)$. This proves skew in the first two arguments. If the connection is torsion-free throughout the chart, comparison of the last two arguments of its expansions gives $P(a,b,r)=P(a,r,b)$. Now $S(a,b,r)=S(a,r,b)$, and the three differences telescope to

$$
C(a,b,r)+C(b,r,a)+C(r,a,b)=0.
$$

[`chart_first_bianchi`](../developments/bianchi.py) assumes bilinearity, torsion-freeness and the transport observation. It derives the formula used above from observation uniqueness. The algebraic step uses only the associative, commutative, zero and inverse laws of addition. [The test](../test_bianchi.py) also exhibits a constant connection with torsion for which the cyclic sum on the three standard basis vectors is the first basis vector.

From [1d7adf2](https://github.com/hora-algebra/ToposProof/tree/1d7adf259adb080c32178928c0a6f2aa35776b72), use the same pinned environment and run

```sh
python3 -B -m unittest -q
python3 -I -S -B gravity/geometry.py Extension Levi Chart Bianchi --packed --jobs 2
```

| Book | Packets | Bytes | Targets |
|---|---:|---:|---|
| Extension | 16 | 76,391 | `unique_extension`, `bilinear_determined` |
| Levi | 53 | 218,206 | `lc_from_paths`, `lc_torsion_free` |
| Chart | 65 | 362,067 | `levi_civita_field`, `field_linearity`, `field_torsion` |
| Bianchi | 62 | 156,983 | `curvature_skew`, `first_bianchi`, `chart_first_bianchi` |

The 81 Python tests and all ten Lean replay targets passed. The fresh archive gave the same 181-module audit counts, two fixture rejections and host axiom bounds as above. The concrete interpretation of the signature leaves the hypotheses about the coordinate frame and metric in the theorem.
