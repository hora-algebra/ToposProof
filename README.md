# GR in SDG

A Lean 4 project working toward a formulation of general relativity in synthetic differential geometry. The model uses smooth test algebras, natural maps and infinitesimal paths. The project proves a natural bijection between smooth Einstein solutions and solutions defined by infinitesimal parallel transport.

## Einstein solutions

**[Einstein solutions on the sheaf of plots](docs/plots.md)** · [Lean equivalence](GR/SheafCorrespondence.lean) · [Sheaf field equation](GR/SheafEinstein.lean)

**[The coordinate-free Einstein equation](docs/intrinsic.md)** · [Lean statement and equivalence](GR/IntrinsicEinstein.lean) · [Smooth comparison](docs/correspondence.md)

Transport two vectors across an arbitrary infinitesimal square in opposite orders. The mixed coefficient of their pairing determines the curvature. Two frame-independent traces then give the sourced Einstein equation. On a smooth four-manifold, its solutions with Lorentz signature and an observer correspond in both directions to ordinary smooth solutions. [Time orientation and locality](docs/locality.md) removes the choice of a particular timelike observer and treats open restrictions. [Change of atlas](docs/rechart.md) and [naturality on plots](docs/plots.md#naturality-on-plots) prove the correspondence respects smooth diffeomorphisms. The sheaf version allows parameter domains that require several charts. The comparison leaves their existence for prescribed initial data open.

[The intrinsic Levi-Civita theorem](docs/connection.md) characterizes the unique connection by a metric law on double paths and symmetry under the canonical flip. [Infinitesimal transport and the field equation](docs/transport.md) proves the rectangle comparison and descent on overlaps. [Smooth stages and solution spaces](docs/smooth.md) explains the hypotheses and the scope of the comparison. [Fields on the glued spacetime](docs/fields.md) describes the comparison with sections of the tangent projection and the restriction to time-oriented Lorentz metrics.

## The action principle

[Integrated first variation](docs/action.md) · [Boundary formula](GR/HilbertAction.lean) · [Equivalence on spacetime plots](GR/SpacetimeAction.lean)

On every closed coordinate box, vary the inverse metric over the dual numbers. The boundary term is the integral of an explicit flux form. Fixing the first jet of the variation on the faces removes this term. In vacuum, stationarity on all such boxes is equivalent to the Einstein equation with cosmological term. For a symmetric source the corresponding test uses prescribed virtual work.

[Conservation from parallel transport](docs/divergence.md) · [Balance law](GR/IntrinsicBalance.lean)

Parallel transport of both arguments of a stress tensor measures its covariant derivative. A trace independent of the frame gives the divergence. The intrinsic field equation implies stress conservation for constant cosmological term and constant invertible coupling.

[Perfect fluid equations](docs/fluid.md) · [Energy balance, Euler and dust free fall](GR/PerfectFluid.lean)

For a unit velocity field, energy balance and the relativistic Euler equation together are equivalent to conservation of perfect fluid stress. Pressureless dust with invertible energy density has zero acceleration.

[Maxwell fields](docs/maxwell.md) · [Stress from path measurements](GR/ElectromagneticStress.lean) · [Force law](GR/MaxwellForce.lean)

The electromagnetic field is a two-form. Its stress is the unique pairing given by the metric trace adjustment of the quadratic field tensor. Source-free fields have conserved stress. With current, the divergence is the Lorentz force term in the stated convention.

[Coupled Einstein–Maxwell action](docs/coupled.md) · [Joint variational theorem](GR/JointAction.lean)

For a closed electromagnetic field and constant invertible coupling, stationarity of a single action under simultaneous metric and exact field variations is equivalent to the coupled equations. Here the electromagnetic stress follows by varying the action itself.

## Exact spacetimes and observations

[From metric coefficients to intrinsic solutions](docs/solutions.md) · [Minkowski spacetime](GR/Minkowski.lean) · [Complete inertial motion](GR/InertialPaths.lean)

On a smooth open domain the Einstein equation defined by transport is equivalent to the coefficient equations. The proof includes both traces and the test at the generic point. In Minkowski spacetime a single infinitesimal path determines a straight line defined for all real time.

## Free fall and parallel transport

[Geodesics and transport over real time](docs/motion.md) · [Maximal geodesic theorem](GR/MaximalPlot.lean) · [Global parallel transport theorem](GR/PlotTransport.lean)

A single infinitesimal path specifies both the initial position and the velocity. On a Hausdorff smooth spacetime it determines a unique geodesic on its maximal open interval. Along a prescribed smooth curve, parallel transport exists throughout the given connected open interval, preserves the metric and is linear. Both constructions allow curves passing through several charts.

## Exterior calculus

[Forms on spacetime plots](docs/forms.md) · [Derivative and naturality](GR/SheafExterior.lean)

An alternating function of infinitesimal paths defines a differential form. Alternating the infinitesimal slopes of its components gives the exterior derivative. It squares to zero and commutes with pullback by arbitrary morphisms of the spacetime sheaves.

[Stokes on oriented cubical chains](docs/stokes.md) · [Integration theorem](GR/CubicalStokes.lean) · [Boundary squared](GR/BoundarySquared.lean)

For finite integer combinations of parametrized boxes, the integral of the exterior derivative equals the integral over the signed faces. The geometric boundary squares to zero. [Closed forms integrate equally over homologous chains](GR/ChainPairing.lean). The sign of a change of parameters is governed by its Jacobian determinant.

## Milestones · マイルストーン

**6 of 10 milestones complete · 64.4 / 100 weighted coverage** · 12 December 2026

[GitHub milestones](https://github.com/hora-algebra/gr-in-sdg/milestones) · [Scoring and proof links](ROADMAP.md) · [Verification record](verification.txt) · [Rights and provenance](RIGHTS.md)

| Milestone | Coverage | Points | Next proof or construction |
|---|---:|---:|---|
| [M1 · SDG foundations / 基礎](ROADMAP.md#m1) | 100% | 12.0 / 12 | ✓ [Local smooth line and descent over open covers](docs/sheaf.md) |
| [M2 · Calculus / 微分積分](ROADMAP.md#m2) | 100% | 10.0 / 10 | ✓ [Exterior calculus and Stokes on cubical chains](docs/stokes.md) |
| [M3 · Lorentz geometry / 時空幾何](ROADMAP.md#m3) | 100% | 12.0 / 12 | ✓ [Maximal geodesics and parallel transport](docs/motion.md) |
| [M4 · Curvature / 曲率](ROADMAP.md#m4) | 100% | 10.0 / 10 | ✓ [Infinitesimal holonomy and the Bianchi identities](docs/transport.md) |
| [M5 · Einstein equations / 場の方程式](ROADMAP.md#m5) | 100% | 12.0 / 12 | ✓ [Action, fluids and Maxwell conservation](docs/maxwell.md) |
| [M6 · Solutions / 厳密解と観測](ROADMAP.md#m6) | 17% | 2.0 / 12 | Schwarzschild exterior and redshift |
| [M7 · Weak fields / 弱重力](ROADMAP.md#m7) | 0% | 0 / 8 | Linearized equations and gauge transformations |
| [M8 · Causality / 因果構造](ROADMAP.md#m8) | 4% | 0.4 / 10 | Extend pointwise cones to causal curves |
| [M9 · Initial data / 初期値問題](ROADMAP.md#m9) | 0% | 0 / 8 | Derive the constraint equations |
| [M10 · Comparison / 古典理論との対応](ROADMAP.md#m10) | 100% | 6.0 / 6 | ✓ [Change of atlas and solution correspondence](docs/rechart.md) |

The [initial release](https://github.com/hora-algebra/gr-in-sdg/blob/6b5df6bdc38b01198282454466ba86e48b62c6ba/ROADMAP.md) was 27.6 points. The score is an assessment of a fixed list of mathematical criteria. The Lean audit verifies the proofs. It does not determine the scores.

[日本語の研究報告（作用・物質場・ミンコフスキー時空を含むPDF）](docs/research-ja.pdf) · [組版用ソース](docs/research-ja.tex)

無限小の正方形の二辺をどちらの順序でたどるかで，平行移動に差が生じる．この差から曲率を復元し，合成微分幾何で定めた場の方程式と通常の場の方程式の解の間に自然な全単射を構成した．与えた時空上の測地線の初期値問題も扱った．時空そのものを初期データから構成する Einstein 方程式の初期値問題は未解決である．その後，層上の微分形式について外積・外微分が引き戻しと可換であることと $d^2=0$ を証明した．向きを付けた直方体の鎖について Stokes の定理と $\partial^2=0$ も得た．さらに，各座標近傍で作用を積分し，境界で逆計量の変分とその一次微分を固定すると，停留条件が層上の Einstein 方程式と同値になることを証明した．対称な源がある場合は，その仮想仕事を指定する．完全流体の応力保存とエネルギー・Euler 方程式の同値性，および Maxwell 場の応力の保存と電流がある場合の力の項も証明した．閉じた電磁場と逆計量を同時に変分し，一つの作用から結合方程式を得た．ミンコフスキー時空では自由落下が全実時間で直線になる．最新の評価は上表に示す．数値は各基準に照らした自己評価である．

## A test case where scalars miss geometry

Consider the metric $2du\\,dv+dx^2+dy^2+P(u,x,y)du^2$ with $P_{xx}+P_{yy}=0$. Assume that 2 is invertible for the vacuum interpretation. Over varying commutative $R$-algebras, [VacuumScalar.unique_base](GR/VacuumScalar.lean#L98) proves that a scalar natural under all base changes and invariant under pointed polynomial isometries comes from a unique element of $R$.

The pointed boost replaces the profile by $t^2 P(p_u+t(u-p_u),x,y)$. Invert the polynomial parameter to obtain an isometry, descend the scalar equality by injectivity, then specialize at zero. The boost argument follows [H.-J. Schmidt, pp. 3–5](https://arxiv.org/pdf/gr-qc/9404037#page=3). No priority claim is made.

For $P=s(x^2-y^2)$ a curvature component is $-s$. When 2 is invertible, isometries [preserve the principal ideal generated by the amplitude](GR/Moduli.lean#L34). Over local rings or domains under the same hypothesis, [the orbit criterion](GR/LocalOrbit.lean#L81) is multiplication by a signed square of a unit. [DualOrbit](GR/DualOrbit.lean) treats pure infinitesimal amplitudes over those bases. Fixing the reduced Jacobian at one point forces equality of the coefficients by [dual_at_point](GR/Point.lean).

**Example.** Over the dual numbers of the field with five elements, $ε$ and $2ε$ generate the same ideal. All the scalars above agree, yet the two waves are inequivalent. See [five_nonseparation](GR/Separation.lean).

## Reproduce the Lean check

The default branch `main` tracks audited checkpoints. Changes on [`codex/intrinsic-gr`](https://github.com/hora-algebra/gr-in-sdg/tree/codex/intrinsic-gr) advance to `main` after a clean Lean build and axiom audit.

Install Git, Python 3.10+ and elan. Run from the repository root with network access for dependency setup.

```sh
lean --version
lake exe cache get
python3 check.py --jobs 3
```

[check.py](check.py) checks dependency revisions, compiles the 333 GR files and umbrella in a fresh directory, runs [Audit.lean](Audit.lean) and rewrites verification.txt with hashes. The recorded run used Lean 4.37.0-rc1 and counted 5,815 declarations including 2,356 public theorem declarations. Counts include generated declarations. The allowed axioms are propext, Classical.choice and Quot.sound. This check relies on Lean and compiled dependencies. It cannot certify that a definition captures its intended physics or validate the progress estimates.
