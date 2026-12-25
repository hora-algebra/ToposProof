# ToposProof

**A Proof Assistant for the Internal Language of Toposes**

[Progress](#progress) · [Write a proof](docs/source.md) · [Current milestones](NEXT.md) · [Related work](docs/related-work.md) · [Verified Lean results](docs/gr-results.md) · [日本語](#日本語) · [Rights and provenance](RIGHTS.md)

ToposProof aims to let mathematicians write a proof in the internal language of a topos, state exactly which axioms it uses, and interpret it in any model satisfying those axioms. The first two applications are **general relativity in synthetic differential geometry** and **topos-theoretic representation theory**.

**Status · 25 December 2026.** [ToposProof/1](docs/core.md) checks intuitionistic higher-order proofs with Python 3.11+ and its standard library. [Typed substitution](metatheory/Substitution.lean) is proved separately in Lean. [User theories](docs/theory.md) support typed operations, named axioms and interpretations. [The Lean soundness theorem](docs/semantics.md) interprets typed derivations in any elementary topos. [TPW/2](docs/wide.md) checks a proof against a separately declared theory and theorem, with exact byte round trips proved in Lean. [TPW/1](docs/wire.md) remains supported. [Lean, Agda and Rocq](docs/common-semantics.md#three-host-replay) interpret all 23 rules in arbitrary elementary toposes. All three check the same proof of local existence. Lean also exhibits an example where the object has no global point.

## Progress

<!-- scores -->
| Programme | Milestones complete | Platform | General relativity | Representations | Accepted points |
| --- | ---: | ---: | ---: | ---: | ---: |
| [First](MILESTONES.md) | 12 / 12 | 50 / 50 | 25 / 25 | 25 / 25 | **100 / 100** |
| [Second](NEXT.md) | 9 / 10 | 32 / 34 | 33 / 33 | 33 / 33 | **98 / 100** |
<!-- /scores -->

The first programme tested the kernel, its interpretations and the first two applications. After all twelve milestones passed, the project proposed ten follow-up milestones in a second programme. Each programme has its own 100-point checklist. The points record passed checks. They give no percentage for the completion of GR, representation theory or the proof assistant.

[What the first programme established](#milestones) · [Tests still open](NEXT.md) · [Check the arithmetic](progress.py)

## Run a proof

[Disk.tp](examples/source/Disk.tp) derives cancellation from Kock–Lawvere. The last proof compares two slopes. If every infinitesimal annihilates a scalar, the scalar vanishes.

```text
theorem KL_cancel : ∀ u, (∀ d, mul(inc(d), u) = zero) ⇒ u = zero
by
  intro u annihilated
  apply separate[u, zero]
  intro d
  exact trans(annihilated[d], symm(Ring.mul_zero[inc(d)]))
end
```

With Python 3.11+ and its standard library, run

```sh
python3 -I -S tp.py check examples/source/Disk.tp --show
python3 -I -S tp.py build examples/source/Disk.tp > disk.core
python3 -I -S toposproof.py check disk.core
```

The first command reports the theorem and the five axioms actually used. The last command checks the closed certificate independently. [Write your own proof](docs/source.md), try [idempotent splitting](examples/source/Split.tp) or [uniqueness of measured curvature](examples/source/Curvature.tp), or inspect the [original kernel format](docs/core.md).

Two [worked examples](docs/p3.md) use the new theory layer. Translate the image proof along a retraction, or [derive Kock–Lawvere cancellation](developments/sdg.py) and check exactly what breaks when the axiom is removed.

[Synthetic calculus](docs/axiomatic-sdg.md) now includes the product rule and the module laws for tangent fibres, with explicit hypotheses on infinitesimal gluing.

To check the Lean backend, run `python3 -B metatheory/check.py` with Lean 4.37.0-rc1. It reconstructs derivations from octets and derives [two categorical theorems](metatheory/Readback.lean), including KL cancellation with arbitrary changes of stage.

In [a coordinate chart](docs/geometry.md), the internal proof recovers curvature from transport around an infinitesimal square. It [constructs the unique torsion-free connection preserving the metric](docs/levi-civita.md) and derives [the Bianchi identities and source balance](docs/bianchi.md). If the gravitational coupling varies, its derivative contributes to the balance.

## One proof in several models

Take a linear map $e:V\to V$ with $e^2=e$. Every vector has a canonical decomposition

$$
v=(v-ev)+ev,\qquad V\cong\ker e\oplus\operatorname{im}e.
$$

In [sets, group actions and quiver presheaves](docs/representations.md) this has concrete consequences. In sets it splits a vector space. In a topos of group actions, the same argument splits a representation when $e$ is equivariant. In a quiver, the splittings commute with every arrow because $e$ does. [The internal proof](docs/linear.md) never chooses a basis. All three hosts recheck its additive inverse laws. Lean also checks the full proof.

There is a sharp logical difference between splitting a given idempotent and finding projections onto arbitrary subspaces. Even on a discrete field viewed as a one-dimensional space over itself, the assertion that every internal subspace admits a linear retraction is [equivalent to internal excluded middle](docs/linear.md#a-sharp-test-in-rank-one). The [integer shear](docs/representations.md#a-projection-that-exists-internally) separates two other assertions. Internally, the first axis has a linear retraction. Every global candidate fails equivariance.

## How a proof should travel

1. **Declare a theory.** Introduce objects, operations and axioms in intuitionistic higher-order logic. Track extra principles such as choice and the Kock–Lawvere axiom explicitly.
2. **Check a derivation.** A standalone kernel should check a versioned proof certificate without Lean, Agda or Rocq installed.
3. **Interpret the certificate.** Supply an elementary topos, the interpretations of the symbols and proofs of the axioms. Each backend should independently validate the certificate and derive the interpreted theorem using a machine-checked soundness result.

A proof may use a new axiom without first building a model. Applying that proof in a particular topos requires evidence that the axiom holds there. Comparing the result with a classical theorem is a third mathematical task.

## Two applications, three questions

| Question | General relativity | Representation theory |
|---|---|---|
| **A · What follows from the axioms?** | Construct tangent paths, recover curvature from transport around an infinitesimal square, derive conservation from the field equation. | Prove decompositions in internal linear algebra and determine which logical principles they require. |
| **B · Where do the axioms hold?** | Verify the line, square-zero infinitesimals and microlinearity assumptions in a smooth sheaf model. | Interpret a constant field and its vector spaces in sets, group actions and quiver presheaves. |
| **C · What does the interpretation recover?** | Compare with smooth Lorentzian geometry and Einstein solutions under changes of coordinates. | Recover ordinary representations, their morphisms and concrete finite and infinite families of indecomposables. |

In the [smooth four-dimensional model](docs/smooth-chart.md), every perfect metric on the coordinate space determines the connection, curvature and traces. For fields satisfying Einstein's equation the proof gives the source balance, including the term for variable coupling. A separate construction supplies a flat Lorentzian vacuum solution.

[The smooth comparison](docs/classical-solutions.md) identifies the curvature read from the two orders of transport with the ordinary Riemann tensor. Chart solutions with a chosen observer correspond in both directions to smooth solutions, naturally under diffeomorphisms. Lean handles the comparison of atlases, gluing and global solution types. [The causal conditions](docs/causal-conditions.md) now use the internal frame and sign formulas, including in the comparison of time orientations. [G4–G6](NEXT.md#general-relativity) track the extension to families.

[Families on a fixed chart](docs/solution-families.md) are represented by an object over the prescribed data. In the smooth model, its points at any sheaf $X$ correspond to solutions on $X\times R^4$ with differentiation only in the spacetime directions. This correspondence commutes with changes of parameter and satisfies descent.

[Smooth families and first variations](docs/smooth-families.md) identify these points in ordinary terms. A single point gives an ordinary solution, and a solution on a four-manifold is a compatible family of points over its embedded copies of $\mathbb R^4$. An open set of parameters gives jointly smooth families of solutions. The infinitesimal parameter gives pairs of a solution and a first variation satisfying the explicit linearized equation. All prescribed fields may vary, and changes of coordinates act by the Lie derivative.

[The comparison theorem](docs/comparison-rep.md#three-classes-and-an-infinite-family) counts external isomorphism classes of vertexwise finite-dimensional indecomposable models over $\mathbb C$. There are exactly three for one arrow. With two parallel arrows there is an injection from $\mathbb C$.

The representation programme follows [duaLab](https://dualab.ryuyahora.jp/Topos-theoretic+representation+theories). With the presheaf convention, internal vector spaces in $\mathbf{PSh}(FQ)$ give representations of $Q^{\mathrm{op}}$. Why do the ADE diagrams govern finite representation type? [A condition on the topos](docs/finite-type.md#a-criterion-for-every-finite-quiver) selects them without naming them. For a finite quiver over any field, there are finitely many indecomposables exactly when every self-extension of an indecomposable space has a global section. [Gabriel's theorem](docs/finite-type.md#where-the-dynkin-diagrams-come-from) follows. The word global is essential. [No set of closed formulas in the internal language of the constant field](docs/finite-type.md#what-the-internal-language-cannot-see) characterizes finite type, since $A_3$ with both arrows into the middle and a pair of parallel arrows validate the same formulas.

## Milestones

**[Second programme](NEXT.md)** · [Open GitHub milestones](https://github.com/hora-algebra/ToposProof/milestones) · [Completed first programme](MILESTONES.md)

The second programme covers the [source language](docs/source.md) and cross-host verification (P7–P10), [families of spacetimes](NEXT.md#general-relativity) (G4–G6), and [finite representation type](NEXT.md#representation-theory) (R4–R6). The table below records the first programme.

| Track | Score | Check |
|---|---:|---|
| [P1–P6 · Language and verification](MILESTONES.md#platform) | 50 / 50 | Recheck a certificate independently and reject a tampered derivation. |
| [G1–G3 · General relativity](MILESTONES.md#general-relativity) | 25 / 25 | [Derive the source balance](docs/bianchi.md), [verify KL](docs/smooth-model.md), [interpret the geometry in smooth sheaves](docs/smooth-chart.md) and [compare smooth solutions](docs/classical-solutions.md). |
| [R1–R3 · Representation theory](MILESTONES.md#representation-theory) | 25 / 25 | [Compare internal vector spaces with group and quiver representations](docs/comparison-rep.md). |

**100/100 on the 12 initial milestones.** [Acceptance tests and dependencies](MILESTONES.md) · [GitHub milestones](https://github.com/hora-algebra/ToposProof/milestones?state=closed)

The earlier [GR rubric](ROADMAP.md) assessed the mathematical coverage of a Lean project. Its 64.4/100 remains a historical result. The first programme measures a standalone prover and its first two applications. The [research programme](MILESTONES.md#beyond-the-first-release) continues beyond these tests. [Replay 0.1.0](docs/release.md) from a clean source tree. See the [host comparison](docs/portable.md) for the scope of each backend.

## Where this work fits

[Shari](https://github.com/nyuichi/shari) provides an interactive internal language. [Protop in Lean](https://github.com/brunjlar/protop-lean) already interprets a pure syntax in elementary toposes with a natural numbers object. [Brasca and Clemente](https://doi.org/10.46298/afm.17855) formalize synthetic calculus under explicit hypotheses. [Grinkevich](https://arxiv.org/abs/gr-qc/9608013) and [Reyes](https://doi.org/10.1090/crmp/053/13) give early treatments of Einstein geometry in SDG.

Our design question is how a standalone language can carry user-defined theories and their proofs across several independently checked interpretations. The [related work notes](docs/related-work.md) explain the overlap, differences and sources for both applications.

## Existing Lean study

On a smooth four-manifold without boundary, the [solution correspondence](GR/SheafCorrespondence.lean) relates ordinary smooth solutions with fixed sources and couplings to solutions defined by transport on infinitesimal paths. It compares external solution types. The existence of an internal object representing arbitrary families of solutions remains open.

- [Sheaf model](docs/sheaf.md) · [Intrinsic equation](docs/intrinsic.md) · [Change of atlas](docs/rechart.md)
- [Motion](docs/motion.md) · [Forms and Stokes](docs/stokes.md) · [Einstein–Maxwell variation](docs/coupled.md)
- [Minkowski spacetime](docs/solutions.md) · [Wave invariants and Schmidt's boost argument](docs/gr-results.md#a-test-case-where-scalars-miss-geometry) · [Full proof guide](docs/gr-results.md)

## Reproduce the Lean check

Install Git, Python 3.10+ and elan. From the repository root, with network access for the dependencies, run

```sh
lean --version
lake exe cache get
python3 check.py --jobs 3
```

[check.py](check.py) checks pinned revisions, compiles the GR modules in an empty directory and runs [Audit.lean](Audit.lean). The [recorded check](verification.txt) used Lean 4.37.0-rc1 and covered 333 GR source files plus the umbrella module, with 5,815 declarations including 2,356 public theorem declarations. Counts include generated declarations. The audit permits `propext`, `Classical.choice` and `Quot.sound` in the host. It relies on Lean and compiled dependencies. ToposProof tracks [internal assumptions](release/object-audit.txt) separately.

## 日本語

[第1期](MILESTONES.md)では、独立した証明検査器とトポスでの解釈、一般相対論と表現論への応用の12項目を検証しました。**[第2期](NEXT.md)は、その後に設定した10項目の開発計画です。** 手で書いた証明をLean・Agda・Rocqで同じ意味に解釈すること、パラメータとともに変化するアインシュタイン方程式の解や線形化方程式を扱うこと、内部での有限性と通常の有限表現型の関係を調べることが目標です。[進捗表](#progress)では各期を独立に採点します。100点は、その計画の検証項目をすべて通過したことを示します。一般相対論全体の形式化率は測っていません。

[新しい入力言語](docs/source.md)では、変数や補題に名前をつけて証明を書けます。たとえば [Disk.tp](examples/source/Disk.tp) のKL消去則を試すには、上の [Run a proof](#run-a-proof) を実行してください。検査には Python 3.11 以上と標準ライブラリを使います。

ToposProof は、トポスの内部言語で証明を書き、必要な公理を満たすモデルごとに解釈できる独立した証明支援系を目指します。現在は Python 単体で直観主義高階論理の証明書を検査でき、型付きの代入則を Lean で証明しています。[利用者定義の理論とその解釈](docs/theory.md)を扱えるようになり、KL 公理を外したときにどの証明が通るかを[検査しました](docs/p3.md)。任意の初等トポスでの[型付き導出の健全性](docs/semantics.md)を Lean で証明し、[証明書の読込から圏論の定理まで](docs/wire.md)を検査できるようになりました。Lean・Agda・Rocq のすべてで、[全23規則の健全性と同一の証明書](docs/common-semantics.md#three-host-replay)を検査しました。表現論では[冪等写像の直和分解](docs/linear.md)を基底を選ばずに証明しました。さらに、離散体上の一次元空間で全ての内部部分空間への線形射影が存在することと、内部排中律が同値になることを証明しました。[整数作用の例](docs/representations.md#a-projection-that-exists-internally)では、部分空間への射影が内部で存在しても、大域的な同変射影が存在しないことを同じ式で確かめました。[0.1.0 の再現手順と検査記録](docs/release.md)を公開しました。

さらに、[古典的な表現論との比較](docs/comparison-rep.md)で、複素数上の各頂点有限次元の直既約モデルを外部の同型で分類しました。矢印が1本なら同型類はちょうど3個です。平行な矢印が2本の場合には、複素数で区別できる無限族を構成しました。

一般相対論の基礎として、[滑らかな層モデル](docs/smooth-model.md)でKL消去、微分係数の存在と一意性、積の微分則の4件の証明書を検査しました。無限小をもう一つ加えて初めて見える混合項を使い、一つの段階だけで全称量化を判定すると誤る例も証明しました。

[局所座標での幾何](docs/geometry.md)では、無限小の二通りの平行移動の差が一意な三重線形の曲率を定めることを内部言語で証明しました。計量の無限小変化からレヴィ・チヴィタ接続の係数を決定し、曲率からリッチ曲率とスカラー曲率を作る二段階の縮約も検証しました。[計量を保つ接続の一意性](docs/levi-civita.md)と[ビアンキ恒等式から場の方程式の収支式を導く証明](docs/bianchi.md)も検査しました。結合が変化すると、その微分に比例する項が残ります。

[滑らかな層モデルでの解釈](docs/smooth-chart.md)では、4次元の座標空間上で、逆行列をもつ対称な計量から接続・曲率・縮約を順に構成しました。平坦なローレンツ計量については、物質源と宇宙項をゼロにした真空解も検証しました。

[滑らかな多様体との比較](docs/classical-solutions.md)では、微小な正方形の二通りの平行移動から読み出した曲率が通常のリーマン曲率と一致することを証明しました。宇宙項・結合係数・物質源を固定すると、観測者を選んだ解が双方向に対応します。微分同相で三つの場も一緒に引き戻すと、この対応が保たれます。[計量の符号数と観測者の時間的条件](docs/causal-conditions.md)も内部言語で表し、時間の向きだけを残したときの対応まで検証しました。

アトラスの比較、貼り合わせ、大域的な解の対応は Lean で証明しています。[双対数上の真空解](docs/dual-vacuum.md)では、普通の点で一致する二つの計量が一次係数で区別でき、しかも等長になることを確認しました。変分法や物質の理論の内部化などは[長期の課題](MILESTONES.md#beyond-the-first-release)です。

[解の族](docs/solution-families.md)については、固定した4次元の座標空間で、解対象のパラメータ付きの点が、時空方向だけに微分する場の方程式の解に対応することを証明しました。パラメータを任意の層に取ることができ、パラメータの引き戻しと被覆上での貼り合わせにも対応します。

[滑らかな族と一次変分](docs/smooth-families.md)では、パラメータを普通の開集合に取ると滑らかな解の族に、2乗が0になる無限小に取ると背景の解と線形化方程式の解の組に、双方向に対応することを証明しました。座標変換による一次変分はリー微分で表され、ゲージによる商は取っていません。

二つの応用はいずれも、**公理からの理論展開・具体的モデルの構成・古典理論との比較**に分けて進めます。一般相対論では無限小の平行移動から場の方程式を組み立てます。表現論では同じ線形代数がトポスによってどう変わるかを調べ、Gabriel の定理に現れる ADE 型を内部から説明する条件を探ります。

[有限表現型の判定条件](docs/finite-type.md)では、直既約なベクトル空間の自己拡大がすべて大域的に分裂することと、有限表現型であることが、任意の体と有限箙について同値であると証明しました。ADE 型の一覧はこの条件に現れず、そこから組合せ論によって導かれます。内部で存在する切断だけでは足りないことも、4本の辺をもつ星型の箙で確かめました。さらに、定数体の内部言語の閉論理式をどれだけ集めても、有限表現型は特徴づけられません。中央へ2本の矢印が入る $A_3$ と平行な2本の矢印は、同じ論理式を満たすからです。

[第1期の達成基準](MILESTONES.md) · [先行研究との関係](docs/related-work.md) · [従来のGR研究報告（PDF）](docs/research-ja.pdf) · [組版用ソース](docs/research-ja.tex)
