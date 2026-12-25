# ToposProof · Second programme

[First programme](MILESTONES.md) · [GitHub milestones](https://github.com/hora-algebra/ToposProof/milestones) · [GR research map](ROADMAP.md) · [Related work](docs/related-work.md)

**Starting point** · [eeea08f](https://github.com/hora-algebra/ToposProof/commit/eeea08f903d78509628fad7b7117a05b76b903f8) · 13 December 2026

The first programme passed 12 milestones. An independent AI agent reviewed the implementation and proposed the next tests. The project split them into the weighted checks below. We keep the earlier score and start a separate tally. Each check receives its full weight only with a pinned reproducible result, explicit hypotheses, negative tests where applicable and a statement of the limits. A complete row closes its GitHub milestone. The weights indicate priorities. They give no estimate of time or of the fraction of mathematics formalized.

| Track | Milestones | Accepted |
|---|---|---:|
| Platform | [P7](#p7) · [P8](#p8) · [P9](#p9) · [P10](#p10) | 32 / 34 |
| General relativity | [G4](#g4) · [G5](#g5) · [G6](#g6) | 33 / 33 |
| Representations | [R4](#r4) · [R5](#r5) · [R6](#r6) | 33 / 33 |
| Total | 9 of 10 milestones | 98 / 100 |

## Platform

### P7

**Source language · 8 points**

[Language guide](docs/source.md) · [Evidence](docs/source.md#reproduction)

- [x] **3** Parse named binders and modules, infer omitted types where determined and elaborate lemma applications to the standalone kernel. Report source locations for errors.
- [x] **3** Give editable source examples of KL cancellation, idempotent splitting and a curvature lemma. The user can write and check the proofs without writing Python or JSON.
- [x] **2** Reject capture, confusion of same-named declarations from different theories and undeclared classical assumptions. Test changes in proof and goal independently.

### P8

**Certificate interchange · 8 points**

[Format and proofs](docs/wide.md) · [Reproduction](docs/wide.md#reproduction)

- [x] **4** Prove a round trip for typed derivations and the extended byte format in a proof assistant. Include well-scoped indices on both sides of 255, with explicit bounds for every size restriction.
- [x] **2** Connect acceptance to the semantic theorem. Reject malformed encodings, truncated streams and extra bytes after a certificate.
- [x] **2** Pin theory, axiom list and expected goal in an independently supplied statement. Detect simultaneous replacement of the proof and its conclusion.

### P9

**Common semantics · 14 points**

[Semantics](docs/common-semantics.md) · [Reproduction in Lean, Agda and Rocq](docs/common-semantics.md#three-host-replay)

- [x] **6** Interpret all core rules in arbitrary elementary toposes in Agda, including the classifier, abstraction, extensionality, equality elimination and local existence.
- [x] **6** Interpret the same rules in arbitrary elementary toposes in Rocq with the same checks.
- [x] **2** Replay the same certificate to the same sequent in Lean, Agda and Rocq. Include existential elimination valid in a model where no global choice of witness exists.

### P10

**Integrated replay · 4 points**

[Statement and axiom checks for compiled Lean declarations](docs/declaration-checks.md) · [Integrated replay, complete except for Rocq](docs/integrated-replay.md)

- [ ] **2** Give a single clean-source replay of the first programme at one commit, covering all hosts, the smooth comparison and the representation bridge. Record inputs and results by declaration.
- [x] **2** Check expected theorem statements and allowed axioms independently of success messages and declaration counts. Detect deletion, replacement by an easier theorem and the addition of an unproved premise.

## General relativity

The smooth solution comparison in [G3](docs/classical-solutions.md) concerns global solutions with a chosen observer. The next question is what a map from a variable context into the space of solutions means. Work in a fixed spacetime, keeping spacetime and parameter directions distinct.

### G4

**A · Internal solution object · 11 points**

[Solution object and compatible overlaps](docs/solution-families.md#a--the-solution-object) · [Causal conditions](docs/causal-conditions.md#a--the-internal-argument)

- [x] **3** Express signature by local frames and timelikeness by a ring formula in the internal language. Derive the frame or normalization consequences used by the solution predicate, recording any extra axioms.
- [x] **4** Construct the object of solutions over the object of prescribed fields. Allow the metric, observer, source, cosmological term and coupling to vary. Prove its universal property and stability under substitution in an arbitrary model of the stated assumptions.
- [x] **4** Prove that auxiliary fields are determined and that the residual used in this construction is independent of coordinates. Specify which local data and compatibility laws are assumed.

### G5

**B · Smooth families · 11 points**

[Causal conditions](docs/causal-conditions.md#b--the-smooth-model) · [Dual-number vacua](docs/dual-vacuum.md) · [Relative fields and replay](docs/solution-families.md#b--relative-fields-in-smooth-sheaves)

- [x] **3** Interpret the two causal predicates in smooth sheaves. Identify the signature with ordinary smooth Lorentz signature and the observer test with strict negativity. Check their place in the global solution correspondence.
- [x] **5** For every sheaf $U$ and $d:U\to\mathrm{Data}$ identify arrows over $d$ into the solution object with relative solutions on $U\times M\to U$. Prove naturality in $U$ and gluing over covers. Differentiate only along spacetime.
- [x] **3** Verify a nonconstant family over the dual numbers. Detect two metrics agreeing on all ordinary points but separated by their first coefficients. Check the field equation and observer.

### G6

**C · Smooth families and first variations · 11 points**

[Single solutions, smooth families and the linearized equation](docs/smooth-families.md)

- [x] **3** At the terminal parameter recover both directions of G3, including naturality under spacetime diffeomorphisms and the comparison with the previous solution map.
- [x] **4** At ordinary smooth parameters compare the relative solutions in both directions with smooth families. Prove compatibility with changes of parameter and spacetime coordinates.
- [x] **4** At the infinitesimal parameter identify the resulting first variations with the linearized equation in both directions. State which prescribed fields vary and how gauge transformations are treated.

A useful test is $g_\varepsilon=(1+\varepsilon)\eta$ with $\varepsilon^2=0$ and flat $\eta$. The factor is constant in spacetime. For a unit observer use $(1-\varepsilon/2)\partial_0$. A test using only ordinary points forgets the perturbation. Distinguish equality of metrics from isometry.

## Representation theory

[The first comparison](docs/comparison-rep.md) classifies external isomorphism classes. We now test when internal notions can recover that information. Use a declared universe or a small family of codes. State the base field and the variance of each diagram.

### R4

**A · Finite type in the internal language · 11 points**

[Formulas and candidate](docs/finite-type.md#a--the-formulas) · [Principles used by the object proofs](docs/finite-dimension.md) · [Reproduction](docs/finite-type.md#reproduction)

- [x] **4** Specify finite dimension and indecomposability over a constant field in the internal language, with explicit size bounds or a schema. Track the principles used to obtain splittings.
- [x] **4** Define internal isomorphism and finiteness of the collection of classes. Construct the comparison map from global isomorphisms to internal existence and identify its meaning under restriction.
- [x] **3** State a precise candidate for an internal finite-type criterion. Explain how its quantifiers treat varying ranks and the difference between local and global equivalence.

### R5

**B · Separating examples · 11 points**

[The three examples](docs/finite-type.md#b--three-separating-examples)

- [x] **4** For one arrow, show why the vertexwise finite-dimensional representation $k\to0$ escapes the candidate of local finite freeness. Pin down the direction of restriction and the covering notion.
- [x] **4** For the complex trivial and sign representations of $C_2$, prove internal existence of an isomorphism and failure of global equivariant isomorphism. Interpret the same isomorphism formula in both tests.
- [x] **3** For two parallel arrows compute local and global isomorphism for the family $(1,\lambda)$. Include parameter pairs that force any difference in the two tests to be visible, or prove coincidence for this family.

### R6

**C · Comparison with finite representation type · 11 points**

[Tests of the candidate](docs/finite-type.md#the-candidate-against-external-finite-type) · [Criterion and Gabriel's theorem](docs/finite-type.md#a-criterion-for-every-finite-quiver)

- [x] **5** Test the candidate on a single arrow, two parallel arrows, a loop and different orientations of $A_3$. For each give a verified agreement or a counterexample.
- [x] **6** Prove both directions between a topos criterion and finite representation type for an explicit general family of finite connected quivers. The criterion must avoid encoding the external classification or the ADE list.

## Longer term

The [GR research map](ROADMAP.md) also covers variational principles, matter, exact solutions, weak fields, causality and the initial value problem. For the [Dynkin topos question](https://dualab.ryuyahora.jp/Dynkin+topos) the criterion in [R6](#r6) recovers the ADE list and the bijection with positive roots from the splitting of self-extensions. It quantifies over indecomposable spaces from outside and asks for global sections. [This cannot be avoided by closed formulas over the constant field.](docs/finite-type.md#what-the-internal-language-cannot-see) Both programmes extend beyond these checks.
