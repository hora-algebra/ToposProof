# ToposProof milestones

[Overview](README.md) · [Second programme](NEXT.md) · [Prior work](docs/related-work.md) · [Earlier GR rubric](ROADMAP.md)

**13 December 2026** — 12 of 12 initial milestones accepted. Core 50/50, gravitation 25/25, representation theory 25/25. **Initial programme 100/100.** See [continuing work](#beyond-the-first-release) for the open research questions.

An independent AI agent designed this rubric before scoring the new programme. The project adopted it with the acceptance tests below. The weights express priorities. They measure neither effort nor the completeness of either mathematical field. The [earlier Lean results](verification.txt) are reference results for comparison. No points carry over.

| Track | A · Axiomatic development | B · Concrete models | C · Classical comparison |
|---|---|---|---|
| GR in synthetic differential geometry | [G1](#g1) · 10 | [G2](#g2) · 7 | [G3](#g3) · 8 |
| Topos-theoretic representation theory | [R1](#r1) · 10 | [R2](#r2) · 7 | [R3](#r3) · 8 |

**Order of work.** Start with P1 → P2 → P3. G1 and R1 can then proceed without choosing a model. P4 establishes general soundness. As soon as P5 has one checked interface, G2 and R2 can interpret the relevant certificates. G3 and R3 compare those interpretations with ordinary mathematics. P6 tracks reproducibility throughout.

**Evidence.** Each numbered weight below is all-or-nothing for that test. For each pass, attach a pinned commit, inputs and expected conclusions, exact replay commands, host and object-language assumptions, and a reproducible result. Record failures too. No unchecked holes, disguised axioms for the target result or imported acceptance flags. A row closes when all its tests pass. A proof's dependencies give sufficient assumptions. Claims of necessity require a converse or a separating model. GitHub's issue counts do not compute this score.

## Platform

[P1 and P2 replay evidence](docs/p1-p2.md) · [Language reference](docs/core.md)

### P1

**Internal language · 6 points** — no prerequisites

- [x] **3** Specify contexts, typed terms, products, exponentials, truth values, comprehension, equality and intuitionistic higher-order deduction. Make the natural numbers object, excluded middle and choice explicit extensions.
- [x] **3** Verify capture-avoiding substitution, weakening and the substitution lemma. Include a nested-binder test where naïve substitution would capture a free variable.

### P2

**Standalone proof checker · 8 points** — P1

- [x] **4** Elaborate source, emit a versioned certificate and recheck it in a fresh process without Lean, Agda or Rocq installed.
- [x] **4** Reject altered conclusions, out-of-scope variables, forged hypotheses, malformed encodings and an attempted classical proof in the intuitionistic core.

### P3

**User-defined theories · 8 points** — P1–P2

[Interpretation and KL deletion evidence](docs/p3.md) · [Theory format](docs/theory.md) · [Linking proofs](docs/link.md)

- [x] **4** Support fresh sorts, operations, axioms and theory interpretations. Check that operations have the declared types and that an interpretation validates the source axioms.
- [x] **4** Report transitive dependencies. Remove Kock–Lawvere (KL) from a theory and reject its dependent certificate while accepting a ring identity independent of KL.

### P4

**Soundness for arbitrary models · 12 points** — P1–P3

[Semantic interpretation, rule proofs and counterexample](docs/semantics.md)

- [x] **4** In Lean, interpret each context, type, term and predicate in an arbitrary elementary topos with an interpretation of the signature. Verify substitution and reindexing.
- [x] **4** Prove the logical rules sound, including quantification, equality and local existence. Verify that an existential proof alone cannot supply a global section in general.
[From TPW/1 to a semantic theorem](docs/wire.md)

- [x] **4** Prove the general implication from acceptance of the formal certificate to semantic validity, assuming a model of the declared axioms. For a sequent in a fixed context, the conclusion is inclusion of the interpreted subobjects. Track extra structure such as an NNO only where used.

### P5

**Independent replay in three hosts · 12 points** — P2–P4

Test the path from the same serialized certificate to the interpreted theorem. Each host must validate decoding, the derivation and the link to its semantic conclusion. Include one extended theory, a bad encoding and an interpretation missing an axiom. A host may use its own verified semantics. P4 earns no points here by itself.

[Three-host replay and scope](docs/portable.md) · [Lean replay record](docs/wire.md#replay-record-for-p4-and-the-lean-part-of-p5)

- [x] **4** Lean replay and rejection tests.
- [x] **4** Agda replay and rejection tests.
- [x] **4** Rocq replay and rejection tests.

### P6

**Reproducible release · 4 points** — P2–P3

[0.1.0 replay, assumptions and compatibility](docs/release.md)

- [x] **2** Publish versioned specifications, compatibility rules, trust boundaries, a dependency and license register and distinct audits of host and object-language assumptions.
- [x] **2** Replay the published positive and negative examples from a clean environment, with pinned toolchains and a transcript.

## General relativity

### G1

**A · Axiomatic SDG and gravity · 10 points** — P3

[Derivations and replay for calculus and tangent fibres](docs/axiomatic-sdg.md) · [Connection, curvature and contractions](docs/geometry.md) · [Metric compatibility](docs/levi-civita.md) · [Bianchi and source balance](docs/bianchi.md)

- [x] **3** Derive KL cancellation and the product rule. Build tangent paths and fibre operations under explicit microlinearity hypotheses.
- [x] **4** Specify perfect metrics and Lorentz frames. Derive the Levi-Civita law under stated hypotheses, curvature on infinitesimal squares and both traces.
- [x] **3** Derive the Bianchi identities and contracted conservation law. State Einstein's equation as a field law and prove the resulting source balance under explicit conditions on the couplings.

### G2

**B · A smooth model · 7 points** — G1, P4 and one P5 host

[Smooth sheaf semantics, the mixed coefficient test and calculus replay](docs/smooth-model.md) · [Four-dimensional geometry, vacuum and source balance](docs/smooth-chart.md)

- [x] **3** Exhibit a nondegenerate smooth sheaf model, identify its line and square-zero subobject and verify the canonical KL map is invertible with arbitrary parameters.
- [x] **4** Verify the remaining G1 hypotheses for the chosen spaces and interpret the G1 certificates, including the mixed coefficient test below. [Earlier site](docs/sheaf.md).

### G3

**C · Classical spacetime comparison · 8 points** — G1–G2

- [x] **4** Compare the interpreted metric, connection, curvature, contractions and field law with smooth four-manifold data under explicit atlas and regularity assumptions.
- [x] **4** Prove both directions of the solution comparison and naturality under diffeomorphisms. State which parameters are fixed. Compare against the [existing Lean equivalence](GR/SheafCorrespondence.lean).

[Chart laws, solution equivalence, assumptions and replays](docs/classical-solutions.md)

## Representation theory

### R1

**A · Internal linear algebra · 10 points** — P3

[Internal splitting, complements and rank-one logic](docs/linear.md)

- [x] **4** Declare the field axioms precisely, build vector spaces, kernels and images, and prove the idempotent splitting below without choosing a basis.
- [x] **3** Prove the equivalence between a retraction of a subspace inclusion and a direct complement, internally and in context.
- [x] **3** Audit the principles used in a basis or complete reducibility argument with explicit finiteness hypotheses. Identify a step that fails under weaker assumptions and supply a formal countermodel or reverse implication.

### R2

**B · Models for representations · 7 points** — R1 core results, P4 and one P5 host

[Models, the one-arrow counterexample and the integer shear](docs/representations.md)

- [x] **3** Interpret the same constructive splitting certificate in sets, group actions and presheaves on a quiver's path category. Check the constant field, restrictions and naturality of maps.
- [x] **4** Verify the integer-action example below. Distinguish an internal existential assertion, a chosen underlying complement and a global equivariant splitting.

### R3

**C · Classical representation comparison · 8 points** — R1–R2

[Equivalences, classification and the nonsplit extension](docs/comparison-rep.md)

- [x] **4** Prove equivalences of categories with group representations and representations of the opposite quiver, including morphisms and inverse laws. Specify the left/right convention.
- [x] **4** Recover the one-arrow and parallel-arrow tests below over the complex numbers, and compare the integer action with its classical nonsplit extension.

## First experiments

1. **One proof in two models.** Given a linear endomorphism with $e^2=e$, use $v=(v-ev)+ev$ to prove $V\cong\ker e\oplus\operatorname{im}e$. Check one certificate in sets and in the one-arrow presheaf topos. The input already supplies an idempotent.
2. **A test that catches incorrect quantification.** From uniqueness of the KL slope prove $(\forall d\in D,\ db=0)\Rightarrow b=0$. At the single stage $A=\mathbb R[\varepsilon]/(\varepsilon^2)$, every square-zero element annihilates $b=\varepsilon$. Extending to $A[\eta]/(\eta^2)$ detects $\varepsilon\eta\ne0$. A checker that uses only the original stage gets the premise wrong.
3. **A local witness without an equivariant choice.** Let $n\in\mathbb Z$ act on $\mathbb C^2$ by $(x,y)\mapsto(x+ny,y)$. Complements to the first axis form a nonempty set with a translation action and no fixed point. In the action topos the object maps epimorphically to the terminal object, yet has no global section.
4. **The quiver test.** In vertexwise finite dimension, recover exactly three indecomposables for one arrow, represented by $k\to0$, $0\to k$ and $k\xrightarrow{1}k$. For two parallel arrows prove that $(1,\lambda)$ gives pairwise non-isomorphic indecomposables as $\lambda$ varies in $\mathbb C$.

## Beyond the first release

[The second programme](NEXT.md) gives the next ten milestones and their independent acceptance tests.

**GR.** Represent solution families in arbitrary contexts. Internalize variational calculus and matter, then pursue exact solutions, observables, weak fields, causal structure and the Einstein initial value problem. The [GR research map](ROADMAP.md) records the existing comparison results and outstanding physics.

**Representation theory.** Pursue [duaLab's Dynkin topos question](https://dualab.ryuyahora.jp/Dynkin+topos). Give an internal criterion for finite representation type and investigate whether it explains ADE. Check it against varying dimensions such as $k\to0$. Address size, internal versus external isomorphism, and the finiteness of the collection of classes. Recovering the known classification as an external comparison would leave the internal explanation open.
