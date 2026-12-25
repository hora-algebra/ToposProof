# Related work and design choices

[ToposProof](../README.md) · [Milestones](../MILESTONES.md) · [Rights and provenance](../RIGHTS.md)

These references identify mathematical precedents, overlapping software and examples for comparison. We read selected sources. The [local audit](../verification.txt) covers this repository's Lean development only. We make no priority claim.

## Internal language and implementation

[Lambek and Scott, *Intuitionist type theory and the free topos*](https://doi.org/10.1016/0022-4049%2880%2990102-4) gives the categorical background. The practical question for ToposProof is how to check a derivation with a user-supplied signature and instantiate it in multiple models. Soundness suffices for the first implementation. A universal property for a syntactic category with generators and relations would be a stronger result.

| Precedent | What it provides | Question for ToposProof |
|---|---|---|
| Yuichi Nishiwaki's [Shari](https://github.com/nyuichi/shari) | An interactive prover for the internal language of a topos with a natural numbers object (NNO) | Can a standalone checker export a derivation whose interpretation can be checked independently? |
| Lars Brünjes's [Protop in Lean 4](https://github.com/brunjlar/protop-lean/tree/8d872e8e2944fafef12e035032f70c5b867df7a1) | A Mitchell–Bénabou language, [sound interpretation of the pure fragment](https://github.com/brunjlar/protop-lean/blob/8d872e8e2944fafef12e035032f70c5b867df7a1/Protop/FreeTopos/Interpretation.lean#L954) and [bi-initiality](https://github.com/brunjlar/protop-lean/blob/8d872e8e2944fafef12e035032f70c5b867df7a1/Protop/FreeTopos/Freeness.lean#L2333) for elementary toposes with NNO | How can users declare new sorts, operations and axioms, then supply their interpretations to Lean, Agda and Rocq? |
| [Niels van der Weide, *The internal languages of univalent categories*](https://arxiv.org/abs/2411.06636) | Biequivalences involving categorical models of type theory formalized in Rocq with UniMath | How should a concrete proof syntax expose substitution and its interpretation? |
| [Mehta's Lean 3 library](https://github.com/b-mehta/topos), [Foltt's work on internal language](https://github.com/johannesfoltt/topos) and [elementary toposes in Lean 4](https://github.com/zwanzigerc/elementary-toposes) | Categorical constructions including classifiers, power objects and slices | Which interface should connect the Lean interpretation to existing category libraries? |

The comparison with Protop is specific to the cited snapshot. Its [raw object grammar](https://github.com/brunjlar/protop-lean/blob/8d872e8e2944fafef12e035032f70c5b867df7a1/Protop/Raw.lean#L6) has constructors for the terminal object, pullbacks, exponentials, natural numbers and the classifier. We did not identify a generic declaration mechanism there for an arbitrary ring object with its own axioms. Its executable realizer compiler serves a different purpose from interpretation in an arbitrary target topos.

ToposProof is planned as an independent implementation. The [Protop license](https://github.com/brunjlar/protop-lean/blob/8d872e8e2944fafef12e035032f70c5b867df7a1/LICENSE) is MIT. This documentation update imports no third-party code. Record the source, revision, applicable terms and required notices for any future reuse.

## Synthetic differential geometry and gravitation

| Question | Prior work | Present scope |
|---|---|---|
| What follows from axioms? | [Kock, *Synthetic Differential Geometry*](https://users-math.au.dk/kock/sdg99.pdf), first-edition preface p. x and Parts I–III, separates synthetic theory, categorical logic and models. [Brasca and Clemente](https://doi.org/10.46298/afm.17855) formalize synthetic Taylor theorems under explicit hypotheses in [Lean](https://github.com/riccardobrasca/SDG). [GuitarYuu/SDG](https://github.com/GuitarYuu/SDG) includes tangent fibres and Lie brackets. | Record the object-language assumptions of each derivation separately from the host prover's axioms. |
| Where do the axioms hold? | [Moerdijk and Reyes, *Models for Smooth Infinitesimal Analysis*](https://doi.org/10.1007/978-1-4757-4143-8) | The [existing site](sheaf.md) uses iterated square-zero blocks. Equivalence to a named smooth topos is unproved here. |
| How does Einstein geometry arise? | [Grinkevich, §4](https://arxiv.org/abs/gr-qc/9608013) writes Einstein's equation in SDG. [Reyes, §4](https://doi.org/10.1090/crmp/053/13) relates geodesic deviation to a trace condition in vacuum. | Our [Lean comparison](plots.md) uses the mixed coefficient of a pairing after transport along two routes, then takes two traces. |
| How are families of fields treated? | [Khavkine and Schreiber](https://arxiv.org/abs/1701.06238) on jets and PDEs, [Giotopoulos and Sati](https://arxiv.org/abs/2512.22816) on variational field theory in the Cahiers topos, including Lorentzian metric fields in Example 3.39 of v2 | The current comparison is an equivalence of external solution types for fixed input data. Representability of arbitrary parameter families is a separate target. |
| Which comparisons are useful? | [Classical pseudo-Riemannian Lean development](https://github.com/drdedge/pseudo-riemannian-lean), including ADM and Penrose results | Each comparison needs explicit hypotheses, conventions and a checked map between definitions. |

For the polynomial wave example, the boost argument follows [H.-J. Schmidt, pp. 3–5](https://arxiv.org/pdf/gr-qc/9404037#page=3). See [the proof record](../ROADMAP.md#m6) and [additional references](../RIGHTS.md).

## Topos-theoretic representation theory

[Lawvere's linearization of graphic toposes](https://doi.org/10.1016/S0022-4049%2801%2900107-4) and [Hora's account of Gabriel's theorem, §3.2](https://ryuyahora.jp/assets/pdf/topos-theoretic-view-on-gabriels-theorem.pdf) motivate the second application. The questions come from duaLab's [representation theories](https://dualab.ryuyahora.jp/Topos-theoretic+representation+theories), [quiver representations](https://dualab.ryuyahora.jp/Quiver+representations) and [Dynkin topos](https://dualab.ryuyahora.jp/Dynkin+topos) pages.

For a constant field in a presheaf topos, the functorial description of vector spaces is known. [Gabriel's theorem](https://doi.org/10.1007/BF01298413) classifies finite representation type for finite connected quivers over an algebraically closed field. The Tits form and Euler form used in [our comparison](finite-type.md) are standard tools, treated for example in [Crawley-Boevey's lectures](https://www.math.uni-bielefeld.de/~wcrawley/quivlecs.pdf) over an algebraically closed field. The comparison recovers the classification from the splitting of self-extensions, a condition with external quantifiers. Closed formulas over the constant field [cannot characterize finite type](finite-type.md#what-the-internal-language-cannot-see), so some external or global ingredient is needed. A candidate must say what finite dimension, indecomposability and finiteness of isomorphism classes mean. Quantification over all objects of the ambient category requires a separate size or coding argument.

The classifying topos for vector spaces concerns geometric logic. For full higher-order logic we interpret each proof in a specified model. An arbitrary geometric inverse image need not preserve exponentials or universal quantification.
