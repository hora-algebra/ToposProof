# General relativity on the sheaf of plots

[The equivalence](../GR/SheafCorrespondence.lean) · [The field equation](../GR/SheafEinstein.lean) · [Formal test site](sheaf.md) · [Single-chart construction](intrinsic.md)

## The result

Fix a smooth four-manifold without boundary, two smooth scalar couplings and a smooth covariant two-tensor as source. In the chosen site, write $X$ for the quotient of the chart presheaves, $M$ for its associated sheaf and $D$ for the sheaf of square-zero elements. A plot of $M$ may require several charts over one parameter domain.

The theorem `GR.Synthetic.Formal.correspondence` is an equivalence between the following types.

1. Smooth Lorentz metrics and timelike observer fields that solve the ordinary sourced Einstein equation, presented by a matching family in the preferred smooth atlas.
2. Perfect symmetric pairings on pairs of internal paths in $M$, together with sections of evaluation at zero, satisfying the signature, observer and intrinsic field laws below.

The inverse laws hold in both directions. [The oriented version](../GR/SheafCorrespondence.lean) takes the quotient by a common choice of future cone. Neither result asserts that a solution exists for arbitrary prescribed sources or initial conditions.

## From one chart to many

[LocalMap](../GR/LocalMap.lean) and [SheafExtension](../GR/SheafExtension.lean) use two conditions on a map. Every target section lifts on a cover, and two source sections with the same image agree on a cover. A map into any sheaf extends uniquely across such a map.

[Sheafification](../GR/Sheafification.lean) sends a section to the internal predicate of being locally equal to that section. Locally principal predicates form the associated sheaf. This works for an arbitrary presheaf. [SheafComparison](../GR/SheafComparison.lean) identifies the construction with sampling for objects already admitting ordinary gluing on formal domains.

[LocalTangent](../GR/LocalTangent.lean) proves that the associated sheaf of the original tangent object is the exponential $M^D$. The key is that an open cover of a dual test can be taken over an open cover of its base. The argument applies again to prove the corresponding statement for double paths. [SheafTuples](../GR/SheafTuples.lean) treats finite tuples of paths with a common starting point, including the pair object

$$M^D \\times_M M^D.$$

The finiteness condition lets all legs be lifted on the same cover. A second refinement ensures equality of their bases.

## Which fields are quantified over?

- [Scalar fields](../GR/SheafFunctions.lean) are arbitrary maps to the sheaf of smooth scalars. They are recovered at generic chart points.
- [Vector fields](../GR/SheafVectors.lean) are all sections of the zero evaluation $M^D \\to M$. [SheafChartLift](../GR/SheafChartLift.lean) and [SheafPathReading](../GR/SheafPathReading.lean) show that an internal path over a represented formal point lifts uniquely in that chart.
- [Covariant tensors](../GR/SheafTensorDescent.lean) are scalar maps on finite tuples of these paths. Multilinearity is tested on the formal probes by simultaneous finite linear combinations in the infinitesimal fans. [SheafComponents](../GR/SheafComponents.lean) reconstructs a tensor from generic coordinate paths and proves uniqueness.
- [Metrics](../GR/SheafMetric.lean) pair paths symmetrically and give unique duals to all linear covectors on the tested fibres. The formal probes include the generic point of each chart. Perfection there recovers a smooth inverse on the chart.
- [Signature](../GR/SheafSignature.lean) uses four paths and the Minkowski pairing after ordinary reduction. Strict negativity of an [observer pairing](../GR/SheafObserver.lean) is tested on every plot after all substitutions to formal opens and ordinary reductions. The time-orientation relation is equality of metrics and negativity of the mixed observer pairing.

## How the equation is determined

A [connector](../GR/SheafConnection.lean) is a sheaf morphism $(M^D)^D \\to M^D$ with readings at formal squares based at their centres. [Polarization](../GR/SheafLeviCivita.lean) uses the metric law on three squares and symmetry under exchange of the axes to prove uniqueness on every plot.

[Curvature](../GR/SheafCurvature.lean) is measured by the mixed coefficient of a pairing after horizontal transport in opposite orders on a square. Each transport uses the unique lift on which the connector vanishes. Both tests of trace quantify over every finite frame. [SheafEinstein](../GR/SheafEinstein.lean) constructs the auxiliary data for every metric in the theorem and proves uniqueness. This yields the equality

$$\\operatorname{Ric}(v,w)+\\left(\\Lambda-\\tfrac12\\operatorname{Scal}\\right)g(v,w)=\\kappa S(v,w).$$

[SheafBalance](../GR/SheafBalance.lean) imposes it on **all** pairs of internal paths sharing a base, including plots with no global representative in a single chart. Evaluation on generic chart paths recovers each component equation.

## Scope of the formalization

Lean uses an external description of the sheaf semantics. The space of plots, paths, pairings, connector and field balance are expressed by sheaves and morphisms. Linearity, perfection, transport and the two traces use explicit tests on the formal domains with representatives in $X$. The proofs show how these tests compare to the whole sheaf on smooth spacetimes. They do not assert that every object of an arbitrary smooth topos admits frames or a Levi-Civita connection. The site, diagram hypotheses and classical metatheory are described in [the foundation notes](sheaf.md).

## Naturality on plots

[SheafAtlasMap](../GR/SheafAtlasMap.lean) turns the locally represented changes of atlas of [the earlier comparison](rechart.md) into genuine isomorphisms of the sheaves of plots. In particular every smooth diffeomorphism between the small smooth manifolds of that comparison induces an isomorphism. On each matching pair of probes it has the prescribed action at **all** generalized points.

[SheafDifferential](../GR/SheafDifferential.lean) defines differentiation by postcomposition on internal paths. [SheafPullback](../GR/SheafPullback.lean) computes the pullback of the metric, source and scalar couplings on arbitrary plots, and checks the observer sections are related by this same differential. [SheafGeometricTransfer](../GR/SheafGeometricTransfer.lean) proves the connector identity

$$T f \\circ K_M = K_N \\circ T^2 f$$

for a pulled-back metric and checks both curvature traces. [SheafNaturality](../GR/SheafNaturality.lean) proves that the solution comparison commutes with change of presentation before and after taking the time-orientation quotient.
