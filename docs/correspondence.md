# An Einstein spacetime described through infinitesimal paths

**Comparison theorem.** Let $M$ be a smooth four-manifold without boundary with its preferred smooth charts. Fix a matching source tensor $S$ and scalar fields $\Lambda,\kappa$. Then [Spacetime.correspondence](../GR/SpacetimeCorrespondence.lean) identifies two sets of solutions, with inverse maps and both round trips proved in Lean.

* On the ordinary side one gives smooth component functions on the charts, obeying the tensor laws on their full pairwise overlaps. The metric has signature $(-,+,+,+)$ and a global timelike observer. The components satisfy the sourced Einstein equations.
* On the path side one gives a natural scalar on pairs of infinitesimal paths with a common starting point in the [glued space](fields.md). It is bilinear, symmetric and perfect. A four-path test specifies its Lorentz signature. A section of the path projection specifies an observer. The field equation holds on every pair of paths, in every test context.

The source and couplings correspond by the same scalar and tensor maps. Couplings may vary in the equation comparison. A conservation conclusion must account for their derivatives. The observer is retained as data. No identification of metrics up to diffeomorphism, existence theorem, energy condition, or uniqueness for a Cauchy problem is assumed in this comparison.

## The construction in six steps

1. **Tangent tuples.** [PathTensor](../GR/PathTensor.lean) treats a tuple of infinitesimal paths with common base. A covariant tensor is a natural scalar on such tuples which respects simultaneous finite linear combinations built by the [gluing of axes](smooth.md). There can be any finite set of slots. A map pulls back the tensor by acting on the paths.
2. **Coordinates.** [TensorBasis](../GR/TensorBasis.lean) proves a bijection between these tensors on a smooth open and arrays of smooth components. [TensorTransform](../GR/TensorTransform.lean) derives the Jacobian factors by differentiating the image of each standard path. No transformation rule is added to the definition of a path tensor.
3. **Descent.** [TupleLifting](../GR/TupleLifting.lean) lifts a tuple through any chart containing its base and identifies the overlap of tuple spaces. [TensorDescent](../GR/TensorDescent.lean) proves that matching is necessary and sufficient to glue the tensors. For two slots [BilinearMatch](../GR/BilinearMatch.lean) identifies the resulting equalizer with the original atlas tensors.
4. **The inverse metric.** [PathMetric](../GR/PathMetric.lean) requires that each linear functional on a tangent fibre have a unique representative under the pairing. This includes fibres over nonreduced algebras. [PerfectPairing](../GR/PerfectPairing.lean) proves the algebraic criterion over commutative rings. [MetricEquiv](../GR/MetricEquiv.lean) applies it at the generic point of each chart to obtain a *smooth* inverse matrix. In the reverse direction substitution gives a perfect pairing in every context.
5. **Signature.** [ReducedFrame](../GR/ReducedFrame.lean) tests four based paths and their real linear combinations. After any designated reduction the Gram form must be Minkowski. In dimension four the resulting real column map is injective and hence bijective. [PathOrientation](../GR/PathOrientation.lean) identifies this test, and the strict timelike inequality for the observer, with the ordinary ones. This makes no appeal to an order on nilpotents.
6. **Dynamics.** [PathEquation](../GR/PathEquation.lean) glues the Ricci and scalar contractions of [square holonomy](transport.md). At every point and for all based paths $v,w$ the equation reads

$$
\operatorname{Ric}(v,w)+\bigl(\Lambda-\tfrac12 R\bigr)g(v,w)=\kappa S(v,w).
$$

The proof of the converse evaluates on coordinate paths at a generic point. Thus it recovers equality of the smooth functions themselves. The intermediate contractions here still use the chart construction and its proved transformation law.

## What remains distinct from the comparison

The presheaf colimit uses chart-representable generalized points. A parameter domain may need an open cover before a map into the manifold admits such a representative. The theorem compares matching data in a fixed atlas and does not itself construct an equivalence between arbitrary sites, sheaf models, or choices of atlas. The ten programme milestones include many physical and analytic results beyond this kinematic and field-equation comparison.
