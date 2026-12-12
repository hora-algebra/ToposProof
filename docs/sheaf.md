# A local model for the smooth line

[Proof map](../ROADMAP.md#m1) · [Test algebras](smooth.md) · [The equation](intrinsic.md)

A smooth function can be invertible near a point without being invertible on the entire parameter domain. For example, on the real line neither the coordinate nor one minus the coordinate has a global inverse. Yet the two loci of invertibility cover the line. This is the distinction the local model needs to retain.

## Which covers count?

A formal test consists of an ordinary finite-dimensional smooth open and a finite list of first-order extensions of its algebra of smooth functions. In one block all products of two new directions vanish. Between successive blocks the products survive. In particular one can distinguish a first-order plane from the square used in the curvature measurement.

[BlockUniversal](../GR/BlockUniversal.lean) and [JointTaylor](../GR/JointTaylor.lean) justify substitutions of infinitesimals into the algebra with its smooth functional calculus. Morphisms between tests include arbitrary smooth substitutions. [FormalRestriction](../GR/FormalRestriction.lean) proves the factorization through smaller opens needed to pull a cover back along such a substitution.

A cosieve of extensions of an algebra covers if every map to a formal test belongs to the cosieve locally on the ordinary parameter open. [FormalCover](../GR/FormalCover.lean) proves maximality, stability and transitivity. At a formal test itself, it suffices to check that the identity belongs locally. A sample over a general algebra gives a value after each map to a formal test, compatibly with all further formal maps. At a formal test, the identity map recovers the entire sample.

[FormalEqualizer](../GR/FormalEqualizer.lean) glues coefficients on arbitrary open covers, including the mixed coefficients. [SampledSheaf](../GR/SampledSheaf.lean) proves the full matching-family condition for a sampled object from such gluing on formal opens. [SheafYoneda](../GR/SheafYoneda.lean) applies it to representables. [SheafCharts](../GR/SheafCharts.lean) proves that functions on an open in this model are exactly ordinary smooth functions. Maps of opens are precisely smooth maps up to equality on the source open.

## What happens to differentiation?

Write $R$ for the sheaf of samples of the line and $D$ for the sheaf of square-zero elements. [SheafLine](../GR/SheafLine.lean) constructs the ring and proves this identification of the infinitesimal subobject. [SheafExponent](../GR/SheafExponent.lean) proves the sheaf condition for the product and exponential used below.

[SheafPaths](../GR/SheafPaths.lean) proves that maps out of $D$ into a sampled object correspond to samples of its original tangent object. The inverse uses evaluation at the generic infinitesimal on the prolonged formal test. In particular [SheafKL](../GR/SheafKL.lean) proves the natural isomorphism

$$R^D \\simeq R \\times R.$$

At every stage a generalized function has a unique pair $(a,b)$ with $f(d)=a+db$ after every substitution, for every infinitesimal $d$ in the extended context. Substituting a real value alone would lose the slope.

## Internal logic and locality

[LocalLogic](../GR/LocalLogic.lean) constructs closure of predicates by covers, proves the laws of a nucleus and establishes the quantifier adjunctions with local witnesses. [SheafTruth](../GR/SheafTruth.lean) constructs the sheaf of closed truth values and classifies local predicates.

[SheafUnits](../GR/SheafUnits.lean) proves that invertibility is equivalent to nonvanishing at every ordinary reduction of every formal test. Reciprocation on the punctured line supplies the inverse on a test. Uniqueness makes all these inverses compatible. [LocalRing](../GR/LocalRing.lean) proves both internal statements

$$\\neg(x=0) \\iff x\\in R^\\times, \\qquad x+y\\in R^\\times \\implies x\\in R^\\times \\lor y\\in R^\\times.$$

Here the disjunction permits different choices on different open sets. [LocalInfinitesimal](../GR/LocalInfinitesimal.lean) disproves excluded middle for the zero predicate even with this interpretation. The generic infinitesimal has unit slope and zero reduction on every smaller open through a chosen point. Neither equality to zero nor invertibility can hold there.

## Scope

This is a specific site of iterated first-order blocks. No assertion about arbitrary Weil algebras or equivalence to a named smooth topos is needed. The stage-level limit results in [Microlinear](../GR/Microlinear.lean) and [GluedLimits](../GR/GluedLimits.lean) have explicit diagram hypotheses. Ordinary chart objects and their finite prolongations retain all values at formal stages. Sampling an arbitrary presheaf alone need not make it a sheaf. In particular the original single-chart quotient used in [IntrinsicEinstein](../GR/IntrinsicEinstein.lean) should be distinguished from a space of plots covered by several charts.
