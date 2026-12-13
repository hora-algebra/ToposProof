# GR in SDG · historical assessment

**12 December 2026 · 64.4/100 · 6 of 10 GR milestones.** This page preserves the assessment of the Lean study at `672a5a1`. The [ToposProof milestones](MILESTONES.md) start with a separate baseline. [Browse the Lean results](docs/gr-results.md).

[Overview](README.md) · 12 December 2026 · **M1, M2, M3, M4, M5 and M10 meet their stated criteria here.**

A separate AI agent proposed the rubric independently of the code inventory. The development agent assessed the evidence. These are judgments about coverage, with no external review. The rubric samples a research programme and does not exhaust GR.

| Level | Evidence for one criterion |
|---:|---|
| 0 | Absent or discussed only in prose |
| 25 | Formal definitions or statements |
| 50 | Core lemmas in a restricted setting |
| 75 | Formal result with a general SDG comparison still missing |
| 100 | Internal SDG proof or a proved bridge covering the intended result |

Average the criterion levels within each milestone and multiply by its weight divided by 100. Sum before rounding. For example, M5 contributes 12 × (100 + 100 + 100 + 100) / 400 = 12 points. The total is 64.416… out of 100. A milestone closes only when every criterion reaches 100 with a reproducible audit. Scores measure neither effort nor probability of success.

## M1

**Foundations · 12 points.** Internal logic 100, smooth reals 100, infinitesimal object 100, Kock–Lawvere 100, microlinearity 100, scope of model 100.

[Smooth stages](docs/smooth.md) covers the internal logic, smooth charts, tangent extension and Kock–Lawvere isomorphism. [GluedLimits](GR/GluedLimits.lean) proves preservation of connected diagrams of extensions covering real reductions. It applies to the glued spacetime, with the hypotheses on the diagram given explicitly.

- [x] Verify the infinitesimal axioms and gluing on the specified spaces.
- [x] Establish [locality of the smooth line and open-cover descent](docs/sheaf.md), with sheaf Kock–Lawvere, local logic, the local ring law, a counterexample to excluded middle and fully faithful smooth charts.

## M2

**Calculus · 10 points.** Tangent paths 100, vector fields 100, tensors 100, differential forms 100, exterior derivative 100, integration 100, Stokes 100.

[GluedFields](GR/GluedFields.lean) identifies global sections with matching fields. [AtlasConnection](GR/AtlasConnection.lean) constructs differential operators, and [TransportTensor](GR/TransportTensor.lean) treats tensor slots along edges. [TensorBasis](GR/TensorBasis.lean), [TensorTransform](GR/TensorTransform.lean) and [TensorDescent](GR/TensorDescent.lean) classify natural multilinear functions of paths of any finite covariant rank and prove the pullback and overlap laws.

- [x] Construct the tangent bundle from infinitesimal paths and its sections.
- [x] Construct [alternating functions on internal paths](docs/forms.md) in every degree. [SheafFormDescent](GR/SheafFormDescent.lean) proves their equivalence with forms on the chart quotient. [SheafExterior](GR/SheafExterior.lean) proves naturality, uniqueness on plots and d² = 0.
- [x] Establish [integration and Stokes on oriented smooth cubical chains](docs/stokes.md), with the [change of parameters law](GR/IntegrationOrientation.lean) and [boundary squared equal to zero](GR/BoundarySquared.lean). This is real integration with an explicit chain as input. It does not construct a fundamental chain on every manifold.
- [x] Construct the [exterior product on sheaf paths](GR/SheafWedge.lean) and prove its pullback law, the [coordinate minor formula](GR/CoordinateArea.lean) and [linearity](GR/SheafFormLinearity.lean). [ChainPairing](GR/ChainPairing.lean) proves invariance for homologous cycles and cohomologous forms.

## M3

**Lorentz geometry · 12 points.** Nondegeneracy 100, signature 100, time orientation 100, Levi-Civita 100, geodesics 100, parallel transport 100.

[Time orientation and locality](docs/locality.md) proves observer independence of the future cone and descends the solution comparison to time orientations. [The intrinsic Levi-Civita theorem](docs/connection.md) proves unique existence directly for a natural map on double paths and [ConnectorDerivative](GR/ConnectorDerivative.lean) recovers the covariant derivative. [MicroConnection](GR/MicroConnection.lean) characterizes the unique metric and closing infinitesimal transport. [EdgeChart](GR/EdgeChart.lean) verifies the transformation law. [WaveFrame](GR/WaveFrame.lean) supplies a frame for the wave family. [Geodesic](GR/Geodesic.lean) and [Deviation](GR/Deviation.lean) connect trajectories and curvature.

- [x] Construct Lorentz metrics with a timelike observer and prove existence and uniqueness of the infinitesimal torsion-free metric connection.
- [x] Compare time directions independently of the representative observer.
- [x] Recover geodesics and parallel transport with precise existence hypotheses. [Finite curves](docs/motion.md) compares the intrinsic laws with smooth ODEs and proves [maximality on Hausdorff manifolds](GR/MaximalPlot.lean), [unique parallel extension on connected open intervals](GR/PlotTransport.lean) and [linear isometry](GR/ParallelMetric.lean). Initial data here are individual tangents at real instants. The theorem allows geodesics of finite lifetime.

## M4

**Curvature · 10 points.** Riemann, Ricci, scalar curvature, tensor symmetries, both Bianchi identities and Einstein divergence each score 100 on the specified smooth atlas model.

[The two-route measurement](docs/intrinsic.md) determines curvature on all tangent paths and proves both traces independent of the frame. [Transport](docs/transport.md) explains the proof chain. [LoopCurvature](GR/LoopCurvature.lean) supplies the contractions and overlap law. [TransportTensor](GR/TransportTensor.lean) proves the symmetries and differential identities for the transported tensors. [AtlasConnection](GR/AtlasConnection.lean) gives the curvature commutator for arbitrary matching fields.

- [x] Compute transport around an infinitesimal rectangle over the ring with d² = e² = 0 and de retained. Fix loop orientation and prove agreement of the de coefficient with chart curvature.
- [x] Prove the comparison is natural on overlaps and carries all contractions, symmetries and differential identities to the intrinsic theory.

## M5

**Field equations · 12 points.** Action with cosmological term 100, conservation 100, perfect fluid 100, Maxwell 100.

[SheafCorrespondence](GR/SheafCorrespondence.lean) and [the sheaf formulation](docs/plots.md) treat arbitrary plots, perfect pairings and observer sections. [IntrinsicEinstein](GR/IntrinsicEinstein.lean) proves equivalence of the sourced equation defined by paths and the smooth one. [InfinitesimalVariation](GR/InfinitesimalVariation.lean) handles local variation with a divergence term. [Conservation](GR/Conservation.lean) and [Maxwell](GR/Maxwell.lean) give balance identities. [Divergence from horizontal paths](docs/divergence.md) gives the [intrinsic source balance](GR/IntrinsicBalance.lean) and its [isometry law](GR/DivergenceIsometry.lean).

- [x] Derive the equations from an [integrated action](docs/action.md). The proof retains [the boundary integral](GR/HilbertAction.lean), then fixes the first jet of the variation and proves [equivalence on spacetime plots](GR/SpacetimeAction.lean). General symmetric sources enter as virtual work. The [Einstein–Maxwell theorem](docs/coupled.md) derives the stress and dynamical equations from [one integrated action](GR/JointAction.lean) for a closed two-form.
- [x] Prove [energy balance and Euler’s equation](docs/fluid.md) equivalent to intrinsic conservation of [perfect fluid stress](GR/PerfectFluid.lean), including free fall for dust of invertible density.
- [x] Establish [intrinsic Maxwell stress conservation](docs/maxwell.md) and [the force law with current](GR/MaxwellForce.lean). The [stress characterization](GR/ElectromagneticStress.lean) uses a metric trace tested in every finite frame.

## M6

**Solutions and observables · 12 points.** Minkowski 100, Schwarzschild 0, Kerr 0, FLRW 0, gravitational redshift 0, light bending 0.

[WaveFlat](GR/WaveFlat.lean) treats flatness in the exact wave family. [WaveVariation](GR/WaveVariation.lean) relates harmonicity to local variation. The additional exact wave results are tracked separately in the [overview](README.md).

- [x] Verify [Minkowski spacetime](docs/solutions.md#minkowski-spacetime) on all of real four-space, including vanishing of the two-route curvature experiment and complete [inertial motion](GR/InertialPaths.lean).
- [ ] Verify Schwarzschild, Kerr and FLRW on specified domains against their appropriate field equations.
- [ ] Derive redshift and light bending from observer and geodesic data.

## M7

**Weak fields · 8 points.** Newtonian limit, linearization, gauge, two polarizations and energy flux each score 0.

- [ ] Derive the Newtonian regime under stated scaling assumptions. Derive the linearized equations and gauge freedom, isolate the physical polarizations and prove a flux formula. Exact polynomial waves alone do not establish these claims.

## M8

**Global causality · 10 points.** Causal relations 25, global hyperbolicity 0, horizons 0, geodesic incompleteness 0, Raychaudhuri 0, singularity theorem 0.

[Causal](GR/Causal.lean) treats pointwise future cones. This leaves global reachability open.

- [ ] Construct causal relations via curves and define global hyperbolicity and horizons. Prove Raychaudhuri and a singularity theorem concluding geodesic incompleteness under explicit assumptions.

## M9

**Initial data · 8 points.** 3+1 split, constraints, propagation, local existence and geometric uniqueness each score 0.

- [ ] Derive the Hamiltonian and momentum constraints, prove propagation and establish local development and uniqueness up to isometry with explicit regularity assumptions.

## M10

**Classical comparison · 6 points.** Smooth spacetime interpretation 100, metric 100, connection 100, curvature 100, field equations 100, global bridge 100.

[SyntheticManifold](GR/SyntheticManifold.lean) compares solution spaces for a fixed atlas. [GluedSpace](GR/GluedSpace.lean) and [GluedFields](GR/GluedFields.lean) compare global scalars and tangent sections. [The path comparison](docs/correspondence.md) identifies perfect pairings, observer fields and the equations for fixed chart choices. [AtlasConnection](GR/AtlasConnection.lean) compares the covariant derivative and curvature operators.

- [x] Prove the field equation is local on a cover of ordinary points by étale maps.
- [x] Prove compatibility with change of atlas and gluing. [Diffeomorphism naturality](docs/rechart.md) gives the equivalences, checks the ordinary derivative formulas and proves preservation and reflection of the geometric data and equation. The final change-of-atlas theorem uses small smooth manifolds without boundary and matching-family tensors.
