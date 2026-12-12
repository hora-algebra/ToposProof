# What would count as GR in SDG?

[Overview](README.md) · Baseline of 12 December 2026 · **All ten milestones are open.**

A separate AI agent proposed the rubric independently of the code inventory. The development agent assessed the evidence. These are judgments about coverage, with no external review. The rubric samples a research programme and does not exhaust GR.

| Level | Evidence for one criterion |
|---:|---|
| 0 | Absent or discussed only in prose |
| 25 | Formal definitions or statements |
| 50 | Core lemmas in a restricted setting |
| 75 | Formal result with a general SDG comparison still missing |
| 100 | Internal SDG proof or a proved bridge covering the intended result |

Average the criterion levels within each milestone and multiply by its weight divided by 100. Sum before rounding. For example, M5 contributes 12 × (50 + 75 + 0 + 50) / 400 = 5.25 points. The total is 27.595… out of 100. The percentages in the overview round to whole numbers. A milestone closes only when every criterion reaches 100 with a reproducible audit. Scores measure neither effort nor probability of success.

## M1

**Foundations · 12 points.** Internal logic 0, smooth reals 0, infinitesimal object 50, Kock–Lawvere 50, microlinearity 0, scope of model 50.

[Infinitesimal](GR/Infinitesimal.lean) proves a Kock–Lawvere result for natural families. [Yoneda](GR/Yoneda.lean) explains the polynomial restriction of affine observables. Smooth real functions require additional structure.

- [ ] Specify an internal model and smooth line, verify the infinitesimal axioms and prove the required limit diagrams for microlinear spaces. Identify which spaces are covered.

## M2

**Calculus · 10 points.** Tangent paths 50, vector fields 0, tensors 50, differential forms 0, exterior derivative 0, integration 0, Stokes 0.

[SyntheticChart](GR/SyntheticChart.lean) supplies directional differentiation and a chain rule. [Tensor](GR/Tensor.lean) handles tensor calculations in coordinates.

- [ ] Construct the tangent bundle from infinitesimal paths and its sections. Prove tensor and form operations are intrinsic, prove d² = 0, and derive Stokes with orientation and boundary hypotheses.

## M3

**Lorentz geometry · 12 points.** Nondegeneracy 75, signature 50, time orientation 25, Levi-Civita 75, geodesics 50, parallel transport 25.

[Koszul](GR/Koszul.lean) treats Levi-Civita data. [WaveFrame](GR/WaveFrame.lean) supplies a frame for the wave family. [Geodesic](GR/Geodesic.lean) and [Deviation](GR/Deviation.lean) connect trajectories and curvature.

- [ ] Construct time-oriented Lorentz metrics and prove existence and uniqueness of their intrinsic torsion-free metric connection. Recover geodesics and parallel transport with precise existence hypotheses.

## M4

**Curvature · 10 points.** Riemann, Ricci, scalar curvature, tensor symmetries, both Bianchi identities and Einstein divergence each score 75.

[Bianchi](GR/Bianchi.lean), [Contract](GR/Contract.lean) and [Conservation](GR/Conservation.lean) give the algebraic identities. [CurvatureChart](GR/CurvatureChart.lean) tracks coordinate changes.

- [ ] Compute transport around an infinitesimal rectangle over the ring with d² = e² = 0 and de retained. Fix loop orientation and prove agreement of the de coefficient with chart curvature.
- [ ] Prove the comparison is natural on overlaps and carries all contractions, symmetries and differential identities to the intrinsic theory.

## M5

**Field equations · 12 points.** Action with cosmological term 50, conservation 75, perfect fluid 0, Maxwell 50.

[InfinitesimalVariation](GR/InfinitesimalVariation.lean) handles local variation with a divergence term. [Conservation](GR/Conservation.lean) and [Maxwell](GR/Maxwell.lean) give balance identities.

- [ ] Derive the equations from an integrated action with justified boundary treatment. Establish intrinsic conservation for perfect fluids and Maxwell fields.

## M6

**Solutions and observables · 12 points.** Minkowski 75, Schwarzschild 0, Kerr 0, FLRW 0, gravitational redshift 0, light bending 0.

[WaveFlat](GR/WaveFlat.lean) treats flatness in the exact wave family. [WaveVariation](GR/WaveVariation.lean) relates harmonicity to local variation. The additional exact wave results are tracked separately in the [overview](README.md).

- [ ] Verify the four metrics on specified domains against their appropriate field equations and derive redshift and light bending from observer and geodesic data.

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

**Classical comparison · 6 points.** Smooth spacetime interpretation 50, metric 50, connection 50, curvature 50, field equations 50, global bridge 0.

[Comparison](GR/Comparison.lean) uses real dual-number probes for a chart-level interpretation. [OpenCover](GR/OpenCover.lean), [Manifold](GR/Manifold.lean) and [Descent](GR/Descent.lean) provide gluing and compatibility results.

- [ ] Prove the comparison on smooth spacetimes is compatible with restrictions, change of atlas and gluing. Establish preservation and reflection of the geometric structures and equations on its stated domain.
