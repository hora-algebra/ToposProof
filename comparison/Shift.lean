import comparison.Derivative

/-! An arbitrary parameterized vector gives an infinitesimal displacement
in a chart. Its action on a scalar is the directional KL expansion. -/
namespace ToposProof.Gravity.Chart
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Four Coordinates
noncomputable section

variable {U : Domain K} {X : Sheaf} {A : Stage}

def velocity (u : Hom X V) : Morph X.space (sampled (vectors K)) where
  app x := {
    val W φ i := ((Coordinates.read u i).app x).val W φ
    natural T W φ ψ := funext fun i => ((Coordinates.read u i).app x).natural T W φ ψ }
  natural φ x := by
    apply Sample.ext
    intro W ψ
    funext i
    exact congrArg (fun r : R.obj _ => r.val W ψ) ((Coordinates.read u i).natural φ x)

def liftRay (p : Hom X (Region U)) (u : Hom X V) : Morph X.space (sampled (T (openSpace U))) :=
  (sampledMap (chartTangent U).inv).comp ((sampledProduct (openSpace U) (vectors K)).inv.comp
    ⟨fun x => (p.app x, (velocity u).app x),
      fun φ x => Prod.ext (p.natural φ x) ((velocity u).natural φ x)⟩)

def move (p : Hom X (Region U)) (u : Hom X V) : Hom X (functions delta (Region U)) :=
  (Formal.paths (openSpace U)).inv.comp (liftRay p u)

def shift (p : Hom X (Region U)) (u : Hom X V) (d : Hom X delta) : Hom X (Region U) :=
  call (move p u) d

theorem shift_scalar (p : Hom X (Region U)) (u : Hom X V) (d : Hom X delta)
    (f : Functions U) (x : X.space.obj A) :
    atPlot ((shift p u d).app x) f = atPlot (p.app x) f +
      inc.app (d.app x) * ∑ i : K, (Coordinates.read u i).app x * atPlot (p.app x) (diff i f) := by
  apply Sample.ext
  intro W φ
  let y := (p.app x).val W φ
  let v := ((velocity u).app x).val W φ
  let z := Fan.toTangent y v
  let ε := (d.app x).val W φ
  have e := ((scalarMaps _ f).natural ((Arrow.id W.alg).evaluate ε) z.val).symm
  change ((scalarMaps _ f).app _) =
    Formal.read W φ (atPlot (p.app x) f + inc.app (d.app x) *
      ∑ i : K, (Coordinates.read u i).app x * atPlot (p.app x) (diff i f))
  simp only [map_add, map_mul, map_sum]
  refine e.trans ?_
  change (f.val W.alg.tangent z.val).fst + ε.val * (f.val W.alg.tangent z.val).snd = _
  rw [Grid.path_const z, Grid.path_slope z]
  rfl

#print axioms shift_scalar
end
end ToposProof.Gravity.Chart
