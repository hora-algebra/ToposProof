import comparison.Contraction
import GR.SheafCharts
import GR.ConnectorMetric

/-! The partial derivative on an open chart is the slope from the actual
Kock–Lawvere isomorphism of the smooth sheaf model. -/
namespace ToposProof.Gravity.Chart
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Four
noncomputable section

abbrev Region (U : Domain K) : Sheaf := ⟨chart U, chart_sheaf U⟩

variable {U : Domain K} {A : Stage}

def display (U : Domain K) : Functions U ≃ Hom (Region U) line :=
  (scalarMaps (openSpace U)).trans (chartMaps U Line)

def atPlot (x : (Region U).space.obj A) : Functions U →+* R.obj A where
  toFun f := (display U f).app x
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem sample_value (x : Pt U A) (f : Functions U) :
    atPlot ((sample (openSpace U)).app x) f = constants A (Grid.read x f) :=
  Sample.ext fun _ φ => (f.property _ _ φ x).symm

def coordinateRay (U : Domain K) (i : K) : Morph (openSpace U) (T (openSpace U)) :=
  (chartTangent U).inv.comp ⟨fun x => (x, GR.axis i), by
    intro A B φ x
    refine Prod.ext rfl ?_
    funext k
    change φ.hom (GR.axis i k) = GR.axis i k
    unfold GR.axis
    split <;> simp⟩

def ray (U : Domain K) (i : K) : Hom (Region U) (functions delta (Region U)) :=
  (Formal.paths (openSpace U)).inv.comp (sampledMap (coordinateRay U i))

def restrictRay (i : K) (f : Hom (Region U) line) : Hom (Region U) Gravity.paths where
  app x := {
    app φ d := f.app (((ray U i).app x).app φ d)
    natural φ ψ d := (f.natural ψ _).trans
      (congrArg (fun z => f.app z) (((ray U i).app x).natural φ ψ d)) }
  natural _ _ := rfl

def derivative (i : K) (f : Hom (Region U) line) : Hom (Region U) line :=
  (E.snd line line).comp (Gravity.coefficients.comp (restrictRay i f))

theorem ray_value (i : K) (f : Functions U) (x : (Region U).space.obj A) :
    (restrictRay i (display U f)).app x = Path.decode
      ((sampledMap ((T.map (scalarMaps _ f)).comp (coordinateRay U i))).app x) := by
  apply Family.ext
  intro B φ d
  apply Sample.ext
  intro W ψ
  exact ((scalarMaps _ f).natural ((Arrow.id W.alg).evaluate (d.val W ψ))
    ((coordinateRay U i).app (x.val W (ψ.comp φ)))).symm

theorem derivative_display (i : K) (f : Functions U) :
    derivative i (display U f) = display U (diff i f) := by
  apply Morph.ext
  intro A x
  change (Formal.KL.component A ((restrictRay i (display U f)).app x)).2 = _
  rw [ray_value]
  change ((sampledProduct Line Line).hom.app ((sampledMap splitLine.hom).app
    (Path.encode (Path.decode _)))).2 = _
  rw [Path.encode_decode]
  rfl

theorem derivative_smooth (i : K) (f : Fn U) :
    derivative i (display U (smoothEquiv U f)) = display U (smoothEquiv U (d i f)) := by
  rw [derivative_display, diff_eq]

theorem origin (i : K) (f : Hom (Region U) line) (x : (Region U).space.obj A) :
    (Formal.KL.component A ((restrictRay i f).app x)).1 = f.app x := by
  obtain ⟨g,rfl⟩ := (display U).surjective f
  rw [ray_value]
  change ((sampledProduct Line Line).hom.app ((sampledMap splitLine.hom).app
    (Path.encode (Path.decode _)))).1 = _
  rw [Path.encode_decode]
  apply Sample.ext
  intro W φ
  exact Grid.path_const (Fan.toTangent (x.val W φ) (GR.axis i)) g

def Slope (i : K) (f b : Hom (Region U) line) : Prop :=
  ∀ {A B : Stage} (x : (Region U).space.obj A) (φ : Arrow A B) (d : Delta.obj B),
    ((restrictRay i f).app x).app φ d =
      subst φ (f.app x) + inc.app d * subst φ (b.app x)

theorem slope_iff (i : K) (f b : Hom (Region U) line) :
    Slope i f b ↔ b = derivative i f := by
  constructor
  · intro h
    apply Morph.ext
    intro A x
    apply congrArg (@Prod.snd (R.obj A) (R.obj A) : R.obj A × R.obj A → R.obj A)
      (a₁ := (f.app x, b.app x)) (a₂ := Formal.KL.component A ((restrictRay i f).app x))
    apply (Formal.KL.component A).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Family.ext fun _ φ t => (linear_formula _ φ t).trans (h x φ t).symm
  · rintro rfl A B x φ t
    have h := linear_formula (Formal.KL.component A ((restrictRay i f).app x)) φ t
    rw [Equiv.symm_apply_apply, origin] at h
    exact h

#print axioms slope_iff
#print axioms derivative_smooth
end
end ToposProof.Gravity.Chart
