import GR.SheafTruth

/-!
# Units and the smooth local ring

The reciprocal on the punctured line is an allowed smooth operation.
On a formal open the locus of invertibility is itself open. At a
general stage the inverse is assembled by uniqueness.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
variable {A B : Stage}

theorem stage_unit (x : A.ring) : IsUnit x ↔ ∀ p ∈ A.faces, p x ≠ 0 := by
  refine ⟨fun h p _ => (h.map p).ne_zero,?_⟩
  intro h
  let U : Domain Unit :=
    ⟨{y | y () ≠ 0},isOpen_ne.preimage (continuous_apply ())⟩
  let g := mk U (fun y => (y ())⁻¹)
    ((contDiff_apply ℝ (fun _ : Unit => ℝ) ()).contDiffOn.inv fun _ hx => hx)
  have e : coord U () * g = 1 := GR.Smooth.ext fun y =>
    mul_inv_cancel₀ (show y.val () ≠ 0 from y.property)
  have hx : A.In U (fun _ => x) := fun p hp => h p hp
  refine isUnit_iff_exists_inv.mpr ⟨A.act hx g,?_⟩
  have k := congrArg (A.act hx) e
  rw [map_mul,A.projections,map_one] at k
  exact k

theorem on_open (T : Test) (x : T.alg.ring) (p : Point T.dom)
    (h : value T.shape p x ≠ 0) :
    ∃ (V : Domain T.dim) (i : V.carrier ⊆ T.dom.carrier), p.val ∈ V.carrier ∧
      IsUnit ((T.res i).hom x) := by
  let f : Fn T.dom := (project (chartStage T.dom) T.shape).hom x
  let V : Domain T.dim := ⟨T.dom.carrier ∩ extFn f.val ⁻¹' {r | r ≠ 0},
    (smooth f).continuousOn.isOpen_inter_preimage T.dom.isOpen isOpen_ne⟩
  let i : V.carrier ⊆ T.dom.carrier := fun _ a => a.1
  refine ⟨V,i,⟨p.property,?_⟩,(stage_unit (A:=(T.sub V).alg) _).mpr ?_⟩
  · change extFn f.val p.val ≠ 0
    rw [ext_val]
    exact h
  · intro q hq
    obtain ⟨y,rfl⟩ := faces T.shape V q hq
    have e : extFn f.val y.val ≠ 0 := y.property.2
    rw [ext_val _ (⟨y.val,i y.property⟩ : Point T.dom)] at e
    erw [cut_value]
    exact e

def observe (T : Test) (φ : Arrow A T.alg) (p : Point T.dom) : R.obj A →+* ℝ :=
  (value T.shape p).comp (read T φ)

theorem observe_cut (T : Test) (φ : Arrow A T.alg) (x : R.obj A)
    {V : Domain T.dim} (i : V.carrier ⊆ T.dom.carrier) (p : Point V) :
    observe (T.sub V) ((T.res i).comp φ) p x =
      observe T φ ⟨p.val,i p.property⟩ x := by
  change value T.shape p (x.val (T.sub V) ((T.res i).comp φ)) = _
  rw [← x.natural]
  exact cut_value T.shape i p _

theorem unit_test (x : R.obj A) :
    IsUnit x ↔ ∀ (T : Test) (φ : Arrow A T.alg) (p : Point T.dom), observe T φ p x ≠ 0 := by
  refine ⟨fun h T φ p => (h.map (observe T φ p)).ne_zero,?_⟩
  intro h
  have u (T : Test) (φ : Arrow A T.alg) : IsUnit (read T φ x) := by
    apply (stage_unit (A:=T.alg) _).mpr
    intro q hq
    obtain ⟨y,rfl⟩ := faces T.shape T.dom q hq
    exact h T φ y
  choose b hb using fun T φ => isUnit_iff_exists_inv.mp (u T φ)
  refine isUnit_iff_exists_inv.mpr ⟨⟨b,?_⟩,Sample.ext hb⟩
  intro T W φ ψ
  apply (u W (ψ.comp φ)).mul_left_cancel
  have e : read W (ψ.comp φ) x = ψ.hom (read T φ x) := (x.natural T W φ ψ).symm
  change _ * ψ.hom (b T φ) = _
  rw [hb W,e,← map_mul,hb T,map_one]

theorem unit_near (T : Test) (φ : Arrow A T.alg) (x : R.obj A) (p : Point T.dom)
    (h : observe T φ p x ≠ 0) :
    ∃ (V : Domain T.dim) (i : V.carrier ⊆ T.dom.carrier), p.val ∈ V.carrier ∧
      IsUnit (subst ((T.res i).comp φ) x) := by
  obtain ⟨V,i,m,u⟩ := on_open T (read T φ x) p h
  refine ⟨V,i,m,?_⟩
  have e : read (T.sub V) ((T.res i).comp φ) x = (T.res i).hom (read T φ x) :=
    (x.natural T (T.sub V) φ _).symm
  erw [at_test x (T.sub V),e]
  exact u.map (constants _)

end GR.Synthetic.Formal
