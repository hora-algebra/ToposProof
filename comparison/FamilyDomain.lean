import comparison.FamilyTotal
import comparison.SpacetimeShift

/-! For the sheaf X of plots of a smooth domain P, a point of X × V is a point
of P × ℝ⁴. Scalars on X × V are therefore smooth functions on P × ℝ⁴. A vertical
infinitesimal step changes them by the spacetime derivatives alone. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Labels
noncomputable section

variable {J : Type} [Fintype J] {P : Domain J} {Y : Sheaf} {A : Stage}

abbrev Param (P : Domain J) : Sheaf := Plain P
abbrev Whole (P : Domain J) : Sheaf := Relative.World (Param P)

/-- Put parameter and spacetime coordinates together. -/
def join (P : Domain J) : Hom (Whole P) (Plain (total P)) where
  app z := {
    val W φ := ⟨Sum.elim (z.1.val W φ).val (fun i => (coords (Y := line) z.2 i).val W φ),
      fun p hp => (z.1.val W φ).property p hp⟩
    natural T W φ ψ := Subtype.ext <| funext fun l => by
      cases l with
      | inl j => exact congrArg (fun q : Pt P W.alg => q.val j) (z.1.natural T W φ ψ)
      | inr i => exact (coords (Y := line) z.2 i).natural T W φ ψ }
  natural {B C} φ z := Sample.ext fun W ψ => Subtype.ext <| funext fun l => by
    cases l with
    | inl j => rfl
    | inr i =>
      exact congrArg (fun r : R.obj C => r.val W ψ) (coords_map (Y := line) φ z.2 i).symm

def split (P : Domain J) : Hom (Plain (total P)) (Whole P) where
  app z := (
    { val W φ := ⟨fun j => (z.val W φ).val (.inl j), fun p hp => (z.val W φ).property p hp⟩
      natural T W φ ψ := Subtype.ext <| funext fun j =>
        congrArg (fun q : Pt (total P) W.alg => q.val (.inl j)) (z.natural T W φ ψ) },
    assemble (Y := line) fun i =>
      { val W φ := (z.val W φ).val (.inr i)
        natural T W φ ψ :=
          congrArg (fun q : Pt (total P) W.alg => q.val (.inr i)) (z.natural T W φ ψ) })
  natural φ _ := Prod.ext rfl (assemble_map (Y := line) φ _)

theorem split_join : (split P).comp (join P) = Morph.id _ := by
  apply Morph.ext
  intro A z
  exact Prod.ext rfl (coords_ext (Y := line) fun i => coords_assemble (Y := line) _ i)

theorem join_split : (join P).comp (split P) = Morph.id _ := by
  apply Morph.ext
  intro A z
  refine Sample.ext fun W φ => Subtype.ext <| funext fun l => ?_
  cases l with
  | inl j => rfl
  | inr i => exact congrArg (fun r : R.obj A => r.val W φ) (coords_assemble (Y := line) _ i)

/-- Smooth functions on P × ℝ⁴ as scalars on X × V. -/
def scalars (P : Domain J) : Functions (total P) ≃ Hom (Whole P) line where
  toFun f := (display (total P) f).comp (join P)
  invFun f := (display (total P)).symm (f.comp (split P))
  left_inv f := by
    change (display _).symm ((display _ f).comp ((join P).comp (split P))) = f
    rw [join_split]
    exact (display _).symm_apply_apply f
  right_inv f := by
    change ((display _) ((display _).symm (f.comp (split P)))).comp (join P) = f
    rw [Equiv.apply_symm_apply]
    change f.comp ((split P).comp (join P)) = f
    rw [split_join]
    rfl

/-- Evaluate smooth functions at a generalized point of X × V. -/
def ev (z : (Whole P).space.obj A) : Functions (total P) →+* R.obj A :=
  atPlot ((join P).app z)

theorem scalars_app (f : Functions (total P)) (z : (Whole P).space.obj A) :
    (scalars P f).app z = ev z f := rfl

theorem ev_ext {f g : Functions (total P)}
    (h : ∀ (A : Stage) (z : (Whole P).space.obj A), ev z f = ev z g) : f = g :=
  (scalars P).injective (Morph.ext h)

theorem half_ev (z : (Whole P).space.obj A) : ev z (half P) = oneHalf A := by
  apply Sample.ext
  intro W φ
  exact (φ.real (1/2)).symm

theorem ev_sample (f : Fn (total P)) (z : (Whole P).space.obj A) (W : Test) (φ : Arrow A W.alg) :
    (ev z (smoothEquiv _ f)).val W φ = W.alg.act (((join P).app z).val W φ).property f := rfl

variable [DecidableEq J]

/-- The parameter is unchanged on a vertical step. The remaining four slots
give the usual first-order formula. -/
theorem step_ev (p : Hom Y (Whole P)) (u : Hom Y V) (h : Hom Y delta)
    (f : Functions (total P)) (y : Y.space.obj A) :
    ev ((Relative.step p u h).app y) f = ev (p.app y) f +
      inc.app (h.app y) * ∑ i : K, (Coordinates.read u i).app y * ev (p.app y) (D i f) := by
  obtain ⟨f,rfl⟩ := (smoothEquiv _).surjective f
  simp only [D, diff_eq]
  apply Sample.ext
  intro W φ
  let z := ((join P).app (p.app y)).val W φ
  let w : J ⊕ K → W.alg.ring :=
    Sum.elim (fun _ => 0) fun i => ((Coordinates.read u i).app y).val W φ
  let t := (h.app y).val W φ
  have moved : (((join P).app ((Relative.step p u h).app y)).val W φ).val =
      fun l => z.val l + t.val * w l := by
    funext l
    cases l with
    | inl j =>
      change ((p.app y).1.val W φ).val j = ((p.app y).1.val W φ).val j + t.val * 0
      rw [mul_zero, add_zero]
    | inr i =>
      have e : (Coordinates.read (Jet.advance (Relative.two p) h u) i).app y =
          (Coordinates.read (Relative.two p) i).app y +
            inc.app (h.app y) * (Coordinates.read u i).app y := by
        rw [Jet.advance, Coordinates.entry]
      exact congrArg (fun r : R.obj A => r.val W φ) e
  have taylor := W.alg.taylor z.property t.val t.property w f
  rw [ev_sample, act_congr _ (z.property.move t.property w) moved, taylor]
  change _ = Formal.read W φ (ev (p.app y) (smoothEquiv _ f) + inc.app (h.app y) *
    ∑ i : K, (Coordinates.read u i).app y * ev (p.app y) (smoothEquiv _ (d (Sum.inr i) f)))
  simp only [map_add, map_mul, map_sum]
  rw [Fintype.sum_sum_type]
  change _ + _ * (∑ j : J, 0 * _ + _) = _
  simp only [zero_mul, Finset.sum_const_zero, zero_add]
  rfl

#print axioms scalars
#print axioms step_ev
end
end ToposProof.Gravity.Families
