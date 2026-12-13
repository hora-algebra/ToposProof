import comparison.Specialize
import comparison.Shift

/-! Identify the coefficient used on the far edge of an infinitesimal
square with the actual connection evaluated at the shifted point. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal Four Coordinates Chart
open Model Koszul
noncomputable section

variable {X Y : Sheaf} {A : Stage}

theorem extension_pull (C : Hom X Cube) (p : Hom Y X) :
    (extension C).comp p = extension (C.comp p) := by
  unfold extension
  refine (reindex (M := model I) Components.extend _ p).trans ?_
  apply congrArg (eval Components.extend)
  apply Env.ext
  intro i v
  repeat' first | rfl | cases ‹Var _ _›

theorem rates_pull (D : Hom X Table) (p : Hom Y X) :
    (rates D).comp p = rates (D.comp p) := by
  unfold rates
  refine (reindex (M := model I) Components.rates _ p).trans ?_
  apply congrArg (eval Components.rates)
  apply Env.ext
  intro i v
  repeat' first | rfl | cases ‹Var _ _›

theorem edge_pull (G : Hom X ΓSpace) (P : Hom X Rate) (p : Hom Y X) :
    (edge G P).comp p = edge (G.comp p) (P.comp p) := by
  unfold edge
  refine (reindex (M := model I) Components.edge _ p).trans ?_
  apply congrArg (eval Components.edge)
  apply Env.ext
  intro i v
  repeat' first | rfl | cases ‹Var _ _›

theorem edge_apply (G : Hom X ΓSpace) (P : Hom X Rate) (u v w : Hom X V)
    (d : Hom X delta) (a : K) (x : X.space.obj A) :
    (read (apply₂ (call (call (edge G P) u) d) v w) a).app x =
      (read (apply₂ G v w) a).app x +
      inc.app (d.app x) * (read (apply₃ P u v w) a).app x := by
  unfold apply₂ Coordinates.read edge Components.edge
  rw [beta, beta, beta, beta, beta]
  rfl

private theorem collect {R : Type*} [CommRing R] (d : R) (u v f : K → R) (g : K → K → R) :
    ∑ j, v j * (f j + d * ∑ i, u i * g i j) =
      (∑ j, v j * f j) + d * ∑ i, u i * ∑ j, v j * g i j := by
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

variable {U : GR.Smooth.Domain K}

theorem coefficient_shift (p : Hom X (Region U)) (u : Hom X V) (d : Hom X delta)
    (C : Hom (Region U) Cube) (b c a : K) (x : X.space.obj A) :
    (entry₃ (C.comp (Chart.shift p u d)) b c a).app x =
      (entry₃ (C.comp p) b c a).app x + inc.app (d.app x) *
        ∑ i : K, (read u i).app x * (entry₄ ((firstJet C).comp p) i b c a).app x := by
  simp only [entry₄, entry₃, entry₂, ← read_reindex, firstJet, entry]
  obtain ⟨f,h⟩ := (display U).surjective (entry₃ C b c a)
  unfold entry₃ entry₂ at h
  simp only [← h, derivative_display]
  exact shift_scalar p u d f x

/-- The edge chosen by the internal calculation, for any table of smooth
coefficients C and its actual first jet. -/
def displaced (C : Hom (Region U) Cube) : Hom (Region U) Nearby :=
  edge (extension C) (rates (firstJet C))

theorem displaced_apply (C : Hom (Region U) Cube) (p : Hom X (Region U))
    (u v w : Hom X V) (d : Hom X delta) :
    apply₂ (call (call ((displaced C).comp p) u) d) v w =
      apply₂ ((extension C).comp (Chart.shift p u d)) v w := by
  apply Coordinates.ext
  intro a
  apply Morph.ext
  intro A x
  unfold displaced
  rw [edge_pull, edge_apply, rates_pull, rates_apply, extension_pull, extension_pull]
  simp only [apply₂, extension_apply, coefficient_shift, entry₄]
  simp only [collect]

def AlongShift (C : Hom (Region U) Cube) (N : Hom (Region U) Nearby) : Prop :=
  ∀ {Y : Sheaf} (p : Hom Y (Region U)) (u : Hom Y V) (d : Hom Y delta),
    call (call (N.comp p) u) d = (extension C).comp (Chart.shift p u d)

private theorem ext₂ {A B C : Sheaf} {f g : Hom X (functions A (functions B C))}
    (h : ∀ {Y : Sheaf} (p : Hom Y X) (u : Hom Y A) (v : Hom Y B),
      call (call (f.comp p) u) v = call (call (g.comp p) u) v) : f = g := by
  refine Base.exp_ext (E := E) (A := A) (B := functions B C) ?_
  intro Y p u
  refine Base.exp_ext (E := E) (A := B) (B := C) ?_
  intro Z s v
  exact h (p.comp s) (u.comp s) v

private theorem regroup {Z W : Sheaf} (f : Hom Y Z) (p : Hom X Y) (t : Hom W X) :
    (f.comp p).comp t = f.comp (p.comp t) := rfl

theorem shift_pull (p : Hom X (Region U)) (u : Hom X V) (d : Hom X delta)
    (t : Hom Y X) :
    (Chart.shift p u d).comp t = Chart.shift (p.comp t) (u.comp t) (d.comp t) := rfl

theorem displaced_is_shift (C : Hom (Region U) Cube) : AlongShift C (displaced C) := by
  intro X p u d
  apply ext₂ (A := V) (B := V) (C := V)
  intro Y t v w
  rw [app_reindex, app_reindex, regroup, regroup, shift_pull]
  exact displaced_apply C (p.comp t) (u.comp t) v w (d.comp t)

theorem edge_unique (C : Hom (Region U) Cube) (N : Hom (Region U) Nearby) :
    AlongShift C N ↔ N = displaced C := by
  constructor
  · intro h
    apply ext₂ (A := V) (B := delta) (C := ΓSpace)
    intro Y p u d
    exact (h p u d).trans (displaced_is_shift C p u d).symm
  · rintro rfl
    exact displaced_is_shift C

#print axioms edge_unique
end
end ToposProof.Gravity.Jet
