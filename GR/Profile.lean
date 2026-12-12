import GR.NaturalScalar

/-! A variable profile depends on u,x,y. This condition is imposed by
substitution so that it makes sense even in positive characteristic.
A vanishing v-derivative alone would be weaker. -/
namespace GR.Wave
open SDG

variable {S T : Type} [CommRing S] [CommRing T]

def axis (i : Fin 3) : Fin 4 := if i = 0 then 0 else if i = 1 then 2 else 3

def liftH (P : Obs S (Fin 3)) : Obs S (Fin 4) :=
  substMap (fun a => coord S (axis a)) P

theorem liftH_v (P : Obs S (Fin 3)) : deriv 1 (liftH P) = 0 := by
  simp [liftH, chain_rule, jacobian, Fin.sum_univ_three, axis, deriv_coord]

def zoom (p : Fin 4 → S) (t : S) (a : Fin 3) : Obs S (Fin 3) :=
  if a = 0 then const _ (p 0) + const _ t * (coord S 0 - const _ (p 0)) else coord S a

def deform (P : Obs S (Fin 3)) (p : Fin 4 → S) (t : S) : Obs S (Fin 3) :=
  const _ (t^2) * substMap (zoom p t) P

theorem deform_zero (P : Obs S (Fin 3)) (p : Fin 4 → S) : deform P p 0 = 0 := by
  simp [deform]

theorem deform_one (P : Obs S (Fin 3)) (p : Fin 4 → S) : deform P p 1 = P := by
  have e : zoom p 1 = coord S := by
    funext a
    unfold zoom
    split
    · subst a
      simp
    · rfl
  simp [deform, e, subst_id]

theorem base_subst {I J : Type} (f : S →+* T) (G : J → Obs S I) (P : Obs S J) :
    baseChange I f (substMap G P) =
      substMap (fun j => baseChange I f (G j)) (baseChange J f P) := rfl

theorem deform_base (f : S →+* T) (P : Obs S (Fin 3)) (p : Fin 4 → S) (t : S) :
    baseChange (Fin 3) f (deform P p t) =
      deform (baseChange (Fin 3) f P) (f ∘ p) (f t) := by
  have e : (fun a => baseChange (Fin 3) f (zoom p t a)) = zoom (f ∘ p) (f t) := by
    funext a
    unfold zoom
    split <;> simp [baseChange_const, baseChange_coord]
  simp only [deform, map_mul, baseChange_const, map_pow, base_subst, e]

theorem lift_deform (P : Obs S (Fin 3)) (p : Fin 4 → S) (u : Sˣ) :
    liftH (deform P p (u:S)) = const _ ((u:S)^2) * substMap (boost u p) (liftH P) := by
  have e : (fun j => substMap (fun a => coord S (axis a)) (zoom p (u:S) j)) =
      fun j => substMap (boost u p) (coord S (axis j)) := by
    funext j
    fin_cases j <;> simp [boost, zoom, subst_coord, axis, boostWeight]
    rfl
  unfold liftH deform
  rw [map_mul, subst_comp, subst_comp, e]
  rfl

theorem boost_profile (P : Obs S (Fin 3)) (p : Fin 4 → S) (u : Sˣ) :
    pull (substMap (boost u p)) (jacobian (boost u p)) (g (liftH P)) =
      g (liftH (deform P p (u:S))) := by
  funext i j
  rw [lift_deform]
  simp only [pull, boost_jacobian, ite_mul, mul_ite, zero_mul, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  fin_cases i <;> fin_cases j <;> simp [g, boostWeight, pow_two]
  all_goals rw [← map_mul]; simp

/-- Base change and pointed isometries are the only naturality conditions. -/
structure ProfileScalar (R : Type) [CommRing R] where
  value {S : Type} [CommRing S] (i : R →+* S) (P : Obs S (Fin 3)) (x : Fin 4 → S) : S
  natural {S T : Type} [CommRing S] [CommRing T] (i : R →+* S) (f : S →+* T)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) :
    f (value i P x) = value (f.comp i) (baseChange (Fin 3) f P) (f ∘ x)
  isometry {S : Type} [CommRing S] (i : R →+* S) (P Q : Obs S (Fin 3)) (x : Fin 4 → S)
    (G H : Fin 4 → Obs S (Fin 4))
    (hg : ∀ j, substMap G (H j) = coord S j)
    (hh : ∀ j, substMap H (G j) = coord S j)
    (iso : pull (substMap G) (jacobian G) (g (liftH P)) = g (liftH Q)) :
      value i Q x = value i P (fun j => evalAt x (G j))

variable {R : Type} [CommRing R]

theorem ProfileScalar.boost_invariant (F : ProfileScalar R)
    (i : R →+* S) (P : Obs S (Fin 3)) (x : Fin 4 → S) (u : Sˣ) :
    F.value i (deform P x (u:S)) x = F.value i P x := by
  rw [F.isometry i _ _ x _ _ (boost_inverse u x)
    (by simpa only [inv_inv] using boost_inverse u⁻¹ x) (boost_profile P x u)]
  exact congrArg (F.value i P) <| funext fun j => boost_fixed u x (coord S j)

end GR.Wave
