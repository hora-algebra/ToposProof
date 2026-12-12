import GR.Amplitude

/-! Pointed boosts along the two null coordinates. -/

namespace GR.Wave
open SDG

variable {S : Type} [CommRing S]

def boostWeight (u : Sˣ) (i : Fin 4) : Sˣ :=
  if i = 0 then u else if i = 1 then u⁻¹ else 1

private theorem weight_inverse (u : Sˣ) (i : Fin 4) :
    boostWeight u⁻¹ i = (boostWeight u i)⁻¹ := by
  unfold boostWeight
  split_ifs <;> simp

def boost (u : Sˣ) (p : Fin 4 → S) (i : Fin 4) : Obs S (Fin 4) :=
  const _ (p i) + const _ (boostWeight u i : S) * (coord S i - const _ (p i))

private theorem fix_const (G : Fin 4 → Obs S (Fin 4)) (s : S) :
    substMap G (const _ s) = const _ s := rfl

theorem boost_inverse (u : Sˣ) (p : Fin 4 → S) (i : Fin 4) :
    substMap (boost u p) (boost u⁻¹ p i) = coord S i := by
  rw [boost, map_add, map_mul, map_sub, subst_coord, fix_const, fix_const, boost,
    weight_inverse, add_sub_cancel_left, ← mul_assoc, ← map_mul, Units.inv_mul,
    map_one, one_mul, add_sub_cancel]

theorem boost_jacobian (u : Sˣ) (p : Fin 4 → S) (a i : Fin 4) :
    jacobian (boost u p) a i = if i = a then const _ (boostWeight u a : S) else 0 := by
  have d := partial_deriv (S:=S) (I:=Fin 4)
  rw [jacobian, boost, d.add, deriv_const, d.mul, d.sub, deriv_const, deriv_const, deriv_coord]
  split <;> simp

theorem boost_pull_entry (u : Sˣ) (p : Fin 4 → S) (s : S) (i j : Fin 4) :
    pull (substMap (boost u p)) (jacobian (boost u p)) (g (family s)) i j =
      const _ ((boostWeight u i : S) * (boostWeight u j : S)) * g (family s) i j := by
  have fixed : substMap (boost u p) (g (family s) i j) = g (family s) i j := by
    unfold g
    split_ifs
    · rw [family, profile, map_mul, fix_const, map_sub, map_mul, map_mul, subst_coord,
        subst_coord]
      simp [boost, boostWeight]
    · exact map_one _
    · exact map_zero _
  simp [pull, boost_jacobian, ite_mul, mul_ite, fixed]

theorem boost_pull (u : Sˣ) (p : Fin 4 → S) (s : S) :
    pull (substMap (boost u p)) (jacobian (boost u p)) (g (family s)) =
      g (family ((u:S)^2 * s)) := by
  funext i j
  rw [boost_pull_entry]
  fin_cases i <;> fin_cases j <;> simp [g, boostWeight, family, pow_two, mul_assoc]

theorem boost_fixed (u : Sˣ) (p : Fin 4 → S) (F : Obs S (Fin 4)) :
    ev (S:=S) ⟨S, RingHom.id _⟩ p (substMap (boost u p) F) =
    ev (S:=S) ⟨S, RingHom.id _⟩ p F := by
  let A : Stage S := ⟨S, RingHom.id _⟩
  refine congrArg (F.val A) ?_
  funext i
  change p i + (boostWeight u i : S) * (p i - p i) = p i
  simp

theorem boost_exists (s : S) (u : Sˣ) (p : Fin 4 → S) :
    ∃ G H : Fin 4 → Obs S (Fin 4),
      (∀ i, substMap G (H i) = coord S i) ∧
      (∀ i, substMap H (G i) = coord S i) ∧
      pull (substMap G) (jacobian G) (g (family s)) = g (family ((u:S)^2 * s)) ∧
      (∀ F : Obs S (Fin 4), ev (S:=S) ⟨S, RingHom.id _⟩ p (substMap G F) =
        ev (S:=S) ⟨S, RingHom.id _⟩ p F) := by
  refine ⟨boost u p, boost u⁻¹ p, boost_inverse u p, ?_, boost_pull u p s, boost_fixed u p⟩
  simpa only [inv_inv] using boost_inverse u⁻¹ p

end GR.Wave
