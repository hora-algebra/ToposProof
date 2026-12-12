import GR.Boost
import GR.Scaling
import GR.Point
import GR.Moduli

/-! Natural scalars on pointed waves.
No assumption on the order of the supposed scalar or on its expression
in terms of the metric is needed. Naturality includes nonreduced rings. -/
namespace GR.Wave
open SDG

/-- The restriction of a scalar observable to the family of pointed waves.
Change of coefficients is arbitrary. Isometries are polynomial automorphisms
carrying the marked point to the marked point. -/
structure NaturalScalar (R : Type) [CommRing R] where
  value {S : Type} [CommRing S] (i : R →+* S) (s : S) (x : Fin 4 → S) : S
  natural {S T : Type} [CommRing S] [CommRing T] (i : R →+* S) (f : S →+* T)
    (s : S) (x : Fin 4 → S) : f (value i s x) = value (f.comp i) (f s) (f ∘ x)
  isometry {S : Type} [CommRing S] (i : R →+* S) (s t : S) (x : Fin 4 → S)
    (G H : Fin 4 → Obs S (Fin 4))
    (hg : ∀ j, substMap G (H j) = coord S j)
    (hh : ∀ j, substMap H (G j) = coord S j)
    (iso : pull (substMap G) (jacobian G) (g (family s)) = g (family t)) :
      value i t x = value i s (fun j => evalAt x (G j))

variable {R S : Type} [CommRing R] [CommRing S]

theorem NaturalScalar.boost_invariant (F : NaturalScalar R)
    (i : R →+* S) (s : S) (x : Fin 4 → S) (u : Sˣ) :
    F.value i ((u:S)^2 * s) x = F.value i s x := by
  obtain ⟨G,H,hg,hh,iso,fixed⟩ := boost_exists s u x
  rw [F.isometry i _ _ x G H hg hh iso]
  exact congrArg (F.value i s) <| funext fun j => fixed (coord S j)

theorem NaturalScalar.at_flat (F : NaturalScalar R)
    (i : R →+* S) (s : S) (x : Fin 4 → S) :
    F.value i s x = F.value i 0 x := by
  let P := fun (T : Type) [CommRing T] (q : S →+* T) (a : T) =>
    F.value (q.comp i) a (q ∘ x)
  have h := scaling_constant s P
    (fun q f a => F.natural (q.comp i) f a (q ∘ x))
    (fun q a u => F.boost_invariant (q.comp i) a (q ∘ x) u)
  exact h

def shift (x : Fin 4 → S) (a : Fin 4) : Obs S (Fin 4) :=
  coord S a + const _ (x a)

theorem shift_inverse (x : Fin 4 → S) (a : Fin 4) :
    substMap (shift x) (shift (-x) a) = coord S a := by
  rw [shift, map_add, subst_coord]
  change coord S a + const _ (x a) + const _ (-(x a)) = _
  rw [map_neg, add_neg_cancel_right]

theorem shift_flat (x : Fin 4 → S) :
    pull (substMap (shift x)) (jacobian (shift x)) (g (family 0)) = g (family 0) := by
  have J (a i : Fin 4) : jacobian (shift x) a i = if i = a then 1 else 0 := by
    rw [jacobian, shift, partial_deriv.add, deriv_const, add_zero, deriv_coord]
  funext i j
  simp [pull, J, ite_mul, mul_ite, family, g]
  split_ifs <;> simp

/-- Every scalar on the pointed family is the pullback of a base scalar. -/
theorem NaturalScalar.constant (F : NaturalScalar R)
    (i : R →+* S) (s : S) (x : Fin 4 → S) :
    F.value i s x = i (F.value (RingHom.id R) 0 0) := by
  have rev : ∀ j, substMap (shift (-x)) (shift x j) = coord S j := by
    simpa only [neg_neg] using shift_inverse (-x)
  have trans := F.isometry i 0 0 0 _ _ (shift_inverse x) rev (shift_flat x)
  have p : (fun j => evalAt 0 (shift x j)) = x := by
    funext j
    change (0 : S) + x j = x j
    exact zero_add _
  rw [p] at trans
  rw [F.at_flat, ← trans, F.natural, map_zero]
  have eq : i ∘ (0 : Fin 4 → R) = 0 := funext fun _ => map_zero i
  rw [eq]
  rfl

/-- Classification of natural scalar rules, including existence. -/
def NaturalScalar.ofBase (r : R) : NaturalScalar R where
  value i _ _ := i r
  natural _ _ _ _ := rfl
  isometry _ _ _ _ _ _ _ _ _ := rfl

theorem NaturalScalar.unique_base (F : NaturalScalar R) :
    ∃! r : R, ∀ (T : Type) [CommRing T] (i : R →+* T) (s : T) (x : Fin 4 → T),
      F.value i s x = i r := by
  refine ⟨F.value (RingHom.id R) 0 0, fun _ _ i s x => F.constant i s x, ?_⟩
  intro r hr
  exact (hr R (RingHom.id R) 0 0).symm

end GR.Wave
