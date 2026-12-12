import Mathlib.Algebra.Polynomial.Laurent

/-! A unit-square-invariant scalar natural over all base rings is constant.
The argument extends an equality across the origin before specializing there.
It does not require the original ring to be reduced or to have many units. -/
namespace GR.Wave
open Polynomial

theorem scaling_constant {S : Type} [CommRing S] (s : S)
    (F : ∀ (T : Type) [CommRing T], (S →+* T) → T → T)
    (nat : ∀ {T U : Type} [CommRing T] [CommRing U] (i : S →+* T)
      (f : T →+* U) (a : T), f (F T i a) = F U (f.comp i) (f a))
    (inv : ∀ {T : Type} [CommRing T] (i : S →+* T) (a : T) (u : Tˣ),
      F T i ((u : T)^2 * a) = F T i a) :
    F S (RingHom.id S) s = F S (RingHom.id S) 0 := by
  have unitX : IsUnit (toLaurent (X : S[X])) := by
    rw [toLaurent_X]
    exact LaurentPolynomial.isUnit_T 1
  obtain ⟨u, hu⟩ := unitX
  have pol : F S[X] C (X^2 * C s) = F S[X] C (C s) := by
    apply toLaurent_injective
    rw [nat, nat, map_mul, map_pow, ← hu]
    exact inv _ _ u
  have spec := congrArg (evalRingHom (0 : S)) pol
  have e : (evalRingHom (0 : S)).comp C = RingHom.id S := by
    ext a
    simp
  rw [nat, nat, e] at spec
  simpa using spec.symm

end GR.Wave
