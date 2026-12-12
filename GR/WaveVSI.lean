import GR.WaveJet
import GR.WaveFamily

/-! All complete metric contractions of nonempty products of covariant
derivatives of the curvature vanish. -/

namespace GR.Wave

variable {A : Type*} [CommRing A] (d : Fin 4 → A → A) (H half : A)

/-- The k-fold covariant derivative of the fully lowered curvature.
The connection in 'next' is the explicit Christoffel formula of 'connection'. -/
def jetR : (k : ℕ) → (Fin (4+k) → Fin 4) → A
  | 0 => lower d H half
  | k + 1 => next d H half (jetR k)

theorem support_jets (D : Partial d) (v : d 1 H = 0) (e : half + half = 1) (k : ℕ) :
    Supported (jetR d H half k) ∧ ∀ z, d 1 (jetR d H half k z) = 0 := by
  induction k with
  | zero => exact ⟨lower_support d H half D v e, lower_parallel_v d H half D v e⟩
  | succ k ih =>
    exact next_supported d H half D v e (jetR d H half k) ih.1 ih.2

theorem vanishing_jets (D : Partial d) (v : d 1 H = 0) (e : half + half = 1)
    {n p : ℕ} (hn : 0 < n) (k : Fin n → ℕ)
    (σ : (Fin p × Bool) ≃ (Σ i : Fin n, Fin (4+k i))) :
    completeJets H k (fun i => jetR d H half (k i)) σ = 0 :=
  completeJets_zero H k _ (fun i => (support_jets d H half D v e (k i)).1) hn σ

open SDG

/-- Even over a nonreduced base, all contractions in this class vanish
identically along the entire family, regardless of the amplitude. -/
theorem family_vanishing {S : Type} [CommRing S] (c s : S) (hc : c + c = 1)
    {n p : ℕ} (hn : 0 < n) (k : Fin n → ℕ)
    (σ : (Fin p × Bool) ≃ (Σ i : Fin n, Fin (4+k i))) :
    completeJets (family s) k
      (fun i => jetR deriv (family s) (const (Fin 4) c) (k i)) σ = 0 := by
  have D := partial_deriv (S:=S) (I:=Fin 4)
  have v : deriv 1 (family s) = 0 := by
    simp [family, profile, D.mul, D.sub, deriv_const, deriv_coord]
  exact vanishing_jets _ _ _ D v (by rw [← map_add, hc, map_one]) hn k σ

end GR.Wave
