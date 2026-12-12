import GR.WaveFamily

/-! The locus of flat fibres is determined functorially by the amplitude,
including under maps to nonreduced rings. -/
namespace GR.Wave
open SDG

variable {S T : Type} [CommRing S] [CommRing T]

theorem const_injective (I : Type) : Function.Injective (const I (S:=S)) := by
  intro s t h
  exact congrArg (fun F : Obs S I => F.val ⟨S, RingHom.id _⟩ (fun _ => 0)) h

theorem flat_iff (c s : S) (hc : c + c = 1) :
    (∀ a b i j, familyR c s a b i j = 0) ↔ s = 0 := by
  constructor
  · intro flatAll
    have hz := flatAll 2 0 2 0
    rw [(family_vacuum c s hc 0).2.2.2, neg_eq_zero] at hz
    exact const_injective (Fin 4) (hz.trans (map_zero _).symm)
  · intro hs
    rw [hs]
    exact flat c

theorem flat_after_baseChange_iff (f : S →+* T) (c s : S) (hc : c + c = 1) :
    (∀ a b i j, baseChange (Fin 4) f (familyR c s a b i j) = 0) ↔ f s = 0 := by
  have h : f c + f c = 1 := by rw [← map_add, hc, map_one]
  simp only [curvature_base]
  exact flat_iff _ _ h

end GR.Wave
