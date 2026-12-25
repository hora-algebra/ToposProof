import comparison.FamilyPlain

/-! The open set P × ℝ⁴ of parameters and spacetime coordinates, and the four
derivations of its ring of smooth functions in the spacetime directions. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Smooth Four
noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem total_open (P : Domain J) :
    IsOpen {z : J ⊕ K → ℝ | (fun j => z (.inl j)) ∈ P.carrier} :=
  P.isOpen.preimage (continuous_pi fun j => continuous_apply (Sum.inl j))

def total (P : Domain J) : Domain (J ⊕ K) := ⟨_, total_open P⟩

def at_ {P : Domain J} (p : Point P) (v : K → ℝ) : Point (total P) :=
  ⟨Sum.elim p.val v, p.property⟩

variable {P : Domain J}

/-- The derivative in the i-th spacetime coordinate, with parameters fixed. -/
def D (i : K) : Functions (total P) → Functions (total P) := diff (Sum.inr i)

theorem partialD_total : GR.Partial (D (P := P)) where
  add i := diff_partial.add (Sum.inr i)
  mul i := diff_partial.mul (Sum.inr i)
  comm i j := diff_partial.comm (Sum.inr i) (Sum.inr j)

abbrev half (P : Domain J) : Functions (total P) := GR.Synthetic.half (openSpace (total P))

abbrev gamma (g h : Matrix₂ (total P)) := GR.christoffel D g h (half P)
abbrev Ric (g h : Matrix₂ (total P)) := GR.ricci (GR.curvature D (gamma g h))

/-- The field equation in the ring of functions on P × ℝ⁴. -/
def FieldLaw (g h : Matrix₂ (total P)) (Λ κ : Functions (total P)) (s : Matrix₂ (total P)) : Prop :=
  GR.Field g h (Ric g h) s (half P) Λ κ

#print axioms partialD_total
end
end ToposProof.Gravity.Families
