import gravity.Labels
import gravity.FourSyntax

/-! The four coordinate labels are locally exhaustive, with a global
Kronecker matrix. Read the premise from the actual checked implication. -/
namespace ToposProof.Gravity.Four
open GR.Synthetic GR.Synthetic.Formal Base Model Labels
noncomputable section

abbrev K := Fin 4
abbrev I := index K
abbrev V := Power K line
abbrev Matrix := Power K V
abbrev j := Ty.atom 1
abbrev mat := Ty.arr j (.arr j Koszul.r)

def kronecker (A : Stage) (i k : K) : R.obj A := if i = k then 1 else 0

theorem kronecker_map {A B : Stage} (φ : Arrow A B) (i k : K) :
    R.map φ (kronecker A i k) = kronecker B i k := by
  change subst φ _ = _
  unfold kronecker
  split <;> simp

def column (A : Stage) (i : K) : V.space.obj A :=
  assemble (Y := line) (kronecker A i)

def basis : Hom terminal Matrix where
  app {A} _ := assemble (Y := V) (column A)
  natural {A B} φ _ := by
    rw [assemble_map]
    apply congrArg (assemble (Y := V))
    funext i
    unfold column
    rw [assemble_map]
    exact congrArg (assemble (Y := line)) (funext (kronecker_map φ i))

theorem basis_entry {A : Stage} (x : terminal.space.obj A) (i k : K) :
    coords (coords (basis.app x) i) k = kronecker A i k := by
  change coords (coords (assemble (Y := V) (column A)) i) k = _
  rw [coords_assemble, column, coords_assemble]

theorem join_here {X : Sheaf} {A : Stage} (p q : E.Pred X) (x : X.space.obj A)
    (h : Forces p x ∨ Forces q x) : Forces (Base.join p q) x := by
  unfold Forces
  rw [meaning_join]
  exact from_here _ _ h

def atLabel {X : Sheaf} (x : Hom X I) (i : K) : E.Pred X :=
  equal (E := E) (X := X) (A := I) x (E.comp (E.bang X) (Labels.named i))

theorem exhaustive {X : Sheaf} (x : Hom X I) :
    Holds (Base.join (Base.join (atLabel x 0) (atLabel x 1))
      (Base.join (atLabel x 2) (atLabel x 3))) := by
  apply (holds_iff _).mpr
  intro A z
  let p := Base.join (Base.join (atLabel x 0) (atLabel x 1))
    (Base.join (atLabel x 2) (atLabel x 3))
  apply closed p z
  apply (locally_constant (x.app z)).mono
  rintro B φ ⟨⟨i⟩, hi⟩
  have h : Forces (atLabel x i) (X.space.map φ z) := by
    apply (forces_equal _ _ _).mpr
    exact (x.natural φ z).symm.trans hi.symm
  apply join_here
  fin_cases i
  · left
    exact join_here _ _ _ (Or.inl h)
  · left
    exact join_here _ _ _ (Or.inr h)
  · right
    exact join_here _ _ _ (Or.inl h)
  · right
    exact join_here _ _ _ (Or.inr h)

theorem valid : Koszul.Law I finite := by
  apply exists_here (M := Koszul.model I) (a := j) (Labels.named (0 : K))
  apply exists_here (a := j) (Labels.named (1 : K))
  apply exists_here (a := j) (Labels.named (2 : K))
  apply exists_here (a := j) (Labels.named (3 : K))
  apply exists_here (a := mat) basis
  apply (hold_meet _ _).mpr
  constructor
  · apply all_at.mpr
    intro X s x
    exact exhaustive x
  · simp only [eval, interpBinary, hold_meet, hold_equal]
    exact ⟨Morph.ext (fun _ x => basis_entry x 0 0),
      Morph.ext (fun _ x => basis_entry x 0 1),
      Morph.ext (fun _ x => basis_entry x 0 2),
      Morph.ext (fun _ x => basis_entry x 0 3),
      Morph.ext (fun _ x => basis_entry x 1 0),
      Morph.ext (fun _ x => basis_entry x 1 1),
      Morph.ext (fun _ x => basis_entry x 1 2),
      Morph.ext (fun _ x => basis_entry x 1 3),
      Morph.ext (fun _ x => basis_entry x 2 0),
      Morph.ext (fun _ x => basis_entry x 2 1),
      Morph.ext (fun _ x => basis_entry x 2 2),
      Morph.ext (fun _ x => basis_entry x 2 3),
      Morph.ext (fun _ x => basis_entry x 3 0),
      Morph.ext (fun _ x => basis_entry x 3 1),
      Morph.ext (fun _ x => basis_entry x 3 2),
      Morph.ext (fun _ x => basis_entry x 3 3)⟩

theorem realize {p : Form Koszul.ctx} (h : Koszul.Law I (.bin .imp finite p)) :
    Koszul.Law I p :=
  imply_mp h valid

theorem system (h : Koszul.Law I (.bin .imp finite hasSystem)) : Koszul.Law I hasSystem :=
  realize h

#print axioms valid
#print axioms system
end
end ToposProof.Gravity.Four
