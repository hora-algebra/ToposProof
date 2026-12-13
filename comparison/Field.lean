import comparison.Packet
import GR.SheafEinstein

/-! The internal residual is a function on the sheaf of pairs of paths with a
common origin. Its vanishing tests every generalized pair, including those
that admit a representative in a chart only after restriction. -/
namespace ToposProof.Gravity.Equation
open GR.Synthetic GR.Synthetic.Formal Base Model Koszul
noncomputable section

variable {I : Sheaf}

def values (r g z l c s : Hom I line) : (model I).Env parameters E.one :=
  (ops I).cons (a := test) (named r)
  |>.cons (a := test) (named g)
  |>.cons (a := test) (named z)
  |>.cons (a := test) (named l)
  |>.cons (a := test) (named c)
  |>.cons (a := test) (named s)

abbrev Zero (r g z l c s : Hom I line) :=
  Holds (eval zeroLaw (values r g z l c s))

abbrev AtEach (r g z l c s : Hom I line) :=
  Holds (eval pointLaw (values r g z l c s))

theorem zero_iff (r g z l c s : Hom I line) : Zero r g z l c s ↔ AtEach r g z l c s := by
  have allSix : Law I (.bind (.all (a := test)) (.bind (.all (a := test))
      (.bind (.all (a := test)) (.bind (.all (a := test))
      (.bind (.all (a := test)) (.bind (.all (a := test)) (.bin .conj
        (.bin .imp zeroLaw pointLaw) (.bin .imp pointLaw zeroLaw)))))))) := certified I
  have atR := all_here allSix (named r)
  have atG := all_here atR (named g)
  have atZ := all_here atG (named z)
  have atL := all_here atZ (named l)
  have atC := all_here atL (named c)
  have inst := all_here atC (named s)
  have both := (hold_meet _ _).mp inst
  exact ⟨imply_mp both.1, imply_mp both.2⟩

theorem atEach_iff (r g z l c s : Hom I line) :
    AtEach r g z l c s ↔ ∀ (A : Stage) (p : I.space.obj A),
      r.app p + (l.app p - constants A (A.scalar (1/2)) * z.app p) * g.app p =
        c.app p * s.app p := by
  simp only [sub_eq_add_neg]
  constructor
  · intro h A p
    have eqn := all_at.mp h (E.bang I) (E.ident I)
    exact congrArg (fun f : Hom I line => f.app p) ((hold_equal _ _).mp eqn)
  · intro h
    apply all_at.mpr
    intro X a p
    apply (hold_equal _ _).mpr
    apply Morph.ext
    intro A x
    exact h A (p.app x)

section
variable {X : Space.{0}}

abbrev pairs (X : Space.{0}) : Sheaf :=
  ⟨based (complete X) Bool, based_sheaf (complete_sheaf X) Bool⟩

def atBase (f : FunctionOn X) : Hom (pairs X) line where
  app p := f.app p.base
  natural a p := f.natural a p.base

def OnPairs (r g : Pairing X) (z l c : FunctionOn X) (s : Pairing X) : Prop :=
  Zero (I := pairs X) r.val g.val (atBase z) (atBase l) (atBase c) s.val

theorem onPairs_iff (r g : Pairing X) (z l c : FunctionOn X) (s : Pairing X) :
    OnPairs r g z l c s ↔ Formal.Balance r g s (Formal.shift l z) c := by
  unfold OnPairs
  rw [zero_iff, atEach_iff]
  rfl

def EinsteinLaw (G : MetricField X) (l c : FunctionOn X) (s : Pairing X) : Prop :=
  ∃ d : Geometry G, OnPairs d.ricci G.val d.scalar l c s

theorem einstein_iff (G : MetricField X) (l c : FunctionOn X) (s : Pairing X) :
    EinsteinLaw G l c s ↔ Formal.Einstein G l c s :=
  exists_congr fun _ => onPairs_iff _ _ _ _ _ _

end

#print axioms zero_iff
#print axioms atEach_iff
#print axioms onPairs_iff
#print axioms einstein_iff
end
end ToposProof.Gravity.Equation
