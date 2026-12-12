import GR.Connector

/-!
# The local connector as a map of double paths

In a chart write a double path as x + d v + e w + de b. Its connector
is the vector b + Γ(v,w). The construction is natural in the stage.
-/
noncomputable section
namespace GR.Synthetic.Grid
open GR.Smooth TrivSqZeroExt Fan GR.PerfectPairing
open scoped DualNumber
variable {I : Type} [Fintype I] {U : Domain I} {A B : Stage}

abbrev GridPoint (U : Domain I) (A : Stage) := Pt U A.tangent.tangent

def base (z : GridPoint U A) : Pt U A := (center (openSpace U)).app z
def first (z : GridPoint U A) (i : I) : A.ring := (z.val i).fst.snd
def second (z : GridPoint U A) (i : I) : A.ring := (z.val i).snd.fst
def mixed (z : GridPoint U A) (i : I) : A.ring := (z.val i).snd.snd

def make (x : Pt U A) (v w t : I → A.ring) : GridPoint U A :=
  ⟨fun i => dualPair (dualPair (x.val i) (v i)) (dualPair (w i) (t i)),
    Stage.over (Stage.over x.property)⟩

theorem decompose (z : GridPoint U A) :
    make (base z) (first z) (second z) (mixed z) = z := rfl

theorem col_formula (z : GridPoint U A) :
    (col (openSpace U)).app z = liftPoint (base z) (second z) := by
  apply Subtype.ext
  funext i
  exact tangent_dp (reduceBase A) (z.val i)

theorem row_formula (z : GridPoint U A) :
    (row (openSpace U)).app z = liftPoint (base z) (first z) := rfl

def square {x : Pt U A} (v w : TangentAt (openSpace U) x) (t : I → A.ring) : Square v w where
  point := make x (coords x v) (coords x w) t
  horizontal := congrArg Subtype.val ((coords x).symm_apply_apply v)
  vertical := (col_formula _).trans (congrArg Subtype.val ((coords x).symm_apply_apply w))

theorem has_squares (U : Domain I) : HasSquares (openSpace U) :=
  fun _ v w => ⟨square v w 0⟩

theorem turn (z : GridPoint U A) :
    (flip (openSpace U)).app z = make (base z) (second z) (first z) (mixed z) :=
  Subtype.ext <| funext fun i => swap_apply (z.val i)

def read (x : Pt U A) : Functions U →+* A.ring := character (X:=openSpace U) x

def result (Γ : I → I → I → Functions U) (z : GridPoint U A) (a : I) : A.ring :=
  mixed z a + gram (fun i j => read (base z) (Γ a i j)) (first z) (second z)

theorem base_change (z : GridPoint U A) (φ : Arrow A B) :
    base ((openSpace U).map φ.tangent.tangent z) = (openSpace U).map φ (base z) :=
  ((center (openSpace U)).natural φ z).symm

theorem map_fields (z : GridPoint U A) (φ : Arrow A B) (i : I) :
    let t := (openSpace U).map φ.tangent.tangent z
    first t i = φ.hom (first z i) ∧ second t i = φ.hom (second z i) ∧
      mixed t i = φ.hom (mixed z i) := by
  have e : φ.tangent.tangent.hom (z.val i) =
      dualPair (dualPair (φ.hom ((z.val i).fst.fst)) (φ.hom (first z i)))
        (dualPair (φ.hom (second z i)) (φ.hom (mixed z i))) := by
    erw [tangent_dp φ.tangent,tangent_dp φ,tangent_dp φ]
    rfl
  dsimp only [first, second, mixed]
  rw [e]
  exact ⟨rfl,rfl,rfl⟩

theorem result_map (Γ : I → I → I → Functions U) (z : GridPoint U A) (φ : Arrow A B) (a : I) :
    result Γ ((openSpace U).map φ.tangent.tangent z) a = φ.hom (result Γ z a) := by
  unfold result
  rw [base_change]
  simp only [gram, (map_fields z φ _).1, (map_fields z φ _).2.1,
    (map_fields z φ _).2.2, map_add, map_sum, map_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (φ.hom (first z i) * φ.hom (second z j) * ·) ((Γ a i j).property _ _ φ (base z)).symm

def connect (Γ : I → I → I → Functions U) : Connector (openSpace U) where
  map := {
    app z := liftPoint (base z) (result Γ z)
    natural {A B} φ z := by
      apply Subtype.ext
      funext i
      refine (tangent_dp φ _).trans ?_
      apply TrivSqZeroExt.ext
      · exact congrArg (fun x => x.val i) (base_change z φ).symm
      · exact (result_map Γ z φ i).symm }
  covers _ := rfl

theorem symmetric {Γ : I → I → I → Functions U} (tf : TorsionFree Γ) :
    (connect Γ).Symmetric := by
  intro A z
  change liftPoint (base ((flip (openSpace U)).app z)) (result Γ ((flip (openSpace U)).app z)) =
    liftPoint (base z) (result Γ z)
  rw [turn]
  apply Subtype.ext
  funext i
  refine TrivSqZeroExt.ext rfl ?_
  exact congrArg (mixed z i + ·) (PerfectPairing.symmetric
    (fun j k => read (base z) (Γ i j k)) (fun j k => congrArg _ (tf i j k)) (second z) (first z))

end GR.Synthetic.Grid
