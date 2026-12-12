import GR.Infinitesimal
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Exact scope of the affine model

A natural observable is determined by its value at the tuple of variables
in the free algebra. This holds over arbitrary commutative bases, even those
having nilpotents or only finitely many elements. It identifies the synthetic
derivatives with the formal partial derivatives on the polynomial algebra.
-/

namespace GR.SDG
open MvPolynomial

noncomputable section

variable {S I : Type} [CommRing S]

def realize (S I : Type) [CommRing S] : MvPolynomial I S →+* Obs S I :=
  eval₂Hom (const I) (coord S)

theorem realize_C (s : S) :
    realize S I (C s) = const I s := eval₂Hom_C _ _ _

theorem realize_X (i : I) :
    realize S I (X i) = coord S i := eval₂Hom_X' _ _ _

theorem realize_val (p : MvPolynomial I S) (A : Stage S) (x : I → A) :
    (realize S I p).val A x = eval₂Hom A.base x p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [realize_C, eval₂Hom_C]; rfl
  | add p q hp hq =>
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | mul_X p i hp =>
    rw [map_mul, realize_X, map_mul, eval₂Hom_X']
    exact congrArg (· * x i) hp

abbrev freeStage (S I : Type) [CommRing S] : Stage S :=
  ⟨MvPolynomial I S, C⟩

def yoneda (S I : Type) [CommRing S] : Obs S I ≃+* MvPolynomial I S where
  toFun F := F.val (freeStage S I) X
  invFun := realize S I
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  left_inv F := by
    refine Subtype.ext <| funext fun A => funext fun x => ?_
    rw [realize_val]
    have hn := F.property (freeStage S I) A (eval₂Hom A.base x)
      (fun s => eval₂Hom_C A.base x s) X
    have he : eval₂Hom A.base x ∘ X = x := funext fun i => eval₂Hom_X' _ _ i
    rw [he] at hn
    exact hn
  right_inv p := by
    change (realize S I p).val (freeStage S I) X = p
    rw [realize_val]
    have h : eval₂Hom (C : S →+* MvPolynomial I S) X = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun s => eval₂Hom_C _ _ s) (fun i => eval₂Hom_X' _ _ i)
    exact DFunLike.congr_fun h p

theorem deriv_realize [DecidableEq I] (p : MvPolynomial I S) (i : I) :
    deriv i (realize S I p) = realize S I (pderiv i p) := by
  have d := partial_deriv (S:=S) (I:=I)
  induction p using MvPolynomial.induction_on with
  | C a => rw [realize_C, deriv_const, pderiv_C, map_zero]
  | add p q hp hq => rw [map_add, d.add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, realize_X, d.mul, hp, deriv_coord, pderiv_mul, map_add, map_mul,
      map_mul, realize_X]
    by_cases h : i = j
    · subst j; rw [pderiv_X_self, map_one, ite_eq_left rfl]
    · rw [pderiv_X_of_ne (Ne.symm h), map_zero, ite_eq_right h]

theorem yoneda_deriv [DecidableEq I] (F : Obs S I) (i : I) :
    yoneda S I (deriv i F) = pderiv i (yoneda S I F) := by
  have e : ∀ p, yoneda S I (realize S I p) = p := (yoneda S I).apply_symm_apply
  have h : realize S I (yoneda S I F) = F := (yoneda S I).symm_apply_apply F
  exact (congrArg (yoneda S I) ((congrArg (deriv i) h.symm).trans
    (deriv_realize _ i))).trans (e _)

end
end GR.SDG
