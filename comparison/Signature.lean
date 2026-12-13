import comparison.MetricEquiv
import comparison.FrameAlgebra
import comparison.Locality

/-! Read the frame clause of the spacetime metric predicate in an
arbitrary context, including its universal reconstruction law. -/
namespace ToposProof.Gravity.Lorentz
open GR.Synthetic GR.Synthetic.Formal Base Model Four Coordinates Koszul
noncomputable section
variable {X Y : Sheaf} {A : Stage}

abbrev formEnv (q : Hom X Form₂) := (environment X).cons (a := pairTy) q

def HasFrame (q : Hom X Form₂) : Prop :=
  Holds (eval Conditions.lorentz (formEnv q))

def Signature (g : Hom X Four.Matrix) : Prop :=
  Holds (eval Conditions.signature (matrixEnv g))

def pairSub : ToposProof.Sub (pairTy :: ctx) (mat :: sumTy :: ctx)
  | _, .z => Components.pair
  | _, .s v => .var (.s (.s v))

theorem signature_iff (g : Hom X Four.Matrix) :
    Signature g ↔ Perfect g ∧ HasFrame (form g) := by
  have same : Conditions.signature =
      .bin .conj Conditions.perfect (sub pairSub Conditions.lorentz) := rfl
  unfold Signature
  rw [same, and_eval, eval_sub]
  refine and_congr Iff.rfl ?_
  unfold HasFrame
  apply iff_of_eq
  apply congrArg Holds
  apply congrArg (eval Conditions.lorentz)
  apply Env.ext
  intro a v
  repeat' first | rfl | cases ‹Var _ _›

abbrev frameEnv (q : Hom X Form₂) (e : K → Hom X V) :=
  (formEnv q).cons (a := vec) (e 0) |>.cons (a := vec) (e 1)
    |>.cons (a := vec) (e 2) |>.cons (a := vec) (e 3)

def Valid (q : Hom X Form₂) (e : K → Hom X V) : Prop :=
  Holds (eval Conditions.frame (frameEnv q e))

theorem binders : Conditions.lorentz =
    .bind .ex (.bind .ex (.bind .ex (.bind .ex Conditions.frame))) := rfl

theorem form_pull (g : Hom X Four.Matrix) (s : Hom Y X) :
    (form g).comp s = form (g.comp s) := by
  change E.comp s (form g) = _
  unfold form
  rw [reindex, matrix_pull]

def components (v : Hom X V) (x : X.space.obj A) : K → R.obj A :=
  fun k => (read v k).app x

theorem form_gram (g : Hom X Four.Matrix) (v w : Hom X V) (x : X.space.obj A) :
    (apply₂ (form g) v w).app x =
      GR.PerfectPairing.gram (entries g x) (components v x) (components w x) := by
  simp only [apply₂, form_apply, mul_apply, GR.PerfectPairing.gram, components,
    entries, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def eta (X : Sheaf) (i k : K) : Hom X line :=
  if i = k then
    if i = 0 then negate.comp (unit.comp (E.bang X)) else unit.comp (E.bang X)
  else zero.comp (E.bang X)

theorem eta_apply (i k : K) (x : X.space.obj A) :
    (eta X i k).app x = if i = k then sign (R.obj A) i else 0 := by
  unfold eta sign
  split_ifs <;> rfl

def Products (q : Hom X Form₂) (e : K → Hom X V) : Prop :=
  ∀ i k : K, apply₂ q (e i) (e k) = eta X i k

def Expand (q : Hom X Form₂) (e : K → Hom X V) : Prop :=
  ∀ {Y : Sheaf} (s : Hom Y X) (v : Hom Y V) (i : K) (A : Stage) (x : Y.space.obj A),
    let b := fun k : K => (apply₂ (q.comp s) ((e k).comp s) v).app x
    let c := fun k : K => (read ((e k).comp s) i).app x
    (read v i).app x = (-b 0 * c 0 + b 1 * c 1) + (b 2 * c 2 + b 3 * c 3)

theorem four {P : K → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, ?_⟩
  rintro ⟨a,b,c,d⟩ i
  fin_cases i <;> assumption

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem valid_iff (q : Hom X Form₂) (e : K → Hom X V) :
    Valid q e ↔ Products q e ∧ Expand q e := by
  unfold Valid Conditions.frame
  rw [and_eval]
  refine and_congr ?_ ?_
  · simp only [and_eval, eq_eval, Products, four, and_assoc]
    rfl
  · rw [all_at]
    simp only [all_labels, eq_eval]
    unfold Expand
    constructor
    · intro h Y s v i A x
      exact congrArg (fun m : Hom Y line => m.app x) (h s v i)
    · intro h Y s v i
      exact Morph.ext (h s v i)

abbrev values (e : K → Hom X V) (x : X.space.obj A) : Array (R.obj A) :=
  fun i => components (e i) x

theorem products_iff (g : Hom X Four.Matrix) (e : K → Hom X V) :
    Products (form g) e ↔ ∀ A (x : X.space.obj A), Frame (entries g x) (values e x) := by
  constructor
  · intro h A x i k
    have eq := congrArg (fun m : Hom X line => m.app x) (h i k)
    exact (form_gram g (e i) (e k) x).symm.trans (eq.trans (eta_apply i k x))
  · intro h i k
    apply Morph.ext
    intro A x
    exact (form_gram g (e i) (e k) x).trans ((h A x i k).trans (eta_apply i k x).symm)

theorem expands (g : Hom X Four.Matrix) (e : K → Hom X V)
    (h : ∀ A (x : X.space.obj A), Frame (entries g x) (values e x)) :
    Expand (form g) e := by
  intro Y s v i A x
  have k : Frame (entries (g.comp s) x) (values (fun j => (e j).comp s) x) := h A (s.app x)
  have r := reconstruction k (components v x) i
  rw [Fin.sum_univ_four] at r
  dsimp only
  rw [form_pull, form_gram, form_gram, form_gram, form_gram, ← add_assoc]
  simp only [sign, show (1 : K) ≠ 0 by decide, show (2 : K) ≠ 0 by decide,
    show (3 : K) ≠ 0 by decide, ↓reduceIte, neg_one_mul, one_mul] at r
  exact r

theorem at_stages (g : Hom X Four.Matrix) (e : K → Hom X V) :
    Valid (form g) e ↔ ∀ A (x : X.space.obj A), Frame (entries g x) (values e x) := by
  rw [valid_iff, products_iff]
  exact ⟨And.left, fun h => ⟨h, expands g e h⟩⟩

#print axioms signature_iff
#print axioms at_stages
end
end ToposProof.Gravity.Lorentz
