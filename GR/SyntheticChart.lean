import GR.Infinitesimal
import GR.Covariance
import GR.Geodesic

/-!
# From natural maps to chart and curve data

The chain rule is a consequence of the square-zero Taylor formula.
For an invertible change of variables, its inverse supplies the inverse
Jacobian. A one-parameter natural map supplies a parametrized curve.
-/

namespace GR.SDG
open TrivSqZeroExt
open scoped DualNumber

variable {S : Type} [CommRing S] {I J : Type}

def ev (A : Stage S) (x : I → A) : Obs S I →+* A where
  toFun F := F.val A x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def substMap (G : J → Obs S I) : Obs S J →+* Obs S I where
  toFun F := by
    refine ⟨fun A x => F.val A (fun j => (G j).val A x), ?_⟩
    intro A B f hf x
    refine (F.property A B f hf _).trans ?_
    exact congrArg (F.val B) <| funext fun j => (G j).property A B f hf x
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem subst_coord (G : J → Obs S I) (j : J) :
    substMap G (coord S j) = G j := rfl

theorem subst_comp {K : Type} (G : J → Obs S I) (H : K → Obs S J) (F : Obs S K) :
    substMap G (substMap H F) = substMap (fun k => substMap G (H k)) F := rfl

variable [DecidableEq J]

private def step (A : Stage S) (x v : J → A) (s : Finset J) : J → A.dual :=
  fun j => (x j, if j ∈ s then v j else 0)

private theorem step_insert (A : Stage S) (x v : J → A) (s : Finset J) (j : J) (hj : j ∉ s) :
    step A x v (insert j s) = fun k =>
      step A x v s k + if j = k then (inr (v j) : A[ε]) else 0 := by
  funext k
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl]
    apply TrivSqZeroExt.ext
    · rw [fst_add, fst_inr, add_zero]
      rfl
    · rw [snd_add, snd_inr]
      change (if j ∈ insert j s then v j else 0) = (if j ∈ s then v j else 0) + v j
      simp [hj]
  · rw [ite_eq_right h, add_zero]
    simp [step, Ne.symm h]
    rfl

private theorem step_deriv (F : Obs S J) (A : Stage S) (x v : J → A) (s : Finset J) :
    snd (F.val A.dual (step A x v s)) = ∑ j ∈ s, v j * (deriv j F).val A x := by
  induction s using Finset.induction_on with
  | empty =>
    have h := F.property A A.dual (inlHom A A) (fun _ => rfl) x
    have hz : step A x v ∅ = (inlHom A A) ∘ x := by
      funext j
      simp only [step, Finset.notMem_empty, ite_false]
      rfl
    rw [hz, ← h, Finset.sum_empty]
    rfl
  | @insert j s hj ih =>
    let B : Stage A.dual := ⟨A.dual.carrier, RingHom.id _⟩
    let u : D A.dual := ⟨inr (v j), inr_mul_inr _ _ _⟩
    have ht := taylor F A.dual (step A x v s) j B u
    change F.val A.dual (fun k => step A x v s k + if j = k then
        (inr (v j) : A[ε]) else 0) = F.val A.dual (step A x v s) +
          (deriv j F).val A.dual (step A x v s) * (inr (v j) : A[ε]) at ht
    have hp : fst ((deriv j F).val A.dual (step A x v s)) = (deriv j F).val A x :=
      (deriv j F).property A.dual A (fstHom A A A).toRingHom (fun _ => rfl) (step A x v s)
    rw [step_insert A x v s j hj, ht, Finset.sum_insert hj, snd_add, DualNumber.snd_mul,
      fst_inr, snd_inr, hp, ih, mul_zero, add_zero, add_comm, mul_comm]

theorem directional [Fintype J] (F : Obs S J) (A : Stage S) (x v : J → A) :
    snd (F.val A.dual (fun j => (x j, v j))) = ∑ j, v j * (deriv j F).val A x := by
  have h : (fun j => ((x j, v j) : A[ε])) = step A x v Finset.univ := by
    funext j
    simp [step]
  rw [h]
  exact step_deriv F A x v Finset.univ

variable [DecidableEq I] [Fintype J]

def jacobian (G : J → Obs S I) (a : J) (i : I) := deriv i (G a)

theorem chain_rule (G : J → Obs S I) (i : I) (F : Obs S J) :
    deriv i (substMap G F) = ∑ j, jacobian G j i * substMap G (deriv j F) := by
  refine Subtype.ext <| funext fun A => funext fun x => ?_
  change snd (F.val A.dual (fun j => (G j).val A.dual (jet A i x))) =
    ev A x (∑ j, jacobian G j i * substMap G (deriv j F))
  rw [map_sum]
  simp only [map_mul]
  let y := fun j => (G j).val A x
  let v := fun j => (deriv i (G j)).val A x
  have he : (fun j => (G j).val A.dual (jet A i x)) =
      (fun j => ((y j, v j) : A[ε])) := by
    funext j
    exact TrivSqZeroExt.ext (jet_base (G j) A i x) rfl
  rw [he]
  exact directional F A y v

theorem chart [Fintype I] (G : I → Obs S I) (K : I → I → Obs S I)
    (jk : ∀ a b, ∑ k, jacobian G a k * K k b = if a = b then 1 else 0)
    (kj : ∀ a b, ∑ k, K a k * jacobian G k b = if a = b then 1 else 0) :
    Chart deriv deriv (substMap G) (jacobian G) K :=
  ⟨chain_rule G, fun a i j => second_comm i j (G a), jk, kj⟩

def path (G : J → Obs S Unit) : GR.Curve (deriv (S:=S) (I:=J)) (Obs S Unit) where
  pull := substMap G
  dt := {
    toFun := deriv ()
    map_add' := partial_deriv.add ()
    map_zero' := by
      have h := partial_deriv.add () (0 : Obs S Unit) 0
      rw [zero_add] at h
      exact (add_left_cancel ((add_zero _).trans h)).symm }
  prod := partial_deriv.mul ()
  v j := deriv () (G j)
  chain F := by
    change deriv () (substMap G F) = _
    rw [chain_rule]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

section Inverse

variable [Fintype I]

omit [DecidableEq I] [Fintype I] in
theorem subst_id (F : Obs S I) : substMap (coord S) F = F := rfl

theorem jacobian_inverse (G H : I → Obs S I)
    (hg : ∀ i, substMap G (H i) = coord S i) (a b : I) :
    ∑ k, substMap G (jacobian H a k) * jacobian G k b = if a = b then 1 else 0 := by
  have h := chain_rule G b (H a)
  rw [hg, deriv_coord] at h
  rw [show (if a = b then (1 : Obs S I) else 0) = (if b = a then 1 else 0) from by
    simp only [eq_comm (a:=a) (b:=b)], h]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem chart_inverse (G H : I → Obs S I)
    (hg : ∀ i, substMap G (H i) = coord S i)
    (hh : ∀ i, substMap H (G i) = coord S i) :
    Chart deriv deriv (substMap G) (jacobian G)
      (fun a b => substMap G (jacobian H a b)) := by
  refine chart G _ ?_ (jacobian_inverse G H hg)
  intro a b
  have h := congrArg (substMap G) (jacobian_inverse H G hh a b)
  simp only [map_sum, map_mul, subst_comp, show (fun i => substMap G (H i)) = coord S
    from funext hg, subst_id, apply_ite (substMap G), map_one, map_zero] at h
  exact h

omit [DecidableEq I] [Fintype I] in
theorem subst_injective (G H : I → Obs S I)
    (hh : ∀ i, substMap H (G i) = coord S i) : Function.Injective (substMap G) := by
  intro F F' eq
  have h := congrArg (substMap H) eq
  rw [subst_comp, subst_comp, show (fun i => substMap H (G i)) = coord S from funext hh,
    subst_id, subst_id] at h
  exact h

/-- Einstein's equation is invariant under inverse natural coordinate maps.
The only hypotheses on the maps are the coordinate identities. -/
theorem synthetic_field_covariance (G H : I → Obs S I)
    (hg : ∀ i, substMap G (H i) = coord S i)
    (hh : ∀ i, substMap H (G i) = coord S i)
    {g h : I → I → Obs S I} (t : I → I → Obs S I)
    (half Λ κ : Obs S I) (m : Metric g h) (two : half + half = 1) :
    let f := substMap G
    let J := jacobian G
    let K := fun i j => f (jacobian H i j)
    Field g h (ricci (curvature deriv (christoffel deriv g h half))) t half Λ κ ↔
    Field (pull f J g) (pullInv f K h)
      (ricci (curvature deriv (christoffel deriv (pull f J g) (pullInv f K h) (f half))))
      (pull f J t) (f half) (f Λ) (f κ) :=
  field_covariance_iff (chart_inverse G H hg hh) partial_deriv m two (subst_injective G H hh)

end Inverse

end GR.SDG

namespace GR

variable {A B I : Type*} [CommRing A] [CommRing B] [Fintype I] [DecidableEq I]
variable {d : I → A → A} {D : I → B → B} {f : A →+* B} {J K : I → I → B}
variable {g h : I → I → A} {half : A}

private theorem cancel_matrix (M N : I → I → B)
    (left : ∀ a b, ∑ k, N a k * M k b = if a = b then 1 else 0)
    (v : I → B) (hv : ∀ a, ∑ l, M a l * v l = 0) (q : I) : v q = 0 := by
  calc
    v q = ∑ l, (∑ a, N q a * M a l) * v l := by simp [left]
    _ = ∑ a, N q a * ∑ l, M a l * v l := by
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ = 0 := by simp [hv]

theorem chart_flat (ch : Chart d D f J K) (hd : Partial D)
    (m : Metric g h) (two : half + half = 1)
    (hf : ∀ a b i j, curvature d (christoffel d g h half) a b i j = 0) (l p i j : I) :
    curvature D (christoffel D (pull f J g) (pullInv f K h) (f half)) l p i j = 0 := by
  refine cancel_matrix J K ch.kj (fun q => curvature D
    (christoffel D (pull f J g) (pullInv f K h) (f half)) q p i j) ?_ l
  intro a
  rw [curvature_chart ch hd (christoffel_chart ch hd m (metric_chart ch m) two)]
  simp [hf]

end GR
