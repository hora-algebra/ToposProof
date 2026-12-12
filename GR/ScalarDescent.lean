import GR.LocalTransfer

/-!
# Open-cover descent of scalars and fields with local components

The proof uses the ordinary equalizer for smooth functions on arbitrary
open covers, transported through the generic-point equivalence.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth
universe u
variable {I : Type} [Fintype I] {U V : Domain I} {B : Type u}

def cutScalar (sub : V.carrier ⊆ U.carrier) := restrict (includeOpen sub)

theorem cut_smooth (sub : V.carrier ⊆ U.carrier) (f : Fn U) :
    cutScalar sub (smoothEquiv U f) = smoothEquiv V (restr sub f) := by
  unfold cutScalar
  rw [← inclusion_eq,restrict_smooth]
  rfl

namespace OpenFamily
variable (A : Cover U B)

def res (x : B) : Functions U →+* Functions (A.part x) := cutScalar (A.sub x)
def left (x t : B) : Functions (A.part x) →+* Functions (meet (A.part x) (A.part t)) :=
  cutScalar (fun _ h => h.1)
def right (x t : B) : Functions (A.part t) →+* Functions (meet (A.part x) (A.part t)) :=
  cutScalar (fun _ h => h.2)

theorem equalizer : ScalarCover (res A) (left A) (right A) where
  comm _ _ _ := rfl
  sep f g h := by
    obtain ⟨a,rfl⟩ := (smoothEquiv U).surjective f
    obtain ⟨b,rfl⟩ := (smoothEquiv U).surjective g
    apply congrArg (smoothEquiv U)
    apply A.equalizer.sep
    intro x
    specialize h x
    unfold res at h
    rw [cut_smooth, cut_smooth] at h
    exact (smoothEquiv _).injective h
  glue z h := by
    let t := fun x => (smoothEquiv (A.part x)).symm (z x)
    have eq (x : B) : smoothEquiv (A.part x) (t x) = z x := (smoothEquiv _).apply_symm_apply _
    have compat : ∀ x y, A.left x y (t x) = A.right x y (t y) := by
      intro x y
      specialize h x y
      let l : (meet (A.part x) (A.part y)).carrier ⊆ (A.part x).carrier := fun _ h => h.1
      let r : (meet (A.part x) (A.part y)).carrier ⊆ (A.part y).carrier := fun _ h => h.2
      rw [← eq x,← eq y] at h
      apply (smoothEquiv _).injective
      exact (cut_smooth l (t x)).symm.trans (h.trans (cut_smooth r (t y)))
    obtain ⟨f,hf⟩ := A.equalizer.glue t compat
    refine ⟨smoothEquiv U f,fun x => ?_⟩
    unfold res
    rw [cut_smooth,← eq]
    exact congrArg (smoothEquiv _) (hf x)

end OpenFamily

namespace FieldKind

def scalar : FieldKind where
  obj := Scalar
  pull _ _ f _ := restrict f
  identity _ _ := rfl
  compose _ _ _ _ _ _ _ _ := rfl

def tensor (K : Type) [Fintype K] [DecidableEq K] : FieldKind where
  obj X := Tensor X K
  pull _ hy f _ := Tensor.pull hy f
  identity _ _ := rfl
  compose _ _ _ _ _ _ _ _ := rfl

def metric : FieldKind where
  obj := MetricTensor
  pull hx hy _ e := Etale.metric e hx hy
  identity _ _ := rfl
  compose _ _ _ _ _ _ _ _ := rfl

theorem glues_scalar : scalar.Glues := by
  intro I _ U V k mem z h
  let A : Cover U (Point U) := ⟨V,k,fun x => ⟨x,mem x⟩⟩
  obtain ⟨f,hf⟩ := (OpenFamily.equalizer A).glue z h
  exact ⟨f,hf,fun t ht => (OpenFamily.equalizer A).sep t f
    (fun x => (ht x).trans (hf x).symm)⟩

theorem glue_components (P : FieldKind) {K : Type} (E : ∀ V : Domain I, P.At V ≃ (K → Functions V))
    (law : ∀ {V W : Domain I} (s : V.carrier ⊆ W.carrier) (a : P.At W) (i : K),
      E V (P.cut s a) i = cutScalar s (E W a i))
    (V : Point U → Domain I) (sub : ∀ x, (V x).carrier ⊆ U.carrier)
    (mem : ∀ x : Point U, x.val ∈ (V x).carrier) (z : ∀ x, P.At (V x)) (h : P.Agree V z) :
    ∃! t : P.At U, ∀ x, P.cut (sub x) t = z x := by
  let A : Cover U (Point U) := ⟨V,sub,fun x => ⟨x,mem x⟩⟩
  let a := fun i x => E _ (z x) i
  have comp (i : K) (x y : Point U) :
      OpenFamily.left A x y (a i x) = OpenFamily.right A x y (a i y) := by
    have ht := congrArg (fun t => E _ t i) (h x y)
    let l : (meet (V x) (V y)).carrier ⊆ (V x).carrier := fun _ h => h.1
    let r : (meet (V x) (V y)).carrier ⊆ (V y).carrier := fun _ h => h.2
    exact (law l (z x) i).symm.trans (ht.trans (law r (z y) i))
  choose f hf using fun i => (OpenFamily.equalizer A).glue (a i) (comp i)
  refine ⟨(E U).symm f,?_,?_⟩
  · intro x
    apply (E _).injective
    funext i
    rw [law,Equiv.apply_symm_apply]
    exact hf i x
  · intro t ht
    apply (E U).injective
    rw [Equiv.apply_symm_apply]
    funext i
    apply (OpenFamily.equalizer A).sep
    intro x
    rw [hf]
    exact (law (sub x) t i).symm.trans (congrArg (fun v => E _ v i) (ht x))

theorem glues_tensor (K : Type) [Fintype K] [DecidableEq K] : (tensor K).Glues := by
  classical
  intro I _ U V sub mem z h
  exact (tensor K).glue_components (fun W => Tensor.basis W K)
    (fun _ _ _ => rfl) V sub mem z h

end FieldKind
end GR.Synthetic
