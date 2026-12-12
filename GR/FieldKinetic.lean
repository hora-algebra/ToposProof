import GR.MaxwellKinetic
import GR.MaxwellForce
import GR.FlowKinematics

/-!
# Exact variations of a two-form

The variation F ↦ F + ε dB preserves closedness. With the metric held
fixed, the two copies of F in the kinetic term give equal variations.
Antisymmetry gives a second factor of two on expanding dB.
-/
namespace GR.Variation
open PerfectPairing TrivSqZeroExt
open scoped DualNumber
variable {I A : Type*} [Fintype I] [CommRing A]

def inner (h C F : I → I → A) : A :=
  ∑ i, ∑ j, h i j * cotangentPair h (C i) (F j)

def curl (d : I → A → A) (B : I → A) (i j : I) := d i (B j) - d j (B i)

def work (d : I → A → A) (Γ : I → I → I → A) (h F : I → I → A) (v : I → A) :=
  ∑ i, ∑ j, h i j * lower F (Connection.nabla d Γ i v) j

theorem inner_transpose (h C F : I → I → A) (alt : ∀ i j, F i j = -F j i) :
    inner h (fun i j => C j i) F = -inner h C F := by
  simp only [inner,cotangentPair,Finset.mul_sum,← Finset.sum_neg_distrib]
  conv => lhs; arg 2; ext i; rw [Finset.sum_comm]
  conv => rhs; arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [alt b j]
  ring

theorem inner_curl {Γ : I → I → I → A} (tf : TorsionFree Γ)
    (d : I → A → A) (h F : I → I → A) (alt : ∀ i j, F i j = -F j i) (B : I → A) :
    inner h (curl d B) F =
      inner h (Flow.covector d Γ B) F + inner h (Flow.covector d Γ B) F := by
  let C := Flow.covector d Γ B
  have e : curl d B = (fun i j => C i j - C j i) := by
    funext i j
    simp only [curl,C,Flow.covector,tf _ i j]
    ring
  have k : inner h (curl d B) F = inner h C F - inner h (fun i j => C j i) F := by
    rw [e]
    simp only [inner,cotangentPair,sub_mul,mul_sub,Finset.sum_sub_distrib]
  rw [k,inner_transpose h C F alt,sub_neg_eq_add]

variable [DecidableEq I] {g h : I → I → A}

theorem inner_symm (m : Metric g h) (F C : I → I → A) : inner h F C = inner h C F := by
  unfold inner
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [m.invSymm,cotangentPair_symm m]

theorem kinetic_field (m : Metric g h) (F C : I → I → A) :
    (kinetic (constantField h) (raised F C)).snd = inner h C F + inner h C F := by
  have f (x : I → A[ε]) : (∑ i, x i).fst = ∑ i, (x i).fst := fst_sum _ _
  have s (x : I → A[ε]) : (∑ i, x i).snd = ∑ i, (x i).snd := snd_sum _ _
  have r (i j : I) : (raised F C i j).fst = F i j := rfl
  have t (i j : I) : (raised F C i j).snd = C i j := rfl
  conv => rhs; lhs; rw [inner_symm m C F]
  simp only [kinetic,trace,maxwellSq,cotangentPair,inner,f,s,constantField,fst_mul,
    DualNumber.snd_mul,r,t,fst_inl,snd_inl,zero_mul,add_zero,mul_add,
    Finset.sum_add_distrib]

theorem work_curl {d : I → A → A} {Γ : I → I → I → A} (m : Metric g h)
    (hd : Partial d) (co : Compatible d g Γ) (tf : TorsionFree Γ)
    (F : I → I → A) (alt : ∀ i j, F i j = -F j i) (v : I → A) :
    inner h (curl d (lower g v)) F = work d Γ h F v + work d Γ h F v := by
  have e : inner h (Flow.covector d Γ (lower g v)) F = work d Γ h F v := by
    have c (i : I) : Flow.covector d Γ (lower g v) i = lower g (Connection.nabla d Γ i v) :=
      funext (Flow.nabla_lower hd co v i)
    simp only [inner,c,current_force m,work]
  rw [inner_curl tf d h F alt,e]

end GR.Variation
