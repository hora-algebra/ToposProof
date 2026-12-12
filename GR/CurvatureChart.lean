import GR.ChartDefs

/-!
Curvature under change of coordinates. The proof separates the change of
frame from pullback of the connection one-form.
-/
namespace GR

variable {A B I : Type*} [CommRing A] [CommRing B] [Fintype I]
variable {d : I → A → A} {D : I → B → B} {f : A →+* B} {J K : I → I → B}
variable {Γ : I → I → I → A} {Γ' P : I → I → I → B}

namespace Connection

def act (J : I → I → B) (v : I → B) (a : I) : B := ∑ b, J a b * v b

def nabla (D : I → B → B) (P : I → I → I → B) (i : I) (v : I → B) (a : I) : B :=
  D i (v a) + ∑ b, P a i b * v b

/-- Given the transformation of connection coefficients, every section
intertwines covariant differentiation with change of frame. -/
theorem intertwine (hd : Partial D)
    (tr : ∀ a i p, ∑ l, J a l * Γ' l i p = D i (J a p) + ∑ b, P a i b * J b p)
    (i : I) (v : I → B) :
    act J (nabla D Γ' i v) = nabla D P i (act J v) := by
  funext a
  unfold act nabla
  have step : ∑ l, ∑ p, J a l * (Γ' l i p * v p) =
      (∑ p, D i (J a p) * v p) + ∑ b, ∑ p, P a i b * (J b p * v p) := by
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← Finset.sum_mul, tr, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  simp only [hd.sum, hd.mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib, step]
  ring

private theorem second (hd : Partial D) (P : I → I → I → B)
    (i j : I) (v : I → B) (a : I) :
    nabla D P i (nabla D P j v) a =
    D i (D j (v a)) + (∑ b, P a j b * D i (v b)) + (∑ b, P a i b * D j (v b)) +
    ∑ b, (D i (P a j b) + ∑ c, P a i c * P c j b) * v b := by
  unfold nabla
  simp only [hd.add, hd.sum, hd.mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
     add_mul, Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm (f := fun c b ↦ P a i c * P c j b * v b)]
  ring

theorem commutator (hd : Partial D) (P : I → I → I → B)
    (i j : I) (v : I → B) (a : I) :
    nabla D P i (nabla D P j v) a - nabla D P j (nabla D P i v) a =
    ∑ b, curvature D P a b i j * v b := by
  rw [second hd, second hd, hd.comm i j]
  simp only [curvature, Finset.sum_sub_distrib, sub_mul, add_mul, Finset.sum_add_distrib]
  ring

/-- Gauge covariance in any frame, without requiring an inverse. -/
theorem gauge (hd : Partial D)
    (tr : ∀ a i p, ∑ l, J a l * Γ' l i p = D i (J a p) + ∑ b, P a i b * J b p)
    (a p i j : I) :
    ∑ l, J a l * curvature D Γ' l p i j = ∑ b, curvature D P a b i j * J b p := by
  have col (s : I) : act J (fun l ↦ Γ' l s p) = nabla D P s (fun b ↦ J b p) :=
    funext (fun b ↦ tr b s p)
  have lifting (s t : I) :
      act J (nabla D Γ' s (fun l ↦ Γ' l t p)) a =
      nabla D P s (nabla D P t (fun b ↦ J b p)) a := by
    rw [intertwine hd tr, col]
  rw [← commutator hd P i j (fun b ↦ J b p) a, ← lifting i j, ← lifting j i]
  unfold act nabla curvature
  simp only [Finset.sum_sub_distrib, mul_sub, mul_add, Finset.sum_add_distrib]
  ring

def pullConn (f : A →+* B) (J : I → I → B) (Γ : I → I → I → A) (a i b : I) : B :=
  ∑ c, J c i * f (Γ a c b)

private theorem product (f : A →+* B) (J : I → I → B) (Γ : I → I → I → A)
    (a b i j : I) :
    ∑ k, pullConn f J Γ a i k * pullConn f J Γ k j b =
    ∑ c, ∑ e, J c i * J e j * f (∑ k, Γ a c k * Γ k e b) := by
  simp only [pullConn, Finset.sum_mul_sum]
  simp only [map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem derivative [DecidableEq I] (ch : Chart d D f J K)
    (hd : Partial D) (Γ : I → I → I → A) (a b i j : I) :
    D i (pullConn f J Γ a j b) =
    (∑ e, D i (J e j) * f (Γ a e b)) +
    ∑ c, ∑ e, J c i * J e j * f (d c (Γ a e b)) := by
  simp only [pullConn, hd.sum, hd.mul, ch.chain, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  ring

private theorem flip (J : I → I → B) (F : I → I → B) (i j : I) :
    ∑ c, ∑ e, J c j * J e i * F c e = ∑ c, ∑ e, J c i * J e j * F e c := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  rw [mul_comm (J e j)]

theorem pull_curvature [DecidableEq I] (ch : Chart d D f J K)
    (hd : Partial D) (Γ : I → I → I → A) (a b i j : I) :
    curvature D (pullConn f J Γ) a b i j =
    ∑ c, ∑ e, J c i * J e j * f (curvature d Γ a b c e) := by
  unfold curvature
  rw [Finset.sum_sub_distrib, product, product, derivative ch hd, derivative ch hd]
  simp_rw [ch.mixed _ j i]
  rw [flip J (fun c e ↦ f (d c (Γ a e b))) i j,
      flip J (fun c e ↦ f (∑ k, Γ a c k * Γ k e b)) i j]
  simp only [Finset.sum_sub_distrib, map_add, map_sub, mul_add, mul_sub, Finset.sum_add_distrib]
  ring

end Connection

theorem curvature_chart [DecidableEq I] (ch : Chart d D f J K) (hd : Partial D)
    (tr : Transforms D f J Γ Γ') (a p i j : I) :
    ∑ l, J a l * curvature D Γ' l p i j =
    ∑ b, ∑ c, ∑ e, J b p * J c i * J e j * f (curvature d Γ a b c e) := by
  have step (q s t : I) :
      ∑ l, J q l * Γ' l s t =
      D s (J q t) + ∑ b, Connection.pullConn f J Γ q s b * J b t := by
    rw [tr q s t]
    congr 1
    simp only [Connection.pullConn, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [Connection.gauge hd step]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Connection.pull_curvature ch hd]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
  ring

end GR
