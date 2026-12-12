import GR.Descent

/-! The differential restrictions compose. Tensor pullbacks and the
Levi-Civita connection are coherent under successive restrictions. -/

namespace GR.Restriction

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {A B : Type*} [CommRing A] [CommRing B]
variable {X Y Z W : Patch I}

private def prod (M N : I → I → A) (i j : I) : A := ∑ k, M i k * N k j

private def delta (A : Type*) [CommRing A] (i j : I) : A := if i = j then 1 else 0

omit [DecidableEq I] in
private theorem assoc (M N P : I → I → A) :
    prod (prod M N) P = prod M (prod N P) := by
  funext i j
  simp only [prod, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem left_id (M : I → I → A) : prod (delta A) M = M := by
  funext i j
  simp [prod, delta]

private theorem right_id (M : I → I → A) : prod M (delta A) = M := by
  funext i j
  simp [prod, delta]

private def applyRing (f : A →+* B) (M : I → I → A) (i j : I) := f (M i j)

omit [DecidableEq I] in
private theorem map_prod (f : A →+* B) (M N : I → I → A) :
    applyRing f (prod M N) = prod (applyRing f M) (applyRing f N) := by
  funext i j
  simp only [applyRing, prod, map_sum, map_mul]

omit [Fintype I] in
private theorem map_delta (f : A →+* B) : applyRing (I := I) f (delta A) = delta B := by
  funext i j
  simp [applyRing, delta, apply_ite f]

def identity (X : Patch I) : Restriction X X where
  f := RingHom.id X.ring
  J := delta X.ring
  K := delta X.ring
  chart := by
    constructor
    · intro i x
      simp [delta]
    · intro a i j
      simp [delta, apply_ite (X.d _), X.partials.one, X.partials.zero]
    · intro a b
      simp [delta]
    · intro a b
      simp [delta]

private theorem mixed (r : Restriction X Y) (s : Restriction Y Z) (a i j : I) :
    Z.d i (prod (applyRing s.f r.J) s.J a j) =
    Z.d j (prod (applyRing s.f r.J) s.J a i) := by
  simp only [prod, applyRing, Z.partials.sum, Z.partials.mul, s.chart.chain, Finset.sum_mul,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    rw [r.chart.mixed]
    ring
  · simp_rw [s.chart.mixed _ i j]

/-- First restrict by r and then by s. Jacobian coefficients of r
are first sent through the ring map of s. -/
def comp (r : Restriction X Y) (s : Restriction Y Z) : Restriction X Z where
  f := s.f.comp r.f
  J := prod (applyRing s.f r.J) s.J
  K := prod s.K (applyRing s.f r.K)
  chart := by
    constructor
    · intro i x
      simp only [RingHom.comp_apply, s.chart.chain, r.chart.chain, map_sum, map_mul,
        applyRing, prod, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring
    · exact mixed r s
    · have sj : prod s.J s.K = delta _ := funext fun i ↦ funext (s.chart.jk i)
      have rj : prod r.J r.K = delta _ := funext fun i ↦ funext (r.chart.jk i)
      have eq : prod (prod (applyRing s.f r.J) s.J) (prod s.K (applyRing s.f r.K)) = delta _ := by
        rw [assoc, ← assoc s.J, sj, left_id, ← map_prod, rj, map_delta]
      exact fun i j ↦ congrFun (congrFun eq i) j
    · have sk : prod s.K s.J = delta _ := funext fun i ↦ funext (s.chart.kj i)
      have rk : prod r.K r.J = delta _ := funext fun i ↦ funext (r.chart.kj i)
      have eq : prod (prod s.K (applyRing s.f r.K)) (prod (applyRing s.f r.J) s.J) = delta _ := by
        rw [assoc, ← assoc (applyRing s.f r.K), ← map_prod, rk, map_delta, left_id, sk]
      exact fun i j ↦ congrFun (congrFun eq i) j

private theorem equal {r s : Restriction X Y} (f : r.f = s.f) (j : r.J = s.J) (k : r.K = s.K) :
    r = s := by
  cases r
  cases s
  congr

theorem identity_comp (r : Restriction X Y) : (identity X).comp r = r := by
  apply equal
  · rfl
  · change prod (applyRing r.f (delta _)) r.J = r.J
    rw [map_delta, left_id]
  · change prod r.K (applyRing r.f (delta _)) = r.K
    rw [map_delta, right_id]

theorem comp_identity (r : Restriction X Y) : r.comp (identity Y) = r := by
  apply equal
  · rfl
  · exact right_id r.J
  · exact left_id r.K

theorem comp_assoc (r : Restriction X Y) (s : Restriction Y Z) (t : Restriction Z W) :
    (r.comp s).comp t = r.comp (s.comp t) := by
  apply equal
  · rfl
  · change prod (applyRing t.f (prod (applyRing s.f r.J) s.J)) t.J =
      prod (applyRing t.f (applyRing s.f r.J)) (prod (applyRing t.f s.J) t.J)
    rw [map_prod, assoc]
  · change prod t.K (applyRing t.f (prod s.K (applyRing s.f r.K))) =
      prod (prod t.K (applyRing t.f s.K)) (applyRing t.f (applyRing s.f r.K))
    rw [map_prod, assoc]

omit [DecidableEq I] in
private theorem exchange (F : I → I → I → I → A) :
    ∑ a, ∑ b, ∑ i, ∑ j, F a b i j = ∑ i, ∑ j, ∑ a, ∑ b, F a b i j := by
  have step (G : I → I → I → A) :
      ∑ a, ∑ b, ∑ i, G a b i = ∑ i, ∑ a, ∑ b, G a b i := by
    symm
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
  rw [step]
  apply Finset.sum_congr rfl
  intro i _
  rw [step]

theorem pull_identity (t : I → I → X.ring) :
    pull (identity X).f (identity X).J t = t := by
  funext i j
  simp [pull, identity, delta, ite_mul]

theorem pull_comp (r : Restriction X Y) (s : Restriction Y Z) (t : I → I → X.ring) :
    pull (r.comp s).f (r.comp s).J t = pull s.f s.J (pull r.f r.J t) := by
  funext i j
  simp only [pull, comp, RingHom.comp_apply, prod, applyRing, map_sum, map_mul,
    Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [exchange]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem pullInv_comp (r : Restriction X Y) (s : Restriction Y Z) (t : I → I → X.ring) :
    pullInv (r.comp s).f (r.comp s).K t = pullInv s.f s.K (pullInv r.f r.K t) := by
  funext i j
  simp only [pullInv, comp, RingHom.comp_apply, prod, applyRing, map_sum, map_mul,
    Finset.sum_mul_sum]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [exchange]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

theorem leviCivita_comp (r : Restriction X Y) (s : Restriction Y Z)
    {g h : I → I → X.ring} {half : X.ring} (m : Metric g h) (two : half + half = 1) :
    pullConnection Z.d (r.comp s).f (r.comp s).J (r.comp s).K (christoffel X.d g h half) =
    pullConnection Z.d s.f s.J s.K (pullConnection Y.d r.f r.J r.K (christoffel X.d g h half)) := by
  have t : r.f half + r.f half = 1 := by rw [← map_add, two, map_one]
  rw [(r.comp s).connection m two, r.connection m two,
    s.connection (metric_chart r.chart m) t, pull_comp, pullInv_comp]
  rfl

end GR.Restriction
