import GR.LoopCurvature

/-!
# Perfect symmetric pairings over a commutative ring

An inverse Gram matrix is equivalent to existence and uniqueness of
representatives of all linear functionals. Both implications are valid
in the presence of zero divisors and for the empty basis.
-/
namespace GR.PerfectPairing
variable {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
  (g : I → I → R)

def gram (v w : I → R) := ∑ i, ∑ j, v i * w j * g i j

def form (a v : I → R) := ∑ i, v i * a i

def lower (w : I → R) (i : I) := ∑ j, g i j * w j

omit [DecidableEq I] in
theorem contraction (v w : I → R) : gram g v w = form (lower g w) v := by
  simp only [gram, form, lower, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem coordinate (v : I → R) (i : I) : form v (axis i) = v i := by
  simp [form, axis]

theorem components (i j : I) : gram g (axis i) (axis j) = g i j := by
  rw [contraction, coordinate]
  simp [lower, axis]

omit [DecidableEq I] in
theorem symmetric (sym : ∀ i j, g i j = g j i) (v w : I → R) :
    gram g v w = gram g w v := by
  unfold gram
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [sym i j, mul_comm (v j)]

variable {g} {h : I → I → R}

theorem solve (m : Metric g h) (a : I → R) :
    ∃! w, ∀ v, gram g v w = form a v := by
  have e : lower g (lower h a) = a := funext (lower_raise m a)
  refine ⟨lower h a,fun v => by rw [contraction, e],?_⟩
  intro w hw
  have f : lower g w = a := by
    funext i
    have k := hw (axis i)
    rw [contraction, coordinate, coordinate] at k
    exact k
  exact (funext (raise_lower m w)).symm.trans (congrArg (lower h) f)

theorem inverse_symmetric (sym : ∀ i j, g i j = g j i)
    (inv : ∀ i j, ∑ k, g i k * h k j = if i = j then 1 else 0) (i j : I) :
    h i j = h j i := by
  have e (a b : I) : gram g (fun k => h k a) (fun k => h k b) = h b a := by
    rw [contraction]
    simp [form, lower, inv]
  exact (e j i).symm.trans ((symmetric _ sym _ _).trans (e i j))

theorem metric_of_solves
    (sym : ∀ v w, gram g v w = gram g w v)
    (surj : ∀ a, ∃ w, ∀ v, gram g v w = form a v) :
    ∃ h, Metric g h := by
  have hs (i j : I) : g i j = g j i :=
    (components g i j).symm.trans ((sym _ _).trans (components g j i))
  choose b hb using (fun j => surj (axis j))
  let k (i j : I) := b j i
  have hi (i j : I) : ∑ t, g i t * k t j = if i = j then 1 else 0 := by
    have e := hb j (axis i)
    rw [contraction, coordinate, coordinate] at e
    exact e
  exact ⟨k,hs,inverse_symmetric hs hi,hi⟩

theorem map {S : Type*} [CommRing S] (m : Metric g h) (f : R →+* S) :
    Metric (fun i j => f (g i j)) (fun i j => f (h i j)) where
  symm i j := congrArg f (m.symm i j)
  invSymm i j := congrArg f (m.invSymm i j)
  inv i j := by
    simpa only [map_sum, map_mul, apply_ite f, map_one, map_zero] using congrArg f (m.inv i j)

end GR.PerfectPairing
