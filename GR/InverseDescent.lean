import GR.PerfectPairing
import GR.Gluing
import GR.Descent

/-!
# Local invertibility in a fixed frame

An inverse matrix on each member of an effective cover automatically
matches on intersections. The proof uses no determinant formula or
pointwise choice of an eigenbasis.
-/
namespace GR.ScalarCover
variable {I B R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
  {A : B → Type*} [∀ b, CommRing (A b)]
  {T : B → B → Type*} [∀ b c, CommRing (T b c)]
  {p : ∀ b, R →+* A b} {l : ∀ b c, A b →+* T b c} {r : ∀ b c, A c →+* T b c}

theorem inverse (h : ScalarCover p l r) (g : I → I → R)
    (localInv : ∀ b, ∃ k, Metric (fun i j => p b (g i j)) k) :
    ∃ k, Metric g k := by
  choose m hm using localInv
  have eq (b c : B) :
      (fun i j => l b c (m b i j)) = (fun i j => r b c (m c i j)) := by
    have left := PerfectPairing.map (hm b) (l b c)
    have right := PerfectPairing.map (hm c) (r b c)
    simp only [h.comm] at left
    exact left.inverse_unique right
  have glue (i j : I) : ∃ x, ∀ b, p b x = m b i j :=
    h.glue _ (fun b c => congrFun (congrFun (eq b c) i) j)
  choose k hk using glue
  refine ⟨k,fun i j => h.sep _ _ (fun b => (hm b).symm i j),?_,?_⟩
  · intro i j
    exact h.sep _ _ fun b =>
      (hk i j b).trans (((hm b).invSymm i j).trans (hk j i b).symm)
  · intro i j
    apply h.sep
    intro b
    simp only [map_sum,map_mul,hk,apply_ite (p b),map_one,map_zero]
    exact (hm b).inv i j

end GR.ScalarCover
