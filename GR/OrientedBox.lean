import GR.SheafExterior

/-!
# A parameter box and its oriented faces

A parametrization need only extend to a neighbourhood of the closed
box. The corresponding neighbourhood for a face is the preimage under
the insertion of one constant coordinate. Indices start at zero.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth Set
open scoped ContDiff
abbrev Coord (n : ℕ) := Fin n → ℝ

structure Box (n : ℕ) where
  dom : Domain (Fin n)
  lo : Coord n
  hi : Coord n
  ordered : lo ≤ hi
  inside : Icc lo hi ⊆ dom.carrier

variable {n : ℕ}

def insert (i : Fin (n+1)) (t : ℝ) (y : Coord n) : Coord (n+1) := i.insertNth t y

theorem insert_smooth (i : Fin (n+1)) (t : ℝ) : ContDiff ℝ ∞ (insert i t) := by
  apply contDiff_pi.mpr
  intro j
  rcases eq_or_ne j i with rfl | h
  · simp only [insert, Fin.insertNth_apply_same]
    exact contDiff_const
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
    simp only [insert, Fin.insertNth_apply_succAbove]
    exact contDiff_apply ℝ (fun _ : Fin n => ℝ) k

theorem insert_axis (i : Fin (n+1)) (t : ℝ) (x : Coord n) (k : Fin n) :
    fderiv ℝ (insert i t) x (dir k) = dir (i.succAbove k) := by
  have h := (insert_smooth i t).differentiable (by simp) x
  funext j
  let L : Coord (n+1) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have e : fderiv ℝ (fun y => insert i t y j) x (dir k) =
      fderiv ℝ (insert i t) x (dir k) j :=
    congrArg (fun f : Coord n →L[ℝ] ℝ => f (dir k)) (L.hasFDerivAt.comp x h.hasFDerivAt).fderiv
  rw [← e]
  rcases eq_or_ne j i with rfl | u
  · simp [insert, dir, (Fin.succAbove_ne _ _).symm]
  · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq u
    simp only [insert, Fin.insertNth_apply_succAbove]
    rw [(hasFDerivAt_apply (𝕜:=ℝ) (F':=fun _ : Fin n => ℝ) l x).fderiv]
    simp [dir,Pi.single_apply]

theorem insert_inside {a b : Coord (n+1)} (i : Fin (n+1)) {t : ℝ}
    (ht : t ∈ Icc (a i) (b i)) {y : Coord n}
    (hy : y ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) : insert i t y ∈ Icc a b := by
  have e (j : Fin (n+1)) : a j ≤ insert i t y j ∧ insert i t y j ≤ b j := by
    rcases eq_or_ne j i with rfl | h
    · simpa only [Set.mem_Icc, insert, Fin.insertNth_apply_same] using ht
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      simp only [insert, Fin.insertNth_apply_succAbove]
      exact ⟨hy.1 k,hy.2 k⟩
  exact ⟨fun j => (e j).1,fun j => (e j).2⟩

namespace Box
variable (b : Box (n+1)) (i : Fin (n+1)) (upper : Bool)

def endpoint : ℝ := if upper then b.hi i else b.lo i

theorem endpoint_mem : b.endpoint i upper ∈ Icc (b.lo i) (b.hi i) := by
  cases upper
  · exact ⟨le_rfl,b.ordered i⟩
  · exact ⟨b.ordered i,le_rfl⟩

def face : Box n where
  dom := ⟨insert i (b.endpoint i upper) ⁻¹' b.dom.carrier,
    b.dom.isOpen.preimage (insert_smooth i _).continuous⟩
  lo := b.lo ∘ i.succAbove
  hi := b.hi ∘ i.succAbove
  ordered _ := b.ordered _
  inside _ h := b.inside (insert_inside i (b.endpoint_mem i upper) h)

def inclusion : Map (b.face i upper).dom b.dom where
  fn := insert i (b.endpoint i upper)
  smooth := (insert_smooth _ _).contDiffOn
  into _ e := e

def sign (j : Fin (n+1)) : ℝ := (-1 : ℝ) ^ j.val

end Box
end GR.Synthetic.Cubical
