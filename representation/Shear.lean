import representation.Models
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Prod

/-! The unipotent integer action on the complex plane. Its invariant
first axis has a whole affine line of underlying complements. -/
namespace ToposProof.Representations.Shear
noncomputable section
abbrev Plane := ℂ × ℂ

def T (n : ℤ) : Plane →ₗ[ℂ] Plane where
  toFun v := (v.1 + n * v.2, v.2)
  map_add' v w := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add]
      ring
    · rfl
  map_smul' a v := by
    apply Prod.ext
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
      ring
    · rfl

@[simp] theorem apply_T (n : ℤ) (x y : ℂ) : T n (x, y) = (x + n * y, y) := rfl

theorem identity (v : Plane) : T 0 v = v := by
  rcases v with ⟨x, y⟩
  simp

theorem product (n m : ℤ) (v : Plane) : T (n + m) v = T n (T m v) := by
  rcases v with ⟨x, y⟩
  simp only [apply_T, Int.cast_add]
  exact Prod.ext (by dsimp; ring) rfl

def representation : Representation ℂ (Multiplicative ℤ) Plane where
  toFun g := T g.toAdd
  map_one' := LinearMap.ext identity
  map_mul' n m := LinearMap.ext (product n.toAdd m.toAdd)

def axis : Submodule ℂ Plane := (LinearMap.snd ℂ ℂ ℂ).ker

@[simp] theorem axis_iff (v : Plane) : v ∈ axis ↔ v.2 = 0 := Iff.rfl

theorem stable (n : ℤ) (v : Plane) : T n v ∈ axis ↔ v ∈ axis := Iff.rfl

def line (a : ℂ) : Submodule ℂ Plane where
  carrier := {v | v.1 = a * v.2}
  zero_mem' := (mul_zero a).symm
  add_mem' := by
    intro v w h k
    change v.1 = _ at h
    change w.1 = _ at k
    change v.1 + w.1 = a * (v.2 + w.2)
    rw [h, k, mul_add]
  smul_mem' := by
    intro r v h
    change v.1 = _ at h
    change r * v.1 = a * (r * v.2)
    rw [h]
    ring

@[simp] theorem line_iff (a : ℂ) (v : Plane) : v ∈ line a ↔ v.1 = a * v.2 := Iff.rfl

theorem line_complement (a : ℂ) : IsCompl axis (line a) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro ⟨x,y⟩ h k
    change y = 0 at h
    change x = a * y at k
    exact Prod.ext (k.trans (by rw [h]; exact mul_zero _)) h
  · apply codisjoint_iff.mpr
    apply top_unique
    rintro ⟨x,y⟩ _
    apply Submodule.mem_sup.mpr
    refine ⟨(x - a*y,0), rfl, (a*y,y), rfl, ?_⟩
    exact Prod.ext (sub_add_cancel _ _) (zero_add _)

theorem unique_line {a b : ℂ} (h : line a = line b) : a = b := by
  have ha : (a, (1 : ℂ)) ∈ line a := (mul_one a).symm
  rw [h] at ha
  exact ha.trans (mul_one _)

theorem classify (W : Submodule ℂ Plane) (h : IsCompl axis W) :
    ∃! a : ℂ, W = line a := by
  have mem : ((0,1) : Plane) ∈ axis ⊔ W := by
    rw [codisjoint_iff.mp h.codisjoint]
    exact Submodule.mem_top
  obtain ⟨v, hv, w, hw, e⟩ := Submodule.mem_sup.mp mem
  have ey := congrArg Prod.snd e
  change v.2 + w.2 = 1 at ey
  rw [(axis_iff _).mp hv, zero_add] at ey
  have graph (y : ℂ) : (w.1*y,y) ∈ W := by
    have m := W.smul_mem y hw
    have e' : y • w = (w.1 * y,y) := by
      apply Prod.ext
      · exact mul_comm _ _
      · change y * w.2 = y
        rw [ey, mul_one]
    rwa [e'] at m
  have eq : W = line w.1 := by
    apply le_antisymm
    · intro x hx
      have m := W.sub_mem hx (graph x.2)
      have ma : x - (w.1*x.2,x.2) ∈ axis := sub_self x.2
      have d := Submodule.disjoint_def.mp h.disjoint _ ma m
      exact sub_eq_zero.mp (congrArg Prod.fst d)
    · rintro ⟨x,y⟩ hx
      change x = w.1 * y at hx
      rw [hx]
      exact graph y
  exact ⟨w.1, eq, fun _ ht => unique_line (ht.symm.trans eq)⟩

theorem line_map (n : ℤ) (a : ℂ) :
    (line a).map (T n) = line (a + n) := by
  apply le_antisymm
  · intro v h
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp h
    change x.1 + n*x.2 = (a + n)*x.2
    rw [(line_iff _ _).mp hx, add_mul]
  · rintro ⟨x,y⟩ h
    change x = (a + n) * y at h
    refine Submodule.mem_map.mpr ⟨(a*y,y), rfl, ?_⟩
    rw [apply_T, h, add_mul]

theorem no_invariant (W : Submodule ℂ Plane) (h : IsCompl axis W) :
    W.map (T 1) ≠ W := by
  obtain ⟨a, rfl, _⟩ := classify W h
  rw [line_map]
  intro e
  have bad := unique_line e
  simp at bad

#print axioms classify
#print axioms no_invariant
end
end ToposProof.Representations.Shear
