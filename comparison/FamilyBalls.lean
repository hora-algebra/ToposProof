import comparison.FamilyPlacement
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Small copies of ℝ⁴. Every open cube in ℝ⁴ is the image of a smooth open
embedding of ℝ⁴, so each point of a four-manifold lies in an embedded copy, and
two copies that meet at a point contain a common one through it. -/
namespace ToposProof.Gravity.Families
open scoped ContDiff Manifold
noncomputable section

/-- The smooth bijection ℝ → (-1, 1) and its inverse. -/
def squash (t : ℝ) : ℝ := t / √(1 + t ^ 2)
def unsquash (s : ℝ) : ℝ := s / √(1 - s ^ 2)

theorem root_pos (t : ℝ) : 0 < √(1 + t ^ 2) := Real.sqrt_pos_of_pos (by positivity)

theorem squash_sq (t : ℝ) : 1 - squash t ^ 2 = (√(1 + t ^ 2))⁻¹ ^ 2 := by
  have h : (0:ℝ) < 1 + t ^ 2 := by positivity
  rw [squash, div_pow, inv_pow, Real.sq_sqrt h.le]
  field_simp
  ring

theorem squash_abs (t : ℝ) : |squash t| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  have h : 0 < 1 - squash t ^ 2 := by
    rw [squash_sq]
    exact pow_pos (inv_pos.mpr (root_pos t)) 2
  linarith

theorem inner_pos {s : ℝ} (h : |s| < 1) : 0 < 1 - s ^ 2 :=
  sub_pos.mpr ((sq_lt_one_iff_abs_lt_one s).mpr h)

theorem unsquash_squash (t : ℝ) : unsquash (squash t) = t := by
  rw [unsquash, squash_sq, Real.sqrt_sq (inv_pos.mpr (root_pos t)).le, squash, div_inv_eq_mul,
    div_mul_cancel₀ _ (root_pos t).ne']

theorem squash_unsquash {s : ℝ} (h : |s| < 1) : squash (unsquash s) = s := by
  have p := inner_pos h
  have e : 1 + unsquash s ^ 2 = (√(1 - s ^ 2))⁻¹ ^ 2 := by
    rw [unsquash, div_pow, inv_pow, Real.sq_sqrt p.le]
    field_simp
    ring
  have q := Real.sqrt_pos_of_pos p
  rw [squash, e, Real.sqrt_sq (inv_pos.mpr q).le, unsquash, div_inv_eq_mul,
    div_mul_cancel₀ _ q.ne']

theorem squash_smooth : ContDiff ℝ ∞ squash :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by
    change 1 + t ^ 2 ≠ 0
    positivity) fun t => (root_pos t).ne'

theorem unsquash_smooth : ContDiffOn ℝ ∞ unsquash {s | |s| < 1} :=
  contDiffOn_id.div ((contDiffOn_const.sub (contDiffOn_id.pow 2)).sqrt fun _ h =>
    (inner_pos h).ne') fun _ h => (Real.sqrt_pos_of_pos (inner_pos h)).ne'

/-- The open cube with centre c and half-width r. -/
def cube (c : Spacetime) (r : ℝ) : Set Spacetime := {y | ∀ i, |y i - c i| < r}

theorem cube_ball (c : Spacetime) {r : ℝ} (hr : 0 < r) : cube c r = Metric.ball c r := by
  ext y
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  rfl

theorem cube_scale {c y r : ℝ} (hr : 0 < r) (h : |y - c| < r) : |(y - c) / r| < 1 := by
  rwa [abs_div, abs_of_pos hr, div_lt_one hr]

theorem coordinate_smooth (i : Label) : ContDiff ℝ ∞ fun v : Spacetime => v i :=
  contDiff_apply ℝ (fun _ : Label => ℝ) i

/-- A diffeomorphism of ℝ⁴ onto an open cube. -/
def cubeMap (c : Spacetime) {r : ℝ} (hr : 0 < r) :
    PartialDiffeomorph 𝓘(ℝ, Label → ℝ) 𝓘(ℝ, Label → ℝ) Spacetime Spacetime ∞ where
  toFun v i := c i + r * squash (v i)
  invFun y i := unsquash ((y i - c i) / r)
  source := Set.univ
  target := cube c r
  map_source' v _ i := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_lt_of_lt_one_right hr (squash_abs (v i))
  map_target' _ _ := trivial
  left_inv' v _ := funext fun i => by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne', unsquash_squash]
  right_inv' y h := funext fun i => by
    rw [squash_unsquash (cube_scale hr (h i)), mul_div_cancel₀ _ hr.ne', add_sub_cancel]
  open_source := isOpen_univ
  open_target := cube_ball c hr ▸ Metric.isOpen_ball
  contMDiffOn_toFun := contMDiffOn_iff_contDiffOn.mpr <| ContDiff.contDiffOn <|
    contDiff_pi.mpr fun i => contDiff_const.add
      (contDiff_const.mul (squash_smooth.comp (coordinate_smooth i)))
  contMDiffOn_invFun := contMDiffOn_iff_contDiffOn.mpr <| contDiffOn_pi.mpr fun i =>
    unsquash_smooth.comp
      (((coordinate_smooth i).sub contDiff_const).div_const r).contDiffOn
      fun _ h => cube_scale hr (h i)

/-- The cube as a placement of ℝ⁴ in itself. -/
def ball (c : Spacetime) {r : ℝ} (hr : 0 < r) : Placement Spacetime :=
  ⟨cubeMap c hr, fun _ => (cubeMap c hr).isLocalDiffeomorphAt _ _ _ trivial,
    fun _ _ h => (cubeMap c hr).injOn trivial trivial h⟩

theorem ball_apply (c : Spacetime) {r : ℝ} (hr : 0 < r) (v : Spacetime) (i : Label) :
    (ball c hr).val v i = c i + r * (v i / √(1 + v i ^ 2)) := rfl

theorem ball_zero (c : Spacetime) {r : ℝ} (hr : 0 < r) : (ball c hr).val 0 = c := by
  funext i
  rw [ball_apply]
  simp

theorem ball_range (c : Spacetime) {r : ℝ} (hr : 0 < r) :
    Set.range (ball c hr).val = {y | ∀ i, |y i - c i| < r} := by
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact (cubeMap c hr).map_source trivial
  · exact fun h => ⟨(cubeMap c hr).invFun y, (cubeMap c hr).right_inv h⟩

/-- An open set of ℝ⁴ contains a copy of ℝ⁴ centred at any of its points. -/
theorem small_ball {O : Set Spacetime} (open_O : IsOpen O) {c : Spacetime} (hc : c ∈ O) :
    ∃ β : Placement Spacetime, β.val 0 = c ∧ ∀ v, β.val v ∈ O := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp open_O c hc
  refine ⟨ball c hr, ball_zero c hr, fun v => sub ?_⟩
  rw [← cube_ball c hr]
  exact (cubeMap c hr).map_source trivial

variable {M N : Type} [TopologicalSpace M] [ChartedSpace (Label → ℝ) M]
  [TopologicalSpace N] [ChartedSpace (Label → ℝ) N]

/-- A partial diffeomorphism embeds what an embedding places in its source. -/
theorem Embeds.into {β : Spacetime → N} (h : Embeds β)
    (Φ : PartialDiffeomorph 𝓘(ℝ, Label → ℝ) 𝓘(ℝ, Label → ℝ) N M ∞)
    (inside : ∀ v, β v ∈ Φ.source) : Embeds (Φ ∘ β) :=
  ⟨fun v => (h.1 v).comp 𝓘(ℝ, Label → ℝ) M (Φ.isLocalDiffeomorphAt _ _ _ (inside v)),
    fun v w e => h.2 (Φ.injOn (inside v) (inside w) e)⟩

/-- The inverse of a preferred chart. -/
def fromChart [IsManifold 𝓘(ℝ, Label → ℝ) ∞ M] (m : M) :
    PartialDiffeomorph 𝓘(ℝ, Label → ℝ) 𝓘(ℝ, Label → ℝ) Spacetime M ∞ where
  toPartialEquiv := (chartAt (Label → ℝ) m).symm.toPartialEquiv
  open_source := (chartAt (Label → ℝ) m).open_target
  open_target := (chartAt (Label → ℝ) m).open_source
  contMDiffOn_toFun := contMDiffOn_chart_symm
  contMDiffOn_invFun := contMDiffOn_chart

/-- Each point of a manifold lies in an embedded copy of ℝ⁴. -/
theorem placed_at [IsManifold 𝓘(ℝ, Label → ℝ) ∞ M] (m : M) :
    ∃ (φ : Placement M) (v : Spacetime), φ.val v = m := by
  let e := chartAt (Label → ℝ) m
  obtain ⟨β,zero,inside⟩ := small_ball e.open_target (e.map_source (mem_chart_source _ m))
  refine ⟨⟨_, β.property.into (fromChart m) inside⟩, 0, ?_⟩
  change e.symm (β.val 0) = m
  rw [zero]
  exact e.left_inv (mem_chart_source _ m)

/-- Two copies of ℝ⁴ that meet at a point have a common part through it. -/
theorem refine_pair (φ φ' : Placement M) (v v' : Spacetime) (e : φ.val v = φ'.val v') :
    ∃ (ψ ψ' : Placement Spacetime) (w : Spacetime),
      ψ.val w = v ∧ ψ'.val w = v' ∧ φ.pre ψ = φ'.pre ψ' := by
  obtain ⟨Φ,hv,same⟩ := φ.property.1 v
  have at_v : φ'.val v' ∈ Φ.target := by
    rw [← e, same hv]
    exact Φ.map_source hv
  obtain ⟨β,zero,inside⟩ := small_ball
    (Φ.open_target.preimage φ'.property.1.contMDiff.continuous) at_v
  refine ⟨⟨_, (φ'.property.comp β.property).into Φ.symm inside⟩, β, 0, ?_, zero, ?_⟩
  · change Φ.invFun (φ'.val (β.val 0)) = v
    rw [zero, ← e, same hv]
    exact Φ.left_inv hv
  · apply Subtype.ext
    funext w
    exact (same (Φ.map_target (inside w))).trans (Φ.right_inv (inside w))

#print axioms ball_range
#print axioms placed_at
#print axioms refine_pair
end
end ToposProof.Gravity.Families
