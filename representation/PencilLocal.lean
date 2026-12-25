import representation.IsoFormula
import representation.QuiverEquivalence
import representation.Pencil

/-! The internal formula on the family `(1, a)` for two parallel arrows.
A change of each edge map by a nonzero scalar cannot be seen locally: over a
stage, a path into it carries the product of its scalars, and scaling by that
product is an isomorphism. The two edges into the source give independent
copies of the target, so only the vanishing of the parameter remains. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model FiniteSyntax
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q]

namespace OppRep

/-- Multiply every edge map by a nonzero scalar. -/
abbrev twist (c : ∀ {i j : Q}, (i ⟶ j) → Kˣ) (R : OppRep K Q) : OppRep K Q where
  V := R.V
  arrow a := (c a : K) • R.arrow a

/-- The product of the scalars along a path. -/
def weight (c : ∀ {i j : Q}, (i ⟶ j) → Kˣ) : {i j : Q} → Quiver.Path i j → Kˣ
  | _, _, .nil => 1
  | _, _, .cons p a => weight c p * c a

variable (c : ∀ {i j : Q}, (i ⟶ j) → Kˣ) (R : OppRep K Q)

theorem weight_comp {i j k : Q} (p : Quiver.Path i j) (q : Quiver.Path j k) :
    weight c (p.comp q) = weight c p * weight c q := by
  induction q with
  | nil => simp [weight]
  | cons q a ih => simp only [Quiver.Path.comp_cons, weight, ih, mul_assoc]

theorem twist_restrict {i j : Q} (p : Quiver.Path i j) (x : R.V j) :
    (R.twist c).restrict p x = (weight c p : K) • R.restrict p x := by
  induction p with
  | nil => simp only [restrict, weight, Units.val_one, one_smul, LinearMap.id_apply]
  | cons p a ih =>
    simp only [restrict, weight, Units.val_mul, LinearMap.comp_apply, LinearMap.smul_apply, ih,
      map_smul, smul_smul]

/-- Scaling the twisted object over a stage by the weight of the path to that stage. -/
def untwist (k : Q) : R.object.over k ≅ (R.twist c).object.over k where
  hom := {
    app := fun z => (weight c z.2).val • LinearMap.id
    natural := fun {z w} u x => by
      change R.V w.1 at x
      change (weight c z.2).val • R.restrict u.1 x =
        (R.twist c).restrict u.1 ((weight c w.2).val • x)
      have e : weight c z.2 = weight c u.1 * weight c w.2 :=
        (congrArg (weight c) u.2.symm).trans (weight_comp c u.1 w.2)
      rw [twist_restrict, map_smul, smul_smul, e, Units.val_mul] }
  inv := {
    app := fun z => (weight c z.2)⁻¹.val • LinearMap.id
    natural := fun {z w} u x => by
      change R.V w.1 at x
      change (weight c z.2)⁻¹.val • (R.twist c).restrict u.1 x =
        R.restrict u.1 ((weight c w.2)⁻¹.val • x)
      have e : weight c z.2 = weight c u.1 * weight c w.2 :=
        (congrArg (weight c) u.2.symm).trans (weight_comp c u.1 w.2)
      rw [twist_restrict, map_smul, smul_smul, ← Units.val_mul, e, mul_inv_rev,
        inv_mul_cancel_right] }
  hom_inv_id := Linear.Hom.ext fun z x => by
    change R.V z.1 at x
    change (weight c z.2)⁻¹.val • (weight c z.2).val • x = x
    rw [smul_smul, Units.inv_mul, one_smul]
  inv_hom_id := Linear.Hom.ext fun z x => by
    change R.V z.1 at x
    change (weight c z.2).val • (weight c z.2)⁻¹.val • x = x
    rw [smul_smul, Units.mul_inv, one_smul]

/-- For every quiver, nonzero scalars on the edges are invisible to the internal formula. -/
theorem twist_locally : R.object.LocallyIso (R.twist c).object := fun k => ⟨untwist c R k⟩

end OppRep

namespace Parallel
open Vertex

/-- Isomorphism of diagrams is isomorphism of the associated objects of the topos. -/
theorem object_iso (R S : OppRep K Q) : Nonempty (R.object ≅ S.object) ↔ Nonempty (R ≅ S) :=
  ⟨fun ⟨d⟩ => ⟨(linearQuiverEquivalence K Q).inverse.preimageIso d⟩,
    fun ⟨d⟩ => ⟨(fromEdges K Q).mapIso d⟩⟩

/-- Leave the first edge alone and scale the second. -/
def second (c : Kˣ) : ∀ {i j : Vertex Bool}, (i ⟶ j) → Kˣ
  | _, _, .edge false => 1
  | _, _, .edge true => c

theorem pencil_twist (a : K) (c : Kˣ) : Nonempty (pencil (c * a) ≅ (pencil a).twist (second c)) := by
  have h : ∀ {i j : Vertex Bool} (e : i ⟶ j) (x : (pencil a).V j),
      (pencil (c * a)).arrow e x = ((pencil a).twist (second c)).arrow e x := by
    rintro _ _ (_|_) x
    · exact (one_smul K (x : K)).symm
    · exact mul_smul (c : K) a (x : K)
  exact ⟨{
    hom := ⟨fun _ => LinearMap.id, fun e x => h e x⟩
    inv := ⟨fun _ => LinearMap.id, fun e x => (h e x).symm⟩
    hom_inv_id := OppRep.Hom.ext fun _ _ => rfl
    inv_hom_id := OppRep.Hom.ext fun _ _ => rfl }⟩

theorem pencil_locally (a b : K) :
    (pencil a).object.LocallyIso (pencil b).object ↔ (a = 0 ↔ b = 0) := by
  constructor
  · -- Compare the components at the source and on the second copy of the target.
    have half {a b : K} (h : (pencil a).object.LocallyIso (pencil b).object) (z : a = 0) :
        b = 0 := by
      obtain ⟨d⟩ := h source
      let x : (slice (pathSite (Vertex Bool)) source).Obj := ⟨source, .nil⟩
      let y : (slice (pathSite (Vertex Bool)) source).Obj := ⟨target, (edge true).toPath⟩
      let u : (slice (pathSite (Vertex Bool)) source).Hom y x := ⟨(edge true).toPath, rfl⟩
      let s : K ≃ₗ[K] K := Linear.isoAt d x
      let t : K ≃ₗ[K] K := Linear.isoAt d y
      have n : t (a * 1) = b * s 1 := by
        have e := d.hom.natural u (1 : K)
        have ha := oneEdge K _ (pencil a) (edge true) (1 : K)
        have hb := oneEdge K _ (pencil b) (edge true) (s 1)
        exact (congrArg t ha).symm.trans (e.trans hb)
      rw [z, zero_mul, map_zero] at n
      exact (mul_eq_zero.mp n.symm).resolve_right (s.map_ne_zero_iff.mpr one_ne_zero)
    exact fun h => ⟨half h, half h.symm⟩
  · intro h
    by_cases ha : a = 0
    · rw [ha, h.mp ha]
      exact .refl _
    · let c : Kˣ := .mk0 (b * a⁻¹) (mul_ne_zero (mt h.mpr ha) (inv_ne_zero ha))
      have hb : c * a = b := inv_mul_cancel_right₀ ha b
      obtain ⟨d⟩ := pencil_twist a c
      rw [hb] at d
      exact (OppRep.twist_locally _ _).trans
        (Linear.locally_of_iso ((fromEdges K _).mapIso d)).symm

/-- Internally only the vanishing of the parameter can be detected. -/
theorem pencil_formula (a b : K) :
    Holds (eval isomorphic (isoEnv (pencil a).object (pencil b).object)) ↔ (a = 0 ↔ b = 0) :=
  (iso_formula _ _).trans (pencil_locally a b)

theorem pencil_global (a b : K) :
    Nonempty ((pencil a).object ≅ (pencil b).object) ↔ a = b :=
  (object_iso _ _).trans pencil_iso

/-- The matrix of the formula has a global witness only for equal parameters. -/
theorem pencil_witness (a b : K) :
    (∃ f h, Holds (eval inversePair
      (pairEnv (A := (pencil a).object) (B := (pencil b).object) f h))) ↔ a = b :=
  (global_witness _ _).trans (pencil_global a b)

/-- Two members meet every internal class, while the global classes are indexed by `K`. -/
theorem pencil_classes (a : K) :
    Holds (eval isomorphic (isoEnv (pencil a).object (pencil 0).object)) ∨
    Holds (eval isomorphic (isoEnv (pencil a).object (pencil 1).object)) := by
  rw [pencil_formula, pencil_formula]
  by_cases h : a = 0 <;> simp [h]

/-- Complex parameters 1 and 2 give internally isomorphic objects that are not globally
isomorphic. Parameters 0 and 1 are separated already by the internal formula. -/
theorem pencil_tests :
    (Holds (eval isomorphic (isoEnv (pencil (1 : ℂ)).object (pencil (2 : ℂ)).object)) ∧
      ¬ Nonempty ((pencil (1 : ℂ)).object ≅ (pencil (2 : ℂ)).object) ∧
      ¬ ∃ f h, Holds (eval inversePair
        (pairEnv (A := (pencil (1 : ℂ)).object) (B := (pencil (2 : ℂ)).object) f h))) ∧
    ¬ Holds (eval isomorphic (isoEnv (pencil (0 : ℂ)).object (pencil (1 : ℂ)).object)) := by
  rw [pencil_formula, pencil_formula, pencil_global, pencil_witness]
  norm_num

#print axioms OppRep.twist_locally
#print axioms pencil_formula
#print axioms pencil_global
#print axioms pencil_tests
end Parallel
end
end ToposProof.Representations
