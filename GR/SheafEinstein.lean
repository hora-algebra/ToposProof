import GR.SheafCurvature

/-!
# The Einstein equation on the sheaf of spacetime plots

All field variables are morphisms of sheaves. The test laws refer to the
chosen formal probes. They involve no components in an atlas. The field
balance itself ranges over all sections of pairs of internal paths.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Spacetime
open scoped ContDiff Manifold
universe u
variable {X : Space.{u}}

structure Geometry (G : MetricField X) where
  connection : Connection X
  leviCivita : connection.LeviCivita G.val
  transport : Transport connection
  ricci : Pairing X
  measured : transport.Ricci G.val ricci
  scalar : FunctionOn X
  contracted : Contraction G.val ricci scalar

def shift (Λ s : FunctionOn X) : FunctionOn X where
  app {A} x := Λ.app x - constants A (A.scalar (1/2)) * s.app x
  natural {A B} φ x := by
    have e : subst φ (constants A (A.scalar (1/2))) = constants B (B.scalar (1/2)) :=
      ((sample Line).natural φ _).trans (congrArg (constants B) (φ.real _))
    change subst φ (_ - _ * _) = _
    rw [map_sub,map_mul,e]
    exact congrArg₂ (·-·) (Λ.natural φ x) (congrArg (_ * ·) (s.natural φ x))

def Einstein (G : MetricField X) (Λ κ : FunctionOn X) (S : Pairing X) : Prop :=
  ∃ d : Geometry G, Balance d.ricci G.val S (shift Λ d.scalar) κ

abbrev Solutions (Λ κ : FunctionOn X) (S : Pairing X) :=
  {z : MetricField X × Section X // Lorentz z.1.val ∧ Observer z.1.val z.2 ∧ Einstein z.1 Λ κ S}

theorem shift_functions (a s : Scalar X) :
    shift (functionOf a) (functionOf s) = functionOf (a - half X * s) := by
  apply (unit_local X).ext line_sheaf
  apply Morph.ext
  intro A x
  change (functionOf a).app ((unitMap X).app x) - constants A (A.scalar (1/2)) *
    (functionOf s).app ((unitMap X).app x) = (functionOf _).app ((unitMap X).app x)
  rw [function_value,function_value,function_value,← map_mul,← map_sub]
  rfl

theorem Geometry.unique {G : MetricField X} (fr : Framed X) (sq : HasSquares X)
    (d e : Geometry G) : d = e := by
  obtain ⟨K,hK,h,r,hr,t,ht⟩ := d
  obtain ⟨L,hL,k,s,hs,w,hw⟩ := e
  have j := K.unique _ L hK hL G.property fr sq
  subst L
  have m := Subsingleton.elim h k
  subst k
  have n := h.ricci_unique G.val (separating _ G.property fr) sq fr hr hs
  subst s
  have p := contraction_unique G.property fr ht hw
  subst w
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def geometryOf (g : MetricTensor (glued I M)) : Geometry (metrics I M g) where
  connection := connectionOf (connection g)
  leviCivita := Connection.of_leviCivita (Spacetime.compatible g)
  transport := transportOf _ (horizontal_exists g)
  ricci := tensorOf (ricciPaths g)
  measured := Transport.ricci_of _ _ _ _ (ricci_measured g)
  scalar := functionOf (scalarPaths g)
  contracted := contraction_of (scalar_contraction g)

@[instance_reducible] def uniqueGeometry (G : MetricField (glued I M)) : Unique (Geometry G) := by
  rw [← Equiv.apply_symm_apply (metrics I M) G]
  exact ⟨⟨geometryOf _⟩,fun _ => Geometry.unique (frames I M) (squares I M) _ _⟩

theorem einstein_iff (g : MetricTensor (glued I M)) (a b : Scalar (glued I M))
    (s : Bilinear (glued I M)) :
    Einstein (metrics I M g) (functionOf a) (functionOf b) (tensorOf s) ↔
      Synthetic.Einstein g a b s := by
  rw [intrinsic_iff,Equation,← balance_iff,← shift_functions]
  constructor
  · rintro ⟨d,h⟩
    have k := Geometry.unique (frames I M) (squares I M) d (geometryOf g)
    subst d
    exact h
  · intro h
    exact ⟨geometryOf g,h⟩

end GR.Synthetic.Formal
