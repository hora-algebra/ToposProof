import GR.SheafTensorDescent

/-!
# All scalar fields on the associated spacetime sheaf

Read an arbitrary sheaf scalar at the generic point of each chart.
Agreement on overlaps is a single test on the generic overlap.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
universe u v
variable {X : Space.{u}} {A : Stage} {J : Type} [Fintype J] {U : Domain J}

def scalarAt (F : FunctionOn X) (W : Test) (x : X.obj W.alg) : W.alg.ring :=
  read W (Arrow.id _) (F.app ((unitMap X).app x))

theorem scalarAt_map (F : FunctionOn X) (W P : Test) (φ : Arrow W.alg P.alg) (x : X.obj W.alg) :
    φ.hom (scalarAt F W x) = scalarAt F P (X.map φ x) := by
  let G := F.comp (unitMap X)
  exact ((G.app x).natural W P (Arrow.id _) φ).trans
    (congrArg (fun b : Sample Line P.alg => b.val P (Arrow.id _)) (G.natural φ x))

theorem scalar_ext {F G : FunctionOn X}
    (h : ∀ (W : Test) (x : X.obj W.alg), scalarAt F W x = scalarAt G W x) : F = G := by
  apply (unit_local X).ext line_sheaf
  apply Morph.ext
  intro A x
  apply Sample.ext
  intro W φ
  have e : R.map φ ((F.comp (unitMap X)).app x) = R.map φ ((G.comp (unitMap X)).app x) := by
    rw [(F.comp _).natural,(G.comp _).natural]
    exact (exactRing W).symm.injective (h W (X.map φ x))
  exact congrArg (fun a : Sample Line W.alg => a.val W (Arrow.id _)) e

theorem scalar_read (a : Scalar X) (W : Test) (x : X.obj W.alg) :
    scalarAt (functionOf a) W x = a.val W.alg x :=
  congrArg (read W (Arrow.id _)) (function_value a x)

def localFunction (F : FunctionOn X) (f : Morph (openSpace U) X) : Morph (openSpace U) Line :=
  realize (U:=U) (scalarAt F (basic U) (f.app (genericPoint U)))

theorem local_eval (F : FunctionOn X) (f : Morph (openSpace U) X) (W : Test) (x : Pt U W.alg) :
    (localFunction F f).app x = scalarAt F W (f.app x) := by
  refine (scalarAt_map F (basic U) W (classify x.property) (f.app (genericPoint U))).trans ?_
  erw [f.natural,reindex_generic]

variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem compatible (F : FunctionOn (glued I M)) :
    CompatibleMaps (fun p => localFunction F (into I p)) := by
  intro p q A z
  have eq : (localFunction F (into I p)).comp (leg I p q) =
      (localFunction F (into I q)).comp (other I p q) := by
    apply (sections _ _).injective
    let D := basic (Smooth.Manifold.common I p q)
    let x := genericPoint (Smooth.Manifold.common I p q)
    exact (local_eval F _ D ((leg I p q).app x)).trans ((congrArg (scalarAt F D) (joined x)).trans
      (local_eval F _ D ((other I p q).app x)).symm)
  exact congrArg (fun g => g.app z) eq

def recoverFunction (F : FunctionOn (glued I M)) : Scalar (glued I M) :=
  (scalarMaps _).symm (descend _ (compatible F))

theorem recover_function_eval (F : FunctionOn (glued I M)) (W : Test) (x : (glued I M).obj W.alg) :
    (recoverFunction F).val W.alg x = scalarAt F W x := by
  obtain ⟨p,z,rfl⟩ := representatives x
  exact local_eval F (into I p) W z

theorem scalar_detect {a b : Scalar (glued I M)}
    (h : ∀ (W : Test) (x : (glued I M).obj W.alg), a.val W.alg x = b.val W.alg x) :
    a = b := by
  apply (scalarMaps _).injective
  apply Spacetime.hom_ext
  intro p
  apply (sections _ _).injective
  exact h (basic (Smooth.Manifold.patch I p)) ((into I p).app (genericPoint _))

def functions (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    Scalar (glued I M) ≃ FunctionOn (glued I M) where
  toFun := functionOf
  invFun := recoverFunction
  left_inv a := scalar_detect fun W x => (recover_function_eval _ W x).trans (scalar_read a W x)
  right_inv F := scalar_ext fun W x => (scalar_read _ W x).trans (recover_function_eval F W x)

end GR.Synthetic.Formal
