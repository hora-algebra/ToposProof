import gravity.DiskPaths

/-! A path along a coordinate axis of the disk is read by substituting
the corresponding projection of the algebra of the block. -/
namespace ToposProof.Gravity.Disk
open GR.Synthetic GR.Synthetic.Formal TrivSqZeroExt
open scoped Classical DualNumber
noncomputable section
universe u
variable (L : Block) {A B : Stage} {X : Space.{u}}

theorem ray_map (φ : Arrow A B) (i : L.Slot) :
    (L.ray B i).comp (L.map φ) = φ.tangent.comp (L.ray A i) :=
  by
    apply Arrow.ext
    intro x
    change (L.ray B i).hom ((L.map φ).hom x) = φ.tangent.hom ((L.ray A i).hom x)
    rw [Arrow.tangent_apply]
    exact TrivSqZeroExt.ext ((L.origin _ _ _).trans ((L.base_map _ _).trans
      (congrArg φ.hom (L.origin _ _ _).symm))) (L.slope_map _ _ i)

theorem ray_base (A : Stage) (i : L.Slot) :
    (L.ray A i).comp (L.includeConst A) = includeBase A := by
  apply Arrow.ext
  intro x
  exact TrivSqZeroExt.ext ((L.origin A _ i).trans (L.base_const _)) (L.slope_const _ _)

def ray (i : L.Slot) : Hom delta (W L) where
  app d := pack L (fun j => if i = j then inc.app d else 0) (by
    intro j k
    dsimp only
    split_ifs <;> first | exact Formal.square d | exact zero_mul _ | exact mul_zero _)
  natural φ d := by
    apply ext
    intro j
    rw [← (coordinate L j).natural,coord_pack,coord_pack]
    split <;> rfl

theorem axis_coordinate (i j : L.Slot) (d : Delta.obj A) :
    (coordinate L j).app ((ray L i).app d) = if i = j then inc.app d else 0 := rfl

theorem ray_param (A : Stage) (i j : L.Slot) :
    (L.ray A i).hom (L.parameter A j) = if i = j then ε else 0 := by
  apply TrivSqZeroExt.ext
  · rw [L.origin, L.base_param]
    split <;> rfl
  · change L.slope A (L.parameter A j) i = _
    rw [L.slope_param]
    unfold GR.axis
    split <;> rfl

theorem ray_generic (A : Stage) (i : L.Slot) :
    (W L).space.map (L.ray A i) ((sample (raw L)).app (generic L A)) =
      (ray L i).app ((sample D).app (genericInf A)) := by
  apply ext
  intro j
  rw [axis_coordinate]
  apply Sample.ext
  intro U φ
  change φ.hom ((L.ray A i).hom (L.parameter A j)) = _
  rw [ray_param]
  split
  · rfl
  · exact map_zero φ.hom

def restrict (i : L.Slot) (X : Space.{u}) : Morph (members L X) (exponential Delta X) where
  app z := {
    app φ t := z.app φ ((ray L i).app t)
    natural φ ψ t := (z.natural φ ψ ((ray L i).app t)).trans
      (congrArg (z.app _) ((ray L i).natural ψ t)) }
  natural _ _ := rfl

theorem observed (s : IsSheaf X) (i : L.Slot) (z : (members L X).obj A)
    (U : Test) (φ : Arrow A U.alg) :
    ((sheafPaths s).hom.app ((restrict L i X).app z)).val U φ =
      X.map (L.ray U.alg i) (((disks L s).hom.app z).val U φ) := by
  let x := z.app ((L.includeConst U.alg).comp φ) ((sample (raw L)).app (generic L U.alg))
  let y := z.app ((includeBase U.alg).comp φ) ((ray L i).app ((sample D).app (genericInf U.alg)))
  have e : X.map (L.ray U.alg i) x = y := by
    have h := z.natural ((L.includeConst U.alg).comp φ) (L.ray U.alg i)
      ((sample (raw L)).app (generic L U.alg))
    have b : (L.ray U.alg i).comp ((L.includeConst _).comp φ) =
        (includeBase U.alg).comp φ :=
      congrArg (fun k => k.comp φ) (ray_base L U.alg i)
    rw [b,ray_generic] at h
    exact h
  change X.map (Arrow.id _) y = X.map _ (X.map (Arrow.id _) x)
  rw [X.identity, X.identity, e]

theorem restrict_inject (i : L.Slot) (x : (jet L X).obj A) :
    (restrict L i (complete X)).app ((inject L X).app x) =
      (pathUnit X).app (X.map (L.ray A i) x) := by
  let s : IsSheaf (complete X) := complete_sheaf X
  let y := (unitMap X).app (A := L.extend A) x
  let w := X.map (L.ray A i) x
  apply ((sheafPaths s).component A).injective
  change (sheafPaths s).hom.app _ = (sheafPaths s).component A
    (((sheafPaths s).component A).symm ((sample (T (complete X))).app ((unitMap X).app w)))
  rw [Equiv.apply_symm_apply]
  apply Sample.ext
  intro U φ
  rw [observed]
  have e : (disks L s).hom.app ((inject L X).app x) =
      (sample (jet L (complete X))).app y :=
    ((disks L s).component A).apply_symm_apply _
  rw [e]
  change (complete X).map _ ((complete X).map (L.map φ) y) =
    (complete X).map φ.tangent ((unitMap X).app w)
  rw [← (complete X).composition,ray_map,(complete X).composition]
  exact congrArg ((complete X).map φ.tangent) ((unitMap X).natural (L.ray A i) x)

end
end ToposProof.Gravity.Disk
