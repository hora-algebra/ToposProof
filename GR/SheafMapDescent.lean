import GR.SheafOpenGluing
import GR.SheafCorrespondence
import GR.NaturalComparison

/-!
# Maps into a sheaf are fields admitting descent

This allows the action of a locally represented map on real points
to be realized as an actual map of associated sheaves.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
variable {I : Type} [Fintype I] {U V : Domain I} {Z : Space.{1}}
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def mapsInto (Z : Space.{1}) : FieldKind where
  obj X := Morph X Z
  pull _ _ f _ g := g.comp f
  identity _ _ := rfl
  compose _ _ _ _ _ _ _ _ := rfl

theorem map_res (h : V.carrier ⊆ U.carrier) (f : Morph (openSpace U) Z) :
    Z.map ((basic U).res h) (sections U Z f) = sections V Z (f.comp (includeOpen h)) := by
  refine (f.natural _ (genericPoint U)).trans ?_
  exact congrArg f.app (Subtype.ext (funext (sub_coord h)))

theorem glues_maps (s : IsSheaf Z) : (mapsInto Z).Glues := by
  intro I _ U V k m z e
  let a (x : Point U) := sections (V x) Z (z x)
  obtain ⟨w,hw,u⟩ := s.glue (basic U) V k m a (by
    intro x y
    exact (map_res _ (z x)).trans ((congrArg (sections _ Z) (e x y)).trans
      (map_res _ (z y)).symm))
  let f := (sections U Z).symm w
  have eq : sections U Z f = w := (sections U Z).apply_symm_apply _
  refine ⟨f,fun x => (sections _ _).injective ?_,fun g hg => (sections _ _).injective ?_⟩
  · exact (map_res (k x) f).symm.trans
      ((congrArg (Z.map ((basic U).res (k x))) eq).trans (hw x))
  · exact (u (sections U Z g) fun x => (map_res (k x) g).trans
      (congrArg (sections _ _) (hg x))).trans eq.symm

theorem atlas_maps (I : Type) [Fintype I] (M : Type) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] (Z : Space.{1}) :
    AtlasDescent I M (mapsInto Z) := by
  intro z h
  have c : CompatibleMaps (I:=I) (Y:=Z) z := fun p q _ x =>
    congrArg (fun g : Morph (intersection I p q) Z => g.app x) (h p q)
  exact ⟨descend z c,fun _ => rfl,fun w hw => Spacetime.hom_ext fun p => hw p⟩

theorem maps_ready (I : Type) [Fintype I] (M : Type) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] (s : IsSheaf Z) :
    (mapsInto Z).Ready (glued_fans I M) :=
  ready I M _ (glues_maps s) (atlas_maps I M Z)

end GR.Synthetic.Formal
