import GR.SheafMapDescent

/-!
# Local changes of atlas act by genuine isomorphisms of sheaves

A pair of matching probes gives a commuting square at every generalized
point. Maps descending to the same local action agree on all plots.
No diffeomorphism is required to map a whole chart into one chart.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime
open scoped ContDiff _root_.Manifold
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {U : Domain K}
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  {Z : Space.{1}} (a : LocalMap (glued I M) (glued J N))

def onProbe (p : Probe U (glued I M)) : Morph (openSpace U) (plots I M) :=
  (unitMap _).comp p.map

def atlasMap : Morph (plots I M) (plots J N) :=
  extend (complete_sheaf _) (FieldKind.change (maps_ready I M (complete_sheaf (glued J N)))
    (maps_ready J N (complete_sheaf (glued J N))) a (unitMap _))

theorem atlas_matches (p : Probe U (glued I M)) (q : Probe U (glued J N))
    (m : Matches a.act p q) : (atlasMap a).comp (onProbe p) = onProbe q := by
  let g : Morph (glued I M) (plots J N) :=
    FieldKind.change (maps_ready I M (complete_sheaf (glued J N)))
      (maps_ready J N (complete_sheaf (glued J N))) a (unitMap _)
  have e : g.comp p.map = onProbe q :=
    FieldKind.change_spec (maps_ready I M (complete_sheaf (glued J N)))
      (maps_ready J N (complete_sheaf (glued J N))) a (unitMap _) p q m
  exact Morph.ext fun _ x => (extend_value (complete_sheaf _) g (p.map.app x)).trans
    (congrArg (fun f => f.app x) e)

theorem atlas_ext (s : IsSheaf Z) {f g : Morph (plots I M) Z}
    (h : ∀ {K : Type} [Fintype K] {U : Domain K} (p : Probe U (glued I M))
      (q : Probe U (glued J N)), Matches a.act p q → f.comp (onProbe p) = g.comp (onProbe p)) :
    f = g := by
  apply (unit_local _).ext s
  apply (mapsInto Z).test_ext (maps_ready I M s).descent
  intro K _ U p
  apply (mapsInto Z).local_eq (glues_maps s)
  intro x
  obtain ⟨V,k,m,q,e⟩ := a.localize p x
  exact ⟨V,k,m,h _ q e⟩

variable (e : LocalEquiv (glued I M) (glued J N))

theorem atlas_inv :
    (atlasMap e.invMap).comp (atlasMap e.toMap) = Morph.id (plots I M) := by
  apply atlas_ext e.toMap (complete_sheaf _)
  intro K _ U p q m
  change (atlasMap e.invMap).comp ((atlasMap e.toMap).comp (onProbe p)) = onProbe p
  rw [atlas_matches e.toMap p q m,atlas_matches e.invMap q p (e.reverse m)]

def atlasIso : Iso (plots I M) (plots J N) where
  component _ := {
    toFun := (atlasMap e.toMap).app
    invFun := (atlasMap e.invMap).app
    left_inv x := congrArg (fun f => f.app x) (atlas_inv e)
    right_inv y := congrArg (fun f => f.app y) (atlas_inv e.symm) }
  natural := (atlasMap e.toMap).natural

def diffeomorphism (d : M ≃ₘ⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, J → ℝ)⟯ N) :
    Iso (plots I M) (plots J N) := atlasIso (rechart d)

end GR.Synthetic.Formal
