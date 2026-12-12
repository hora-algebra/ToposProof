import GR.SheafDifferential

/-!
# Lifting formal points and tuples to matching probes

Over any formal plot, every parameter point admits a smaller open
with a common probe for the source and target presentations. All legs
of a tuple lift together since the source probe is étale.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth Spacetime Fan
open scoped ContDiff _root_.Manifold
variable {I J K : Type} [Fintype I] [Fintype J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N]
  [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (a : LocalMap (glued I M) (glued J N))

theorem probe_near (W : Test) (x : (glued I M).obj W.alg) (t : Point W.dom) :
    ∃ (V : Domain W.dim) (i : V.carrier ⊆ W.dom.carrier), t.val ∈ V.carrier ∧
      ∃ (U : Domain I) (p : Probe U (glued I M)) (q : Probe U (glued J N)),
        Matches a.act p q ∧ ∃ z : Pt U (W.sub V).alg,
          p.map.app z = (glued I M).map (W.res i) x := by
  obtain ⟨b,y,rfl⟩ := representatives x
  let φ : Arrow (basic (Smooth.Manifold.patch I b)).alg W.alg := classify y.property
  let r := (reductionMap (s:=[]) (t:=W.shape) φ).atPt t
  obtain ⟨U,h,m,q,e⟩ := a.localize (preferred I b) r
  obtain ⟨V,i,l,ψ,k⟩ := shrink (s:=[]) (t:=W.shape) φ h t m
  let z := represent U (W.sub V).alg ψ
  refine ⟨V,i,l,U,(preferred I b).pre (.inc h),q,e,z,?_⟩
  have eq : (includeOpen h).app z = (chartSpace I b).map (W.res i) y := by
    apply Subtype.ext
    funext j
    have g := congrArg (fun f => f.hom (coord (Smooth.Manifold.patch I b) j)) k
    change ψ.hom ((subArrow h).hom (coord _ j)) =
      (W.res i).hom (W.alg.act y.property (coord _ j)) at g
    rw [sub_coord,W.alg.projections] at g
    exact g
  exact (congrArg (into I b).app eq).trans ((into I b).natural _ _).symm

theorem tuple_lift {X Y : Space.{0}} {A : Stage} {f : Morph X Y} (e : Etale f)
    (t : PathTuple Y K A) (x : X.obj A) (h : f.app x = t.atPoint) :
    ∃ z : PathTuple X K A, z.along f = t := by
  obtain ⟨y,v,hv⟩ := t
  change f.app x = y at h
  subst y
  let u (i : K) : TangentAt Y (f.app x) := ⟨v i,hv i⟩
  exact ⟨.of x (fun i => (e.tangent x).symm (u i)),
    PathTuple.ext rfl fun i => congrArg Subtype.val ((e.tangent x).apply_symm_apply (u i))⟩

theorem along_ext [Fintype K] {P : Space.{1}} (s : IsSheaf P)
    {F G : Morph (based (plots I M) K) P}
    (h : ∀ {U : Domain I} (p : Probe U (glued I M)) (q : Probe U (glued J N)),
      Matches a.act p q → ∀ {A : Stage} (z : PathTuple (openSpace U) K A),
        F.app ((tupleUnit _ K).app (z.along p.map)) =
          G.app ((tupleUnit _ K).app (z.along p.map))) : F = G := by
  apply (tuple_local _ K).ext s
  apply formal_ext s
  intro W z
  apply s.glue.local_eq W
  intro t
  obtain ⟨V,i,m,U,p,q,e,x,hx⟩ := probe_near a W z.atPoint t
  obtain ⟨w,hw⟩ := tuple_lift p.etale (z.change (W.res i)) x hx
  refine ⟨V,i,m,?_⟩
  rw [(F.comp _).natural,(G.comp _).natural]
  exact (congrArg (F.comp (tupleUnit _ K)).app hw.symm).trans
    ((h p q e w).trans (congrArg (G.comp (tupleUnit _ K)).app hw))

end GR.Synthetic.Formal
