import GR.ConnectorDescent
import GR.ConnectorMetric
import GR.MetricEquiv

/-!
# The intrinsic Levi-Civita connector on a smooth synthetic manifold

The input is only a perfect symmetric pairing of paths. The conclusion is
unique existence of a map T²X → TX over X, specified by flip symmetry and
the pairing slope. The local expression is proved as an evaluation formula.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold Fan
open scoped ContDiff _root_.Manifold
universe u
variable (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem squares : HasSquares (glued I M) := by
  intro A x a b
  obtain ⟨p,t,rfl⟩ := representatives x
  obtain ⟨v,rfl⟩ := (push_bijective t).surjective a
  obtain ⟨w,rfl⟩ := (push_bijective t).surjective b
  exact ⟨(Grid.square v w 0).through (into I p)⟩

theorem frames : Framed (glued I M) := by
  intro A x
  obtain ⟨p,t,rfl⟩ := representatives x
  exact ⟨I,inferInstance,⟨localFrame t⟩⟩

variable {I M} [DecidableEq I] (g : MetricTensor (glued I M))

def pieces : LocalConnectors.{u,0,u} g.val M where
  domain p := chartSpace I p
  leg := into I
  etale _ := push_bijective
  cover := representatives
  tensor := localTensor g.val
  isometry p := pull_isometry (glued_fans I M) (into I p) g.val
  connector p := Grid.connect (U:=Smooth.Manifold.patch I p) ((fromPaths g).gamma p)
  leviCivita p := Grid.leviCivita (g:=localTensor g.val p)
    (h:=(fromPaths g).h p) ((fromPaths g).metric p)
    (q:=(fromPaths g).half p) ((fromPaths g).two p)

def connection : Connector (glued I M) :=
  (pieces g).global g.property (separates g (frames I M)) (squares I M)

theorem compatible : (connection g).LeviCivita g.val :=
  (pieces g).global_lc g.property (separates g (frames I M)) (squares I M)

theorem leviCivita : ∃! K : Connector (glued I M), K.LeviCivita g.val :=
  ⟨connection g,compatible g,fun K h =>
    K.unique g.val _ h (compatible g) g.property (separates g (frames I M)) (squares I M)⟩

theorem local_connection (p : M) {A : Stage} (z : (chartSpace I p).obj A.tangent.tangent) :
    (connection g).map.app ((into I p).app z) =
    (into I p).app (liftPoint (Grid.base z) (Grid.result ((fromPaths g).gamma p) z)) :=
  (pieces g).local_eq g.property (separates g (frames I M)) (squares I M) p z

/-- Naturality under every étale isometry, without a transformation law
for its second derivatives in the hypotheses. -/
theorem isometry_connection {J : Type} [Fintype J] [DecidableEq J] {N : Type*}
    [TopologicalSpace N] [ChartedSpace (J → ℝ) N] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
    (k : MetricTensor (glued J N)) (f : Morph (glued I M) (glued J N))
    (e : Etale f) (h : Isometry f g.val k.val) :
    (T.map f).comp (connection g).map = (connection k).map.comp (T.map (T.map f)) := by
  apply Morph.ext
  intro A z
  let X := glued I M
  let a : TangentAt X ((center X).app z) := ⟨(row X).app z,rfl⟩
  let b : TangentAt X ((center X).app z) := ⟨(col X).app z,(same_center z).symm⟩
  let y : Square a b := ⟨z,rfl,rfl⟩
  exact congrArg Subtype.val (Connector.isometry (compatible g) (compatible k) k.property
    (separates k (frames J N)) (squares J N) e h y)

end GR.Synthetic.Spacetime
