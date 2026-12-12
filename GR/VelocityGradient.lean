import GR.IntrinsicBalance
import GR.FlowKinematics

/-!
# The velocity gradient as an endomorphism of infinitesimal paths

The connector acts on the section evaluated at a path. Its value on
the velocity is acceleration. Its trace in all tangent frames is the
expansion of the congruence.
-/
noncomputable section
namespace GR.Synthetic
open Fan GR.Smooth VectorField
open scoped ContDiff _root_.Manifold
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage}

def Connector.gradient (K : Connector X) (u : VectorField X)
    {x : X.obj A} (w : TangentAt X x) : TangentAt X x :=
  ⟨K.map.app (u.sectionMap.app w.val),
    (K.covers _).trans ((congrArg (T.projection X).app (u.foot w.val)).trans w.property)⟩

theorem Connector.gradient_related {K : Connector X} {L : Connector Y}
    {f : Morph X Y} (e : (T.map f).comp K.map = L.map.comp (T.map (T.map f)))
    {u : VectorField X} {v : VectorField Y} (h : u.Related v f)
    {x : X.obj A} (w : TangentAt X x) :
    push f (K.gradient u w) = L.gradient v (push f w) := by
  apply Subtype.ext
  exact (congrArg (fun a => a.app (u.sectionMap.app w.val)) e).trans
    (congrArg L.map.app (h w.val))

theorem Connector.gradient_value (K : Connector X) (u v : VectorField X) (x : X.obj A) :
    K.gradient u (v.value x) = (K.derivative v u).value x := rfl

variable {I : Type} [Fintype I] [DecidableEq I]

theorem Grid.gradient_read {U : Domain I} (Γ : I → I → I → Functions U)
    (u : VectorField (openSpace U)) {x : Pt U A} (w : TangentAt (openSpace U) x) (a : I) :
    coords x ((connect Γ).gradient u w) a =
      ∑ i, coords x w i * read x (Connection.nabla Synthetic.diff Γ i (components U u) a) := by
  let z := u.sectionMap.app w.val
  have hx : base z = x := (congrArg (T.projection (openSpace U)).app
    (u.foot w.val)).trans w.property
  have h1 : first z = coords x w := by
    funext i
    exact congrArg (fun y : Pt U A.tangent => (y.val i).snd) (u.foot w.val)
  have h2 : second z = fun i => read x (components U u i) :=
    funext fun i => path_const w (components U u i)
  have h3 : mixed z a = ∑ i, coords x w i * read x (Synthetic.diff i (components U u a)) :=
    path_slope w (components U u a)
  change result Γ z a = _
  rw [result,hx,h1,h2,h3]
  simp only [Connection.nabla,PerfectPairing.gram,map_add,map_sum,map_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace Spacetime
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {p : M}
  (g : MetricTensor (glued I M)) (u : VectorField (glued I M))

def velocityMatrix (z : Here I p A) (a i : I) :=
  Grid.read z (Connection.nabla Synthetic.diff ((fromPaths g).gamma p) i
    ((vectorFields I M u).val p) a)

theorem gradient_frame (z : Here I p A) (w : TangentAt (glued I M) ((into I p).app z)) (a : I) :
    (localFrame z).basis ((connection g).gradient u w) a =
      ∑ i, (localFrame z).basis w i * velocityMatrix g u z a i := by
  obtain ⟨b,rfl⟩ := (push_bijective z).surjective w
  have e (v : TangentAt (chartSpace I p) z) :
      (localFrame z).basis (push (into I p) v) = coords z v :=
    congrArg (coords z) ((tangentChart z).symm_apply_apply v)
  rw [← Connector.gradient_related (chartK_intertwines g p) (local_related u p),e,e]
  exact Grid.gradient_read (U:=Smooth.Manifold.patch I p) ((fromPaths g).gamma p) (localField u p) b a

def chartExpansion (p : M) : Functions (Smooth.Manifold.patch I p) :=
  Flow.expansion Synthetic.diff ((fromPaths g).gamma p) ((vectorFields I M u).val p)

theorem expansion_trace (z : Here I p A) :
    HasTrace ((connection g).gradient u (x:=(into I p).app z))
      (Grid.read z (chartExpansion g u p)) := by
  unfold chartExpansion Flow.expansion
  erw [map_sum]
  exact (localFrame z).trace_matrix (glued_fans I M) _ (velocityMatrix g u z)
    (gradient_frame g u z)

end Spacetime
end GR.Synthetic
