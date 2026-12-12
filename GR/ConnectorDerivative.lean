import GR.IntrinsicConnection

/-!
# Covariant derivative by differentiating a section

The connector takes the tangent of a section back to a section. This
definition works on an arbitrary space with a connector. The comparison
identifies the resulting operation with the usual covariant derivative
and relates the double-path metric law to metric compatibility for fields.
-/
noncomputable section
namespace GR.Synthetic
open Fan VectorField GR.Smooth
open scoped ContDiff Manifold
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage}

def Connector.derivative (K : Connector X) (v w : VectorField X) : VectorField X where
  sectionMap := K.map.comp ((T.map w.sectionMap).comp v.sectionMap)
  foot x := by
    refine (K.covers (w.sectionMap.app (v.sectionMap.app x))).trans ?_
    exact (congrArg (T.projection X).app (w.foot (v.sectionMap.app x))).trans (v.foot x)

theorem Connector.related {K : Connector X} {L : Connector Y}
    {f : Morph X Y} (e : (T.map f).comp K.map = L.map.comp (T.map (T.map f)))
    {v w : VectorField X} {v' w' : VectorField Y}
    (h : v.Related v' f) (k : w.Related w' f) :
    (K.derivative v w).Related (L.derivative v' w') f := by
  intro A x
  change ((T.map f).comp K.map).app (w.sectionMap.app (v.sectionMap.app x)) = _
  rw [e]
  exact congrArg L.map.app ((k (v.sectionMap.app x)).trans (congrArg w'.sectionMap.app (h x)))

namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}
    (Γ : I → I → I → Functions U) (v w : VectorField (openSpace U))

omit [DecidableEq I] in
theorem second_field (x : Pt U A) :
    second (w.sectionMap.app (v.sectionMap.app x)) =
      fun i => (components U w i).val A x := by
  funext i
  exact path_const (v.value x) (components U w i)

omit [DecidableEq I] in
theorem mixed_field (x : Pt U A) (i : I) :
    mixed (w.sectionMap.app (v.sectionMap.app x)) i =
    (v.operate (components U w i)).val A x := rfl

omit [DecidableEq I] in
theorem first_field (x : Pt U A) :
    first (w.sectionMap.app (v.sectionMap.app x)) = fun i => (components U v i).val A x := by
  funext i
  exact congrArg (fun y : Pt U A.tangent => (y.val i).snd) (w.foot (v.sectionMap.app x))

theorem derivative_components :
    components U ((connect Γ).derivative v w) =
    LocalFields.nabla diff Γ (components U v) (components U w) := by
  funext a
  apply Subtype.ext
  funext A x
  let z := w.sectionMap.app (v.sectionMap.app x)
  have hx : base z = x := (congrArg (T.projection (openSpace U)).app
    (w.foot (v.sectionMap.app x))).trans (v.foot x)
  change result Γ z a = read x (LocalFields.nabla diff Γ (components U v) (components U w) a)
  unfold result
  rw [hx, first_field, second_field, mixed_field, coordinates]
  change read x (∑ i, components U v i * diff i (components U w a)) + _ = _
  simp only [LocalFields.nabla, Connection.nabla, PerfectPairing.gram, map_sum, map_add,
    map_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change read x (components U v i) * read x (components U w j) * read x (Γ a i j) = _
  ring

end Grid

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) (v w : VectorField (glued I M))

theorem derivative_local (p : M) :
    localField ((connection g).derivative v w) p =
    (Grid.connect (U:=Smooth.Manifold.patch I p) ((fromPaths g).gamma p)).derivative
      (localField v p) (localField w p) := by
  let K := Grid.connect (U:=Smooth.Manifold.patch I p) ((fromPaths g).gamma p)
  have e : (T.map (into I p)).comp K.map =
      (connection g).map.comp (T.map (T.map (into I p))) :=
    Morph.ext fun _ z => (local_connection g p z).symm
  exact (local_unique _ _ _ (Connector.related e (local_related v p) (local_related w p))).symm

theorem derivative_match :
    vectorFields I M ((connection g).derivative v w) =
      (fromPaths g).covariant (vectorFields I M v) (vectorFields I M w) := by
  apply Subtype.ext
  funext p
  change components _ (localField ((connection g).derivative v w) p) = _
  rw [derivative_local]
  exact Grid.derivative_components _ _ _

theorem derivative_ordinary :
    manifoldFields I M ((connection g).derivative v w) =
      (ordinaryMetric I M g).covariant (manifoldFields I M v) (manifoldFields I M w) := by
  let P := presentation I M
  apply P.vector.injective
  have a (u : VectorField (glued I M)) : P.vector (manifoldFields I M u) = vectorFields I M u :=
    P.vector.apply_symm_apply _
  have b : P.geometry (ordinaryMetric I M g) = fromPaths g := P.geometry.apply_symm_apply _
  rw [a, ← P.preserve_covariant, b, a, a, derivative_match]

end Spacetime
end GR.Synthetic
