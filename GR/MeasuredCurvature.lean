import GR.RouteObservation

/-!
# Curvature characterized by transport alone

For fixed a,b,r solve for a vector k whose pairing with every t equals
the mixed observation across every square with sides a,b. Existence here
includes independence of the square. The characterizing property contains
no reference to a chart, basis, coordinate derivative or Lie bracket.
-/
noncomputable section
namespace GR.Synthetic
open Fan
open scoped ContDiff Manifold
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {A : Stage} {x : X.obj A}

namespace Connector
variable (K : Connector X) (h : K.Complete) (g : Bilinear X)

def Measures (a b r k : TangentAt X x) : Prop :=
  ∀ (s : Square a b) (t : TangentAt X x), g.value k t = K.observation h g s r t

theorem measures_unique (sep : Separates g) (sq : HasSquares X)
    {a b r k l : TangentAt X x} (hk : K.Measures h g a b r k) (hl : K.Measures h g a b r l) :
    k = l := by
  obtain ⟨s⟩ := sq x a b
  exact sep k l fun t => (hk s t).trans (hl s t).symm

theorem measures_through (L : Connector Y) (hL : L.Complete)
    (f : Morph X Y) (e : Etale f) (j : Bilinear Y) (iso : Isometry f g j)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f)))
    {a b r k : TangentAt X x} (hk : K.Measures h g a b r k) :
    L.Measures hL j (push f a) (push f b) (push f r) (push f k) := by
  intro s t
  obtain ⟨u,rfl,_⟩ := Square.lift e s
  obtain ⟨v,rfl⟩ := (e x).surjective t
  rw [K.observation_through h g L hL f e j iso eq, iso]
  exact hk u v

end Connector

namespace Grid
variable {I : Type} [Fintype I] [DecidableEq I] {U : Smooth.Domain I} {x : Pt U A}
  (Γ : I → I → I → Functions U) (g : Bilinear (openSpace U))

theorem measures (co : (connect Γ).Compatible g) (a b r : TangentAt (openSpace U) x) :
    (connect Γ).Measures (complete Γ) g a b r
      ((coords x).symm (curvatureVector Γ a b r)) := by
  intro s t
  rw [Bilinear.components, Equiv.apply_symm_apply, observation Γ g co]
  rfl

end Grid

namespace Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  (g : MetricTensor (glued I M)) {p : M}

theorem chart_measures {z : Here I p A} (a b r : TangentAt (chartSpace I p) z) :
    (connection g).Measures (horizontal_exists g) g.val
      (push (into I p) a) (push (into I p) b) (push (into I p) r)
      (push (into I p) ((coords z).symm (Grid.curvatureVector ((fromPaths g).gamma p) a b r))) :=
  (chartK g p).measures_through (Grid.complete _) (localTensor g.val p) (connection g) (horizontal_exists g)
    (into I p) (fun t => push_bijective t) g.val ((pieces g).isometry p)
    (chartK_intertwines g p)
    (Grid.measures _ (localTensor g.val p) ((pieces g).leviCivita p).2 a b r)

variable {x : (glued I M).obj A}

theorem curvature_exists (a b r : TangentAt (glued I M) x) :
    ∃! k, (connection g).Measures (horizontal_exists g) g.val a b r k := by
  obtain ⟨p,z,rfl⟩ := representatives x
  obtain ⟨v,rfl⟩ := (push_bijective z).surjective a
  obtain ⟨w,rfl⟩ := (push_bijective z).surjective b
  obtain ⟨u,rfl⟩ := (push_bijective z).surjective r
  refine ⟨_,chart_measures g v w u,?_⟩
  exact fun _ h => (connection g).measures_unique (horizontal_exists g) _
    (separates g (frames I M)) (squares I M) h (chart_measures g v w u)

def riemann (a b r : TangentAt (glued I M) x) : TangentAt (glued I M) x :=
  (curvature_exists g a b r).choose

theorem measured (a b r : TangentAt (glued I M) x) :
    (connection g).Measures (horizontal_exists g) g.val a b r (riemann g a b r) :=
  (curvature_exists g a b r).choose_spec.1

theorem riemann_chart {z : Here I p A} (a b r : TangentAt (chartSpace I p) z) :
    riemann g (push (into I p) a) (push (into I p) b) (push (into I p) r) =
      push (into I p) ((coords z).symm (Grid.curvatureVector ((fromPaths g).gamma p) a b r)) :=
  (curvature_exists g _ _ _).unique (measured g _ _ _) (chart_measures g a b r)

theorem riemann_isometry {J : Type} [Fintype J] [DecidableEq J] {N : Type v}
    [TopologicalSpace N] [ChartedSpace (J → ℝ) N] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
    (j : MetricTensor (glued J N)) (f : Morph (glued I M) (glued J N))
    (e : Etale f) (h : Isometry f g.val j.val) (a b r : TangentAt (glued I M) x) :
    push f (riemann g a b r) = riemann j (push f a) (push f b) (push f r) :=
  (curvature_exists j _ _ _).unique
    ((connection g).measures_through (horizontal_exists g) g.val (connection j) (horizontal_exists j)
      f e _ h (isometry_connection g j f e h) (measured g a b r)) (measured j _ _ _)

end Spacetime
end GR.Synthetic
