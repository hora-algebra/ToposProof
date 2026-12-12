import GR.IntrinsicTransport
import GR.RealPoints

/-!
# Lifting fields along a curve through an étale map

Transport through several charts uses this lemma on each subinterval.
In the presheaf of chart representatives every curve with represented
time domain already factors through a single chart.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan Set
open scoped ContDiff _root_.Manifold
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {J : Set ℝ} {o : IsOpen J}
  {c : LineOf o X} {K : Connector X} {L : Connector Y} {f : Morph X Y}

def liftAlong (e : Etale f) (c : LineOf o X) (w : Along (f.comp c)) : Along c := by
  let v {A : Stage} (s : (Time o).obj A) := (e.tangent (c.app s)).symm (w.atPoint s)
  have eq {A : Stage} (s : (Time o).obj A) : f.app (v s).val = w.val.app s :=
    congrArg Subtype.val (e.inverse (x:=c.app s) (w.atPoint s))
  refine ⟨⟨fun s => (v s).val,?_⟩,fun s => (v s).property⟩
  intro A B φ s
  apply e.eq_of_fibre (A:=B)
  · exact ((T.projection X).natural φ (v s).val).symm.trans
      ((congrArg (X.map φ) (v s).property).trans ((c.natural φ s).trans (v _).property.symm))
  · change f.app (X.map φ.tangent (v s).val) = f.app (v _).val
    rw [← f.natural,eq,eq]
    exact w.val.natural φ s

theorem lifted (e : Etale f) (w : Along (f.comp c)) : (liftAlong e c w).through f = w :=
  Subtype.ext (Morph.ext fun _ s => congrArg Subtype.val (e.inverse (x:=c.app s) (w.atPoint s)))

theorem Transportable.through (h : Transportable K c) (e : Etale f)
    (eq : (T.map f).comp K.map = L.map.comp (T.map (T.map f))) :
    Transportable L (f.comp c) := by
  intro t m q
  let s := instant o m
  obtain ⟨v,rfl⟩ := (e (c.app s)).surjective q
  let w := h.extend m v
  refine ⟨w.through f,⟨(horizontal_through f e eq).mpr (h.parallel m v),
    congrArg (push f) (h.initial m v)⟩,?_⟩
  rintro z ⟨hz,iz⟩
  have a : Horizontal K (liftAlong e c z) :=
    (horizontal_through f e eq).mp (by rw [lifted]; exact hz)
  have b : (liftAlong e c z).atPoint s = v := by
    apply (e _).injective
    exact (e.inverse (x:=c.app s) (z.atPoint s)).trans iz
  have r := h.determined m a (h.parallel m v) (b.trans (h.initial m v).symm)
  exact (lifted e z).symm.trans (congrArg (Along.through f) r)

open Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] (g : MetricTensor (glued I M))

theorem spacetime_transport (x : LineOf o (glued I M)) (con : IsPreconnected J) :
    Transportable (connection g) x := by
  obtain ⟨p,y,rfl⟩ := probe_chart x
  exact (chart_transport ((fromPaths g).gamma p) y con).through
    (f:=into I p) (fun v => push_bijective v) (chartK_intertwines g p)

theorem local_fall (a : ℝ) (z : (glued I M).obj body.tangent) :
    ∃ J : Set ℝ, ∃ o : IsOpen J, IsPreconnected J ∧ ∃ m : a ∈ J,
      ∃ x : LineOf o (glued I M), FreeFall (connection g) x ∧
        (velocity o x).app (instant o m) = z := by
  obtain ⟨p,w,rfl⟩ := representatives z
  obtain ⟨D,op,con,m,x,h,k,_⟩ := intrinsic_maximal (U:=Smooth.Manifold.patch I p)
    ((fromPaths g).gamma p) a w
  exact ⟨D,op,con,m,(into I p).comp x,(freeFall_through (into I p)
    (fun v => push_bijective v) (chartK_intertwines g p)).mpr h,congrArg (into I p).app k⟩

end GR.Synthetic.Motion
