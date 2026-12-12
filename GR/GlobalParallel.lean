import GR.LocalParallel

/-!
# Global parallel transport on curves crossing arbitrarily many charts

A chart-sized interval works for every initial time and vector in it.
Gluing therefore gives a solution over the entire connected time
domain. The resulting bijections obey the groupoid laws.
-/
noncomputable section
namespace GR.Synthetic.Motion
open Fan GR.Evolution Set
open scoped ContDiff _root_.Manifold
universe u
variable {X : Space.{u}} {J : Set ℝ} {o : IsOpen J}
  {c : LineOf o X} {K : Connector X} {x : ℝ → X.obj body} {a b d : ℝ}

theorem Fields.from_initial (tr : Transportable K c) (p : Presents c x)
    (m : a ∈ J) (q : Over X x a) :
    ∃ v : ∀ t, Over X x t, v a = q ∧ Fields K x v c := by
  classical
  let y : Fibre c m := ⟨q.val,q.property.trans (p _ m).symm⟩
  let w := tr.extend m y
  let v (t : ℝ) : Over X x t :=
    if h : t ∈ J then ⟨w.val.app (instant o h),(w.property _).trans (p t h)⟩
    else zeroPath (x t)
  have k (t : ℝ) (h : t ∈ J) : w.val.app (instant o h) = (v t).val := by
    unfold v
    erw [dite_eq_left h]
  exact ⟨v,Subtype.ext ((k _ m).symm.trans (congrArg Subtype.val (tr.initial m y))),
    p,w,tr.parallel m y,k⟩

variable (sep : ProbeSeparated X) (tr : ChartTransport K)
  (s : SmoothPath X J x) (opn : IsOpen J) (con : IsPreconnected J)

include s opn in
theorem parallel_regular : (parallelLaw sep tr J x).Regular := by
  intro t ht
  obtain ⟨D,m,c,p⟩ := s.around opn ht
  refine ⟨D,m,?_⟩
  intro b hb q
  obtain ⟨v,e,h⟩ := Fields.from_initial (tr c D.connected) p hb q
  exact ⟨⟨v,fun _ r => ⟨_,D.opened,r,c,h⟩⟩,e⟩

def FullTransport (K : Connector X) (J : Set ℝ) (x : ℝ → X.obj body) :=
  ∀ ⦃a : ℝ⦄ (_m : a ∈ J) (q : Over X x a),
    ∃ v : ∀ t, Over X x t, v a = q ∧ (∀ t ∈ J, ParallelAt K x v t) ∧
      ∀ w, w a = q → (∀ t ∈ J, ParallelAt K x w t) → ∀ t ∈ J, w t = v t

include sep tr s opn con in
theorem full_transport : FullTransport K J x := by
  intro a m q
  obtain ⟨v,e,h⟩ := Law.global_exists (parallel_regular sep tr s opn) con m q
  refine ⟨v,e,h,?_⟩
  intro w k r
  exact (parallelLaw sep tr J x).unique ⟨J,opn,con,Subset.rfl⟩
    (v:=w) (w:=v) r h m (k.trans e.symm)

namespace FullTransport
variable (h : FullTransport K J x) (m : a ∈ J) (n : b ∈ J) (r : d ∈ J)

def extend (h : FullTransport K J x) (m : a ∈ J) (q : Over X x a) := (h m q).choose

theorem initial (q : Over X x a) : h.extend m q a = q := (h m q).choose_spec.1

theorem horizontal (q : Over X x a) (t : ℝ) (ht : t ∈ J) : ParallelAt K x (h.extend m q) t :=
  (h m q).choose_spec.2.1 t ht

include n in
theorem determined {v : ∀ t, Over X x t} (k : ∀ t ∈ J, ParallelAt K x v t) :
    h.extend m (v a) b = v b := ((h m _).choose_spec.2.2 v rfl k b n).symm

def carry (h : FullTransport K J x) (m : a ∈ J) (n : b ∈ J) :
    Over X x a ≃ Over X x b where
  toFun q := h.extend m q b
  invFun q := h.extend n q a
  left_inv q := (h.determined n m (h.horizontal m q)).trans (h.initial m q)
  right_inv q := (h.determined m n (h.horizontal n q)).trans (h.initial n q)

theorem identity (h : FullTransport K J x) : h.carry m m = Equiv.refl _ :=
  Equiv.ext (h.initial m)

theorem compose (h : FullTransport K J x) :
    (h.carry m n).trans (h.carry n r) = h.carry m r :=
  Equiv.ext fun q => h.determined n r (h.horizontal m q)

end FullTransport

open Spacetime
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem manifold_transport (g : MetricTensor (glued I M)) {y : ℝ → (glued I M).obj body}
    (path : SmoothPath (glued I M) J y) (op : IsOpen J) (c : IsPreconnected J) :
    FullTransport (connection g) J y :=
  full_transport (probe_separated I M) (fun {_ _} z => spacetime_transport g z) path op c

end GR.Synthetic.Motion
