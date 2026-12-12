import GR.GlobalParallel

/-!
# Global transport is an isometry and respects finite combinations

The conservation law from the connector holds on a neighbourhood of
each time, hence on the whole interval. Surjectivity and separation
by a perfect metric then force linearity without gluing a frame.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan GR.Evolution Set Filter
open scoped ContDiff _root_.Manifold Topology
universe u
variable {X : Space.{u}} {J : Set ℝ} {K : Connector X} {x : ℝ → X.obj body}
  {a b : ℝ} {g : Bilinear X} {v z : ∀ t, Over X x t}

theorem pair_congr {A : Stage} {x y : X.obj A} (e : x = y)
    {p q : TangentAt X x} {r s : TangentAt X y}
    (l : p.val = r.val) (h : q.val = s.val) : g.value p q = g.value r s := by
  subst y
  rw [show p = r from Subtype.ext l,show q = s from Subtype.ext h]

theorem pair_chart {o : IsOpen J} {c : LineOf o X} (co : K.Compatible g) (hz : PairsZero g)
    (con : IsPreconnected J) (h : Fields K x v c) (k : Fields K x z c)
    (m : a ∈ J) (n : b ∈ J) : g.value (v b) (z b) = g.value (v a) (z a) := by
  obtain ⟨p,w,u,r⟩ := h
  obtain ⟨_,q,s,d⟩ := k
  have i (t : ℝ) (j : t ∈ J) :
      g.value (w.atPoint (instant o j)) (q.atPoint (instant o j)) = g.value (v t) (z t) :=
    pair_congr (p t j) (r t j) (d t j)
  exact (i b n).symm.trans ((congrArg (fun f : Functions (time o) => f.val body (instant o n))
    (pairing_constant co hz u s con m)).trans (i a m))

theorem pair_global (sep : ProbeSeparated X) (co : K.Compatible g) (hz : PairsZero g)
    (o : IsOpen J) (con : IsPreconnected J) (h : ∀ t ∈ J, ParallelAt K x v t)
    (k : ∀ t ∈ J, ParallelAt K x z t) (m : a ∈ J) (n : b ∈ J) :
    g.value (v b) (z b) = g.value (v a) (z a) := by
  let f (t : ℝ) := g.value (v t) (z t)
  refine constant_locally (v:=f) (w:=fun _ => f a) o con m rfl ?_ b n
  intro t ht
  obtain ⟨V,l,y,c,h⟩ := h _ ht
  obtain ⟨W,p,j,d,k⟩ := k _ ht
  obtain ⟨B,u,s⟩ := interval_inside (inter_mem (l.mem_nhds y) (p.mem_nhds j))
  have hx := h.cutTo B.opened s
  have hy := k.cutTo B.opened B.sub
  rw [hy.1.unique sep hx.1] at hy
  exact ⟨B.carrier,B.opened.mem_nhds u,fun _ i e _ r =>
    (pair_chart co hz B.connected hx hy i r).trans e⟩

theorem FullTransport.isometry (h : FullTransport K J x)
    (sep : ProbeSeparated X) (co : K.Compatible g) (hz : PairsZero g)
    (o : IsOpen J) (con : IsPreconnected J) (m : a ∈ J) (n : b ∈ J) (q p : Over X x a) :
    g.value (h.carry m n q) (h.carry m n p) = g.value q p := by
  have e := pair_global sep co hz o con (h.horizontal m q) (h.horizontal m p) m n
  rw [h.initial,h.initial] at e
  exact e

open Spacetime GR.PerfectPairing
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

theorem first_linear (g : Bilinear (glued I M)) {A : Stage} {p : (glued I M).obj A}
    (z : TangentAt (glued I M) p) : IsCovector p (fun v => g.value v z) := by
  obtain ⟨q,x,rfl⟩ := representatives p
  have e (v w : TangentAt (glued I M) ((into I q).app x)) :
      g.value v w = form (lower (atMatrix g x) ((localFrame x).basis w)) ((localFrame x).basis v) := by
    rw [← contraction]
    obtain ⟨a,rfl⟩ := (tangentChart x).surjective v
    obtain ⟨b,rfl⟩ := (tangentChart x).surjective w
    simp only [localFrame,Equiv.trans_apply,Equiv.symm_apply_apply]
    exact pairing_at g x a b
  intro L _ h c v
  simp only [e]
  exact (localFrame x).covector _ h c v

theorem carry_linear (g : MetricTensor (glued I M)) {y : ℝ → (glued I M).obj body}
    (h : FullTransport (connection g) J y) (o : IsOpen J) (con : IsPreconnected J)
    (m : a ∈ J) (n : b ∈ J) {L : Type} [Fintype L] (c : L → ℝ) (v : L → Over _ y a) :
    h.carry m n (combine (glued_fan I M body L) c v) =
      combine (glued_fan I M body L) c (fun i => h.carry m n (v i)) := by
  have iso := h.isometry (probe_separated I M) (compatible g).2 (pairs_zero g.val) o con m n
  apply separates g (frames I M)
  intro z
  obtain ⟨q,rfl⟩ := (h.carry m n).surjective z
  rw [iso]
  refine (first_linear g.val q _ c v).trans (Eq.trans ?_
    (first_linear g.val (h.carry m n q) _ c (fun i => h.carry m n (v i))).symm)
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (iso (v i) q).symm

end GR.Synthetic.Motion
