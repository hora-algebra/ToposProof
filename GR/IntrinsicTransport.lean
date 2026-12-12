import GR.IntrinsicGeodesic

/-!
# Transport defined by initial data alone

Any tangent vector at any instant admits exactly one horizontal
extension on the given interval. This property defines reversible
transport and is invariant under étale changes of coordinates.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan Set
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {J : Set ℝ} {o : IsOpen J}
  {c : LineOf o X} {K : Connector X} {L : Connector Y} {f : Morph X Y}
  {a b d : ℝ} (m : a ∈ J) (n : b ∈ J) (r : d ∈ J)

abbrev Fibre (c : LineOf o X) {a : ℝ} (m : a ∈ J) := TangentAt X (c.app (instant o m))

def Transportable (K : Connector X) (c : LineOf o X) : Prop :=
  ∀ ⦃a : ℝ⦄ (m : a ∈ J) (q : Fibre c m),
    ∃! w : Along c, Horizontal K w ∧ w.atPoint (instant o m) = q

namespace Transportable
variable (h : Transportable K c)

def extend (h : Transportable K c) (m : a ∈ J) (q : Fibre c m) :=
  (h m q).choose

theorem parallel (q : Fibre c m) : Horizontal K (h.extend m q) := (h m q).choose_spec.1.1

theorem initial (q : Fibre c m) : (h.extend m q).atPoint (instant o m) = q :=
  (h m q).choose_spec.1.2

include h in
theorem determined {w z : Along c} (hw : Horizontal K w) (hz : Horizontal K z)
    (e : w.atPoint (instant o m) = z.atPoint (instant o m)) : w = z :=
  (h m _).unique ⟨hw,e⟩ ⟨hz,rfl⟩

theorem restart (h : Transportable K c) {w : Along c} (hw : Horizontal K w) :
    h.extend m (w.atPoint (instant o m)) = w :=
  h.determined m (h.parallel m _) hw (h.initial m _)

def carry (h : Transportable K c) (m : a ∈ J) (n : b ∈ J) : Fibre c m ≃ Fibre c n where
  toFun q := (h.extend m q).atPoint (instant o n)
  invFun q := (h.extend n q).atPoint (instant o m)
  left_inv q := by dsimp only; rw [h.restart n (h.parallel m _),h.initial]
  right_inv q := by dsimp only; rw [h.restart m (h.parallel n _),h.initial]

theorem identity (h : Transportable K c) : h.carry m m = Equiv.refl _ :=
  Equiv.ext (h.initial m)

theorem compose (h : Transportable K c) :
    (h.carry m n).trans (h.carry n r) = h.carry m r := by
  apply Equiv.ext
  intro q
  exact congrArg (fun w : Along c => w.atPoint (instant o r)) (h.restart n (h.parallel m q))

theorem isometry (h : Transportable K c) {g : Bilinear X} (co : K.Compatible g)
    (hz : PairsZero g) (con : IsPreconnected J) (q p : Fibre c m) :
    g.value (h.carry m n q) (h.carry m n p) = g.value q p := by
  have e := pairing_constant co hz (h.parallel m q) (h.parallel m p) con m
  rw [h.initial,h.initial] at e
  exact congrArg (fun a : Functions (time o) => a.val body (instant o n)) e

end Transportable

variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

theorem chart_transport (Γ : Symbols U) (x : LineOf o (openSpace U)) (con : IsPreconnected J) :
    Transportable (Grid.connect Γ) x := by
  intro t ht q
  obtain ⟨v,e,h⟩ := parallel_exists Γ (track x) o con ht (coords _ q)
  let w := liftField x (h.smooth o)
  have a : EqOn w.field v J := liftField_eq _ _
  have hw : Horizontal (Grid.connect Γ) w := by
    apply (horizontal_equation Γ w).mpr
    intro s hs
    rw [a hs]
    exact (h s hs).congr_of_eventuallyEq (a.eventuallyEq_of_mem (o.mem_nhds hs))
  have i : w.atPoint (instant o ht) = q :=
    (coords _).injective (((w.field_eq ht).symm.trans (a ht)).trans e)
  refine ⟨w,⟨hw,i⟩,?_⟩
  rintro z ⟨hz,iz⟩
  have b : z.field t = w.field t := by rw [z.field_eq ht,w.field_eq ht,iz,i]
  exact Along.field_ext (Parallel.unique o con ht ((horizontal_equation Γ z).mp hz)
    ((horizontal_equation Γ w).mp hw) b)

theorem carry_components (Γ : Symbols U) (x : LineOf o (openSpace U)) (con : IsPreconnected J)
    (q : Fibre x m) : coords _ ((chart_transport Γ x con).carry m n q) =
      transport Γ (track x) o con m n (coords _ q) := by
  let h := chart_transport Γ x con
  let w := h.extend m q
  have e := transport_spec Γ (track x) o con m n ((horizontal_equation Γ w).mp (h.parallel m q))
  rw [w.field_eq m,w.field_eq n,show w.atPoint (instant o m) = q from h.initial m q] at e
  exact e.symm

end GR.Synthetic.Motion
