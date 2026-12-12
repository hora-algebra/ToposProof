import GR.GluedSpace

/-!
# Microlinear gluing beyond a single chart

Use a nonempty connected diagram whose arrows do not discard any real
reductions. The limit has the reductions induced by the components. A
chart for one member of a matching family then works for every member
and for the unique glued point. Nilpotent thickenings in the fan satisfy
these conditions. Disconnected products need not have a common chart.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth GR.Smooth.Manifold
open scoped ContDiff _root_.Manifold
universe u

variable {A B : Stage} {J E K : Type}

def Arrow.CoversFaces (φ : Arrow A B) : Prop :=
  ∀ a ∈ A.faces, ∃ b ∈ B.faces, b.comp φ.hom = a

theorem covers_reduce (A : Stage) : (reduceBase A).CoversFaces := by
  rintro _ ⟨a,ha,rfl⟩
  exact ⟨a,ha,rfl⟩

structure InfDiagram (F : Diagram J E) : Prop where
  nonempty : Nonempty J
  connected : ∀ P : J → Prop, (∀ e, P (F.src e) ↔ P (F.dst e)) →
    (∃ j, P j) → ∀ j, P j
  covers : ∀ e, (F.hom e).CoversFaces

theorem fan_inf (A : Stage) (K : Type) : InfDiagram (Fan.diagram A K) where
  nonempty := ⟨none⟩
  connected P step h j := by
    have e (k : Option K) : P k ↔ P none := by
      cases k with
      | none => rfl
      | some i => exact step i
    obtain ⟨k,hk⟩ := h
    exact (e j).mpr ((e k).mp hk)
  covers _ := covers_reduce A

namespace Spacetime
variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

def point (x : (glued I M).obj A) (a : A.ring →+* ℝ) (ha : a ∈ A.faces) : M :=
  Quotient.lift (fun z : Σ p : M, Here I p A =>
    (localChart I z.1).symm (fun i => a (z.2.val i)))
    (fun _ _ h => Same.reduced h a ha) x

theorem point_map (φ : Arrow A B) (x : (glued I M).obj A)
    (b : B.ring →+* ℝ) (hb : b ∈ B.faces) :
    point ((glued I M).map φ x) b hb = point x (b.comp φ.hom) (φ.faces b hb) := by
  obtain ⟨p,z,rfl⟩ := representatives x
  rfl

def InChart (p : M) (x : (glued I M).obj A) : Prop :=
  ∃ z : Here I p A, (into I p).app z = x

theorem inChart_iff (p : M) (x : (glued I M).obj A) :
    InChart p x ↔ ∀ (a : A.ring →+* ℝ) (ha : a ∈ A.faces),
      point x a ha ∈ (localChart I p).source := by
  constructor
  · rintro ⟨z,rfl⟩ a ha
    exact (localChart I p).map_target (z.property a ha)
  · obtain ⟨q,z,rfl⟩ := representatives x
    intro h
    let t : Pt (common I q p) A := ⟨z.val, fun a ha => ⟨z.property a ha,h a ha⟩⟩
    exact ⟨_,(joined t).symm⟩

theorem chart_map (p : M) (x : (glued I M).obj A) (φ : Arrow A B) (h : φ.CoversFaces) :
    InChart p x ↔ InChart p ((glued I M).map φ x) := by
  rw [inChart_iff, inChart_iff]
  constructor
  · intro e b hb
    rw [point_map]
    exact e _ _
  · intro e a ha
    obtain ⟨b,hb,rfl⟩ := h a ha
    rw [← point_map φ x b hb]
    exact e b hb

theorem inChart_limit (p : M) (F : Diagram J E) (x : (glued I M).obj F.limit)
    (h : ∀ j, InChart p ((glued I M).map (F.leg j) x)) : InChart p x := by
  rw [inChart_iff]
  rintro _ ⟨j,a,ha,rfl⟩
  exact (point_map (F.leg j) x a ha) ▸ (inChart_iff p _).mp (h j) a ha

variable (I M)

theorem glued_limits (F : Diagram J E) (hf : InfDiagram F) :
    Preserves (glued I M) F := by
  intro x hx
  obtain ⟨j⟩ := hf.nonempty
  obtain ⟨p,y,hy⟩ := representatives (x j)
  have h : ∀ k, InChart p (x k) := by
    refine hf.connected (fun k => InChart p (x k)) ?_ ⟨j,y,hy⟩
    intro e
    rw [← hx e]
    exact chart_map p _ _ (hf.covers e)
  choose f hf' using (show ∀ k, ∃ z : Here I p (F.obj k), (into I p).app z = x k from h)
  have matchf (e : E) :
      (chartSpace I p).map (F.hom e) (f (F.src e)) = f (F.dst e) := by
    apply into_injective p
    rw [← (into I p).natural, hf', hf', hx]
  obtain ⟨z,hz,uniq⟩ := chart_limits (Smooth.Manifold.patch I p) F f matchf
  refine ⟨(into I p).app z, fun k => ?_, ?_⟩
  · rw [(into I p).natural, hz, hf']
  · intro w hw
    obtain ⟨u,rfl⟩ := inChart_limit p F w (fun k => (hw k).symm ▸ h k)
    refine congrArg (into I p).app (uniq u fun k => ?_)
    apply into_injective p
    rw [← (into I p).natural, hw, hf']

theorem glued_fan (A : Stage) (K : Type) :
    Preserves (glued I M) (Fan.diagram A K) :=
  glued_limits I M _ (fan_inf A K)

end Spacetime
end GR.Synthetic
