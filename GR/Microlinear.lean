import GR.FullCharts
import GR.StageLimits

/-!
# Infinitesimal gluing by preservation of limits

We prove a stronger, stage-level preservation statement for the objects
used here. For any diagram of the test algebras, a compatible family
of points extends uniquely across its limit. This includes finite diagrams
of nilpotent extensions over a common base with the reduction maps included.
The result concerns limits computed in the category of the chosen stages.
-/

noncomputable section
namespace GR.Synthetic

universe u v
variable {I J E : Type} {X : Space.{u}} {Y : Space.{v}}

def Preserves (X : Space.{u}) (F : Diagram J E) : Prop :=
  ∀ (x : ∀ j, X.obj (F.obj j)),
    (∀ e, X.map (F.hom e) (x (F.src e)) = x (F.dst e)) →
    ∃! y : X.obj F.limit, ∀ j, X.map (F.leg j) y = x j

def PreservesLimits (X : Space.{u}) : Prop :=
  ∀ {J E : Type} (F : Diagram J E), Preserves X F

theorem representable_limits (A : Stage) : PreservesLimits (representable A) := by
  intro J E F x h
  exact F.isLimit (S:=A) ⟨x,h⟩

theorem Iso.preserves (e : Iso X Y) {F : Diagram J E} (h : Preserves X F) :
    Preserves Y F := by
  intro x hx
  let a := fun j => (e.component (F.obj j)).symm (x j)
  have ha : ∀ i, X.map (F.hom i) (a (F.src i)) = a (F.dst i) := by
    intro i
    simp only [a, e.backwards, hx]
  obtain ⟨v, hv, uniq⟩ := h a ha
  refine ⟨e.component F.limit v, fun j => ?_, ?_⟩
  · rw [e.natural, hv]
    exact Equiv.apply_symm_apply _ _
  · intro w hw
    have eq : (e.component F.limit).symm w = v :=
      uniq _ fun j => by rw [e.backwards, hw]
    rw [← eq, Equiv.apply_symm_apply]

theorem chart_limits [Fintype I] (U : Smooth.Domain I) : PreservesLimits (openSpace U) :=
  fun F => (chartIso U).preserves (representable_limits _ F)

theorem line_limits : PreservesLimits Line := by
  intro J E F x hx
  exact ⟨⟨x,hx⟩, fun _ => rfl, fun _ h => F.joint h⟩

theorem nil_limits : PreservesLimits D := by
  intro J E F x hx
  let z : F.limit.ring := ⟨fun j => (x j).val, fun e => congrArg Subtype.val (hx e)⟩
  have nil : z*z = 0 := F.joint fun j => (x j).property
  exact ⟨⟨z,nil⟩, fun _ => rfl, fun _ h => Subtype.ext
    (F.joint fun j => congrArg Subtype.val (h j))⟩

theorem vector_limits (I : Type) : PreservesLimits (vectors I) := by
  intro J E F x hx
  refine ⟨fun i => ⟨fun j => x j i, fun e => congrFun (hx e) i⟩, fun _ => rfl, ?_⟩
  exact fun _ h => funext fun i => F.joint fun j => congrFun (h j) i

theorem product_limits (hX : PreservesLimits X) (hY : PreservesLimits Y) :
    PreservesLimits (product X Y) := by
  intro J E F x hx
  obtain ⟨p,hp,up⟩ := hX F (fun j => (x j).1) (fun e => congrArg Prod.fst (hx e))
  obtain ⟨q,hq,uq⟩ := hY F (fun j => (x j).2) (fun e => congrArg Prod.snd (hx e))
  refine ⟨(p,q), fun j => Prod.ext (hp j) (hq j), ?_⟩
  intro y hy
  exact Prod.ext (up y.1 fun j => congrArg Prod.fst (hy j))
    (uq y.2 fun j => congrArg Prod.snd (hy j))

/-- The tangent functor on an open chart preserves these limits as well. -/
theorem tangent_limits [Fintype I] (U : Smooth.Domain I) :
    PreservesLimits (T (openSpace U)) := by
  let e : Iso (product (openSpace U) (vectors I)) (T (openSpace U)) :=
    ⟨fun A => ((chartTangent U).component A).symm, (chartTangent U).backwards⟩
  exact fun {_ _} F => e.preserves (product_limits (chart_limits U) (vector_limits I) F)

end GR.Synthetic
