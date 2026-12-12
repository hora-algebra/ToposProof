import GR.FormalSheaf

/-!
# From ordinary open gluing on formal contexts to the full sheaf condition

Test a matching family by all formal probes. On each probe assemble
values on smaller opens. The inverse-image theorem allows comparison
after arbitrary substitutions, so these answers themselves form a sample.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
universe u
variable {A : Stage} {X : Space.{u}} {S : Truth A} (m : FamilyOn (sampled X) S)

namespace FamilyOn

def reading (T : Test) (φ : Arrow A T.alg) (h : S.holds φ) : X.obj T.alg :=
  (m.val φ h).val T (Arrow.id _)

theorem read_natural (T W : Test) (φ : Arrow A T.alg) (h : S.holds φ) (ψ : Arrow T.alg W.alg) :
    X.map ψ (m.reading T φ h) = m.reading W (ψ.comp φ) (S.stable φ ψ h) :=
  ((m.val φ h).natural T W (Arrow.id _) ψ).trans
    (congrArg (fun a : Sample X W.alg => a.val W (Arrow.id W.alg)) (m.natural φ h ψ))

def Represents (T : Test) (φ : Arrow A T.alg) (x : X.obj T.alg) : Prop :=
  ∀ (W : Test) (ψ : Arrow T.alg W.alg) (h : S.holds (ψ.comp φ)),
    X.map ψ x = m.reading W (ψ.comp φ) h

theorem restrict_rep {T : Test} {φ : Arrow A T.alg} {x : X.obj T.alg} (h : m.Represents T φ x)
    (W : Test) (ψ : Arrow T.alg W.alg) : m.Represents W (ψ.comp φ) (X.map ψ x) := by
  intro Z η a
  exact (X.composition ψ η x).symm.trans (h Z (η.comp ψ) a)

variable (h : Gluing X) (c : Covers S)

include h c in
theorem one (T : Test) (φ : Arrow A T.alg) : ∃! x, m.Represents T φ x := by
  choose V k mem good using c T φ
  let z := fun x => m.reading (T.sub (V x)) ((T.res (k x)).comp φ) (good x)
  have agree (x y : Point T.dom) :
      X.map ((T.sub (V x)).res (V:=meet (V x) (V y)) (fun _ h => h.1)) (z x) =
      X.map ((T.sub (V y)).res (V:=meet (V x) (V y)) (fun _ h => h.2)) (z y) := by
    let D := T.sub (meet (V x) (V y))
    let l : (meet (V x) (V y)).carrier ⊆ (V x).carrier := fun _ h => h.1
    let r : (meet (V x) (V y)).carrier ⊆ (V y).carrier := fun _ h => h.2
    have e : ((T.sub (V x)).res l).comp ((T.res (k x)).comp φ) =
        ((T.sub (V y)).res r).comp ((T.res (k y)).comp φ) :=
      congrArg (fun p => p.comp φ)
        ((T.res_comp (k x) l).trans (T.res_comp (k y) r).symm)
    refine (m.read_natural _ D _ (good x) _).trans (Eq.trans ?_
      (m.read_natural _ D _ (good y) _).symm)
    congr 1
  obtain ⟨x,hx,uniq⟩ := h T V k mem z agree
  refine ⟨x,?_,fun w hw => uniq w fun b => hw (T.sub (V b)) _ (good b)⟩
  intro W ψ a
  apply h.local_eq W
  intro y
  let b := (reductionMap ψ).atPt y
  obtain ⟨L,i,hy,δ,e⟩ := shrink ψ (k b) y (mem b)
  refine ⟨L,i,hy,?_⟩
  have e₁ : X.map ((W.res i).comp ψ) x = X.map δ (z b) := by
    erw [← e,X.composition,hx]
  refine (X.composition ψ _ _).symm.trans (e₁.trans (Eq.trans
    (m.read_natural _ (W.sub L) _ (good b) δ) (Eq.trans ?_
      (m.read_natural W (W.sub L) _ a _).symm)))
  have e₂ : δ.comp ((T.res (k b)).comp φ) = (W.res i).comp (ψ.comp φ) :=
    congrArg (fun p => p.comp φ) e
  congr 1

end FamilyOn

theorem Gluing.sheaf (h : Gluing X) : IsSheaf (sampled X) := by
  intro A S c m
  let v := fun (T : Test) (φ : Arrow A T.alg) => (m.one h c T φ).choose
  have hv (T : Test) (φ : Arrow A T.alg) : m.Represents T φ (v T φ) :=
    (m.one h c T φ).choose_spec.1
  let x : Sample X A := {
    val := v
    natural T W φ ψ := (m.one h c W _).unique
      (m.restrict_rep (hv T φ) W ψ) (hv W _) }
  refine ⟨x,?_,?_⟩
  · intro B φ a
    apply Sample.ext
    intro T ψ
    have k := hv T (ψ.comp φ) T (Arrow.id _) (S.stable φ ψ a)
    rw [X.identity] at k
    exact k.trans (congrArg (fun z : Sample X T.alg => z.val T (Arrow.id _))
      (m.natural φ a ψ)).symm
  · intro y hy
    apply Sample.ext
    intro T φ
    apply (m.one h c T φ).unique _ (hv T φ)
    intro W ψ a
    exact (y.natural T W φ ψ).trans (congrArg (fun z : Sample X W.alg => z.val W (Arrow.id _))
      (hy (ψ.comp φ) a))

theorem line_sheaf : IsSheaf (sampled Line) := gluing_line.sheaf

end GR.Synthetic.Formal
