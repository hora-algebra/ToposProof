import GR.IntrinsicEinstein

/-!
# Real points and detection of smooth equalities

The real stage belongs to the same category as all smooth chart and
infinitesimal stages. Real tests detect the equality of smooth natural
functions on a chart because the chart stage is representable. This
does not mean an arbitrary generalized point is determined by its faces.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth

abbrev bodyBase : Base where
  ring := ℝ
  scalar := RingHom.id _
  faces := {RingHom.id _}

abbrev bodyCalculus : Calculus where
  toBase := bodyBase
  act hx := eval ⟨_,hx (RingHom.id _) rfl⟩
  real _ _ := rfl
  projections _ _ := rfl
  reduce _ _ hp _ := by obtain rfl := Set.mem_singleton_iff.mp hp; rfl
  subst hx F hy f := by
    simp only [Map.pull_apply]
    rfl

theorem body_taylor : bodyCalculus.Taylor := by
  intro I _ _ U x hx t ht v f
  have e : t = (0:ℝ) := mul_self_eq_zero.mp ht
  subst t
  simp only [zero_mul,add_zero]

abbrev body : Stage := ⟨bodyCalculus,body_taylor⟩

def face {A : Stage} (a : A.ring →+* ℝ) (ha : a ∈ A.faces) : Arrow A body where
  hom := a
  real := real_const _ ha
  faces p hp := by
    obtain rfl := Set.mem_singleton_iff.mp hp
    exact ha
  natural h f := A.reduce h a ha f

variable {I : Type} [Fintype I] {U : Domain I}

def bodyPoint (x : Point U) : Pt U body :=
  ⟨x.val,by intro p hp; obtain rfl := Set.mem_singleton_iff.mp hp; exact x.property⟩

def realPoint (x : Pt U body) : Point U :=
  ⟨x.val,x.property (RingHom.id _) rfl⟩

def chartBody (U : Domain I) : Point U ≃ Pt U body where
  toFun := bodyPoint
  invFun := realPoint
  left_inv _ := rfl
  right_inv _ := rfl

theorem body_eval (x : Point U) (f : Fn U) :
    character (X:=openSpace U) (bodyPoint x) (smoothEquiv U f) = eval x f := rfl

theorem body_detects {f g : Functions U} (h : ∀ x : Pt U body,
    character (X:=openSpace U) x f = character (X:=openSpace U) x g) : f = g := by
  obtain ⟨a,rfl⟩ := (smoothEquiv U).surjective f
  obtain ⟨b,rfl⟩ := (smoothEquiv U).surjective g
  exact congrArg (smoothEquiv U) (GR.Smooth.ext fun x => h (bodyPoint x))

end GR.Synthetic
