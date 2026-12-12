import GR.AtlasCocycle

/-!
# The space obtained by identifying chart overlaps

This colimit is taken in presheaves. A generalized point has a chart
representative. No assumption of global coordinates on the manifold
is made. In particular we distinguish this space from a sheaf of plots
which can require several charts on one parameter domain.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold
open scoped ContDiff _root_.Manifold
universe u v
variable (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A B : Stage}

def chartSetoid (A : Stage) : Setoid (Σ p : M, Here I p A) where
  r x y := Same x.2 y.2
  iseqv := ⟨fun x => Same.refl x.2, fun h => Same.symm h, fun h k => Same.trans h k⟩

abbrev glued : Space.{u} where
  obj A := Quotient (chartSetoid I M A)
  map φ := Quotient.map (fun x => ⟨x.1, (chartSpace I x.1).map φ x.2⟩)
    (fun _ _ h => Same.map h φ)
  identity x := by induction x using Quotient.inductionOn; rfl
  composition _ _ x := by induction x using Quotient.inductionOn; rfl

variable {M}

def into (p : M) : Morph (chartSpace I p) (glued I M) where
  app x := Quotient.mk _ ⟨p,x⟩
  natural _ _ := rfl

variable {I} {p q : M}

theorem same_iff (x : Here I p A) (y : Here I q A) :
    (into I p).app x = (into I q).app y ↔ Same x y :=
  ⟨fun e => Quotient.exact e, fun h => Quotient.sound h⟩

theorem into_injective (p : M) : Function.Injective ((into I p).app (A:=A)) :=
  fun x y e => ((same_iff x y).mp e).eq

theorem representatives (x : (glued I M).obj A) :
    ∃ (p : M) (y : Here I p A), (into I p).app y = x :=
  Quotient.inductionOn x fun y => ⟨y.1,y.2,rfl⟩

theorem joined (z : Pt (common I p q) A) :
    (into I p).app ((leg I p q).app z) = (into I q).app ((other I p q).app z) :=
  (same_iff _ _).mpr ⟨z,rfl,rfl⟩

variable {Y : Space.{v}}

def CompatibleMaps (f : ∀ p : M, Morph (chartSpace I p) Y) : Prop :=
  ∀ (p q : M) (A : Stage) (z : Pt (common I p q) A),
    (f p).app ((leg I p q).app z) = (f q).app ((other I p q).app z)

def descend (f : ∀ p : M, Morph (chartSpace I p) Y) (h : CompatibleMaps f) :
    Morph (glued I M) Y where
  app := Quotient.lift (fun x => (f x.1).app x.2) (by
    rintro ⟨p,x⟩ ⟨q,y⟩ he
    change Same x y at he
    obtain ⟨z,rfl,rfl⟩ := he
    exact h p q _ z)
  natural φ x := by
    induction x using Quotient.inductionOn with
    | _ x => exact (f x.1).natural φ x.2

theorem hom_ext {f g : Morph (glued I M) Y}
    (e : ∀ p, f.comp (into I p) = g.comp (into I p)) : f = g := by
  apply Morph.ext
  intro A x
  obtain ⟨p,z,rfl⟩ := representatives x
  exact congrArg (fun k => k.app z) (e p)

def glueMaps :
    Morph (glued I M) Y ≃ {f : ∀ p : M, Morph (chartSpace I p) Y // CompatibleMaps f} where
  toFun f := ⟨fun p => f.comp (into I p), fun _ _ _ z => congrArg f.app (joined z)⟩
  invFun f := descend f.val f.property
  left_inv _ := hom_ext fun _ => rfl
  right_inv _ := rfl

/-- The choice of representative can be made consistently over a fixed
footpoint. This is the lifting property for the tangent projection. -/
theorem lift_tangent (x : Here I p A) (v : (glued I M).obj A.tangent)
    (hv : (glued I M).map (reduceBase A) v = (into I p).app x) :
    ∃! w : Here I p A.tangent, (into I p).app w = v := by
  obtain ⟨q,z,rfl⟩ := representatives v
  have hx := (same_iff ((chartSpace I q).map (reduceBase A) z) x).mp hv
  obtain ⟨s,hs,_⟩ := hx
  have h : A.In (common I q p) (fun i => (z.val i).fst) := by
    have e : s.val = fun i => (z.val i).fst := congrArg (fun u => u.val) hs
    rw [← e]
    exact s.property
  let t : Pt (common I q p) A.tangent := ⟨z.val,Stage.over h⟩
  exact ⟨(other I q p).app t, (joined t).symm,
    fun w e => into_injective p (e.trans (joined t))⟩

variable (I M) [DecidableEq I]

def globalScalars : Scalar (glued I M) ≃ (atlas I M).Scalar where
  toFun f := ⟨fun p => Synthetic.restrict (into I p) f, by
    rintro ⟨p,q⟩
    rw [left_subst, right_subst]
    exact Subtype.ext (funext fun _ => funext fun z => congrArg (f.val _) (joined z))⟩
  invFun s := (scalarMaps _).symm <| descend
    (fun p => scalarMaps (chartSpace I p) (s.val p)) (by
      intro p q A z
      have e := s.property (p,q)
      rw [left_subst, right_subst] at e
      exact congrArg (character (X:=intersection I p q) z) e)
  left_inv f := by
    apply Subtype.ext
    funext A x
    obtain ⟨p,z,rfl⟩ := representatives x
    rfl
  right_inv _ := rfl

end GR.Synthetic.Spacetime
