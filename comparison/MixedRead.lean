import comparison.Square

/-! Recover an unknown component from mixed infinitesimal values over
*all* parameter changes. Both cancellation steps use the checked TPW
version of the Kock–Lawvere cancellation theorem. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal Four Coordinates Chart
noncomputable section

variable {X : Sheaf} {U : GR.Smooth.Domain K} {A : Stage}

theorem mixed_cancel (u v : Hom X line)
    (h : ∀ {Y : Sheaf} (s : Hom Y X) (d e : Hom Y delta) {A : Stage} (x : Y.space.obj A),
      (inc.app (d.app x) * inc.app (e.app x)) * (u.comp s).app x =
      (inc.app (d.app x) * inc.app (e.app x)) * (v.comp s).app x) : u = v := by
  let diff : Hom X line := plus.comp (E.pair u (negate.comp v))
  have null : diff = zero.comp (E.bang X) := by
    apply Scalar.cancel
    intro Y s e
    apply Scalar.cancel
    intro Z t d
    apply Morph.ext
    intro A x
    change inc.app (d.app x) * (inc.app ((e.comp t).app x) *
      ((u.comp (s.comp t)).app x + -(v.comp (s.comp t)).app x)) = 0
    rw [← mul_assoc, mul_add, mul_neg, h (s.comp t) d (e.comp t) x, add_neg_cancel]
  apply Morph.ext
  intro A x
  apply sub_eq_zero.mp
  rw [sub_eq_add_neg]
  exact congrArg (fun f : Hom X line => f.app x) null

theorem tensor_ext {B C : Hom X Rate}
    (h : ∀ {Y : Sheaf} (s : Hom Y X) (a b w : Hom Y V) (k : K),
      read (apply₃ (B.comp s) a b w) k = read (apply₃ (C.comp s) a b w) k) : B = C := by
  refine Base.exp_ext (E := E) (A := V) (B := ΓSpace) ?_
  intro Y s a
  refine Base.exp_ext (E := E) (A := V) (B := EndV) ?_
  intro Z t b
  refine Base.exp_ext (E := E) (A := V) (B := V) ?_
  intro W q w
  apply Coordinates.ext
  intro k
  exact h (s.comp (t.comp q)) (a.comp (t.comp q)) (b.comp q) w k

/-- A route first moves in direction a. It evaluates the second connection
at the displaced point, carrying both velocity and test vector there. -/
def endpoint (G : Hom (Region U) ΓSpace) (p : Hom X (Region U))
    (a b c w : Hom X V) (d e : Hom X delta) (k : K) (x : X.space.obj A) : R.obj A :=
  let first := apply₂ (G.comp p) a w
  let far := G.comp (Chart.shift p a d)
  let last := apply₂ far (advance b d c) (carry w d first)
  ((read w k).app x - inc.app (d.app x) * (read first k).app x) -
    inc.app (e.app x) * (read last k).app x

theorem actual_route (C : Hom (Region U) Cube) (p : Hom X (Region U))
    (a b c w : Hom X V) (d e : Hom X delta) (k : K) (x : X.space.obj A) :
    route ((extension C).comp p) ((displaced C).comp p) a b c w d e k x =
      endpoint (extension C) p a b c w d e k x := by
  unfold route endpoint
  rw [displaced_is_shift C p a d]

/-- An observation formulated without reference to syntax, derivatives or
the candidate's multilinearity. The corner velocity c is independent. -/
def Observes (G : Hom (Region U) ΓSpace) (p : Hom X (Region U)) (B : Hom X Rate) : Prop :=
  ∀ {Y : Sheaf} (s : Hom Y X) (a b c w : Hom Y V) (d e : Hom Y delta)
    (k : K) {A : Stage} (x : Y.space.obj A),
    endpoint G (p.comp s) b a c w e d k x - endpoint G (p.comp s) a b c w d e k x =
      (inc.app (d.app x) * inc.app (e.app x)) * (read (apply₃ (B.comp s) a b w) k).app x

theorem observes_unique {G : Hom (Region U) ΓSpace} {p : Hom X (Region U)}
    {B C : Hom X Rate} (m : Observes G p B) (n : Observes G p C) : B = C := by
  apply tensor_ext
  intro Y s a b w k
  apply mixed_cancel
  intro Z t d e A x
  let q := s.comp t
  let v := a.comp t
  let r := b.comp t
  let u := w.comp t
  exact (m q v r v u d e k x).symm.trans (n q v r v u d e k x)

private theorem assoc_map {W Y Z : Sheaf} (f : Hom Y Z) (p : Hom X Y) (t : Hom W X) :
    (f.comp p).comp t = f.comp (p.comp t) := rfl

theorem measured_observes {C : Hom (Region U) Cube} {p : Hom X (Region U)} {B : Hom X Rate}
    (m : Measured.valid ((extension C).comp p) ((displaced C).comp p) B) :
    Observes (extension C) p B := by
  intro Y s a b c w d e k A x
  rw [← actual_route, ← actual_route]
  have k₀ := measured_pull m s
  rw [assoc_map, assoc_map] at k₀
  exact mixed_difference _ _ _ k₀ a b c w d e k x

theorem observed_iff (laws : Certified) (g h : Array₂ U) (p : Hom X (Region U))
    (B : Hom X Rate) :
    Observes (connection g h) p B ↔ B = (riemann g h).comp p := by
  have h₀ : Observes (connection g h) p ((riemann g h).comp p) := by
    unfold connection
    apply measured_observes
    have e : displaced (symbols g h) = neighbors g h := rfl
    rw [e, ← connection]
    exact measured_pull (on_curvature laws g h).1.2.2.2 p
  exact ⟨fun h₁ => observes_unique h₁ h₀, fun e => e.symm ▸ h₀⟩

#print axioms mixed_cancel
#print axioms observes_unique
#print axioms observed_iff
end
end ToposProof.Gravity.Jet
