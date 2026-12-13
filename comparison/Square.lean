import comparison.Observation

/-! Read the mixed transport coefficient of the internal square in terms
of ordinary addition, subtraction and multiplication at each stage. -/
namespace ToposProof.Gravity.Jet
open GR.Synthetic GR.Synthetic.Formal Four Coordinates Chart Model Koszul
noncomputable section

variable {X : Sheaf} {A : Stage}

private theorem vector_lam {g : Ctx} (t : Tm (j :: g) r) (ρ : (model I).Env g X) :
    eval (.bind .lam t) ρ = tabulate fun k => eval t (ρ.cons (a := j) (fixed X k)) := by
  apply Coordinates.ext
  intro k
  rw [entry]
  exact beta _ _ _

/-- The mixed velocity c changes b to b + d c on the displaced edge.
The initial vector w is transported to w - d Γ(a,w). -/
def advance (b : Hom X V) (d : Hom X delta) (c : Hom X V) : Hom X V :=
  tabulate fun k => ⟨fun x => (read b k).app x + inc.app (d.app x) * (read c k).app x, by
    intro A B φ x
    change subst φ (_ + _ * _) = _
    rw [map_add, map_mul]
    exact congrArg₂ (· + ·) ((read b k).natural φ x)
      (congrArg₂ (· * ·) ((inc.comp d).natural φ x) ((read c k).natural φ x))⟩

def carry (w : Hom X V) (d : Hom X delta) (v : Hom X V) : Hom X V :=
  tabulate fun k => ⟨fun x => (read w k).app x - inc.app (d.app x) * (read v k).app x, by
    intro A B φ x
    change subst φ (_ - _ * _) = _
    rw [map_sub, map_mul]
    exact congrArg₂ (· - ·) ((read w k).natural φ x)
      (congrArg₂ (· * ·) ((inc.comp d).natural φ x) ((read v k).natural φ x))⟩

def route (G : Hom X ΓSpace) (N : Hom X Nearby) (a b c w : Hom X V)
    (d e : Hom X delta) (k : K) (x : X.space.obj A) : R.obj A :=
  let first := apply₂ G a w
  let far := call (call N a) d
  let last := apply₂ far (advance b d c) (carry w d first)
  ((read w k).app x - inc.app (d.app x) * (read first k).app x) -
    inc.app (e.app x) * (read last k).app x

theorem mixed_difference (G : Hom X ΓSpace) (N : Hom X Nearby) (C : Hom X Rate)
    (m : Measured.valid G N C) (a b c w : Hom X V) (d e : Hom X delta)
    (k : K) (x : X.space.obj A) :
    route G N b a c w e d k x - route G N a b c w d e k x =
      (inc.app (d.app x) * inc.app (e.app x)) * (read (apply₃ C a b w) k).app x := by
  unfold Measured.valid Measured.term at m
  have h := all_here (all_here (all_here (all_here (all_here (all_here (all_here
    m a) b) c) w) (fixed X k)) d) e
  rw [eq_eval] at h
  simp only [Measured.data, vector_lam, apply_eval, head_eval, tail_eval] at h
  simp only [route, carry, sub_eq_add_neg]
  exact congrArg (fun t : Hom X line => t.app x) h

#print axioms mixed_difference
end
end ToposProof.Gravity.Jet
