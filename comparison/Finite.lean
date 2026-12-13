import comparison.Metric

/-! Quantification over the label sheaf. Ordinary labels suffice because
every section is locally a label, and internal truth is local. -/
namespace ToposProof.Gravity.Coordinates
open GR.Synthetic GR.Synthetic.Formal Base Model Four Labels Koszul
noncomputable section
variable {X : Sheaf}

theorem all_labels {g : Ctx} {p : Form (j :: g)}
    {ρ : (model I).Env g X} :
    Holds (eval (.bind .all p) ρ) ↔
      ∀ i : K, Holds (eval p (ρ.cons (a := j) (fixed X i))) := by
  constructor
  · exact fun h i => all_here h (fixed X i)
  intro h
  let q := eval p (ρ.up j)
  apply (hold_every q).mpr
  apply (holds_iff _).mpr
  rintro A ⟨x,u⟩
  apply closed q
  apply (locally_constant u).mono
  rintro B φ ⟨⟨i⟩, hi⟩
  change label B i = I.space.map φ u at hi
  change Forces q (X.space.map φ x, I.space.map φ u)
  rw [← hi]
  have truth : Holds (E.comp (E.pair (E.ident X) (fixed X i)) q) := by
    unfold q
    rw [eval_pair p ρ (E.ident X) (fixed X i), Env.pull_id]
    exact h i
  exact (holds_iff _).mp truth B (X.space.map φ x)

theorem app_reindex {Y Z U : Sheaf} (v : Hom X (functions Y Z)) (x : Hom X Y)
    (s : Hom U X) : (call v x).comp s = call (v.comp s) (x.comp s) := rfl

theorem read_reindex {Y U : Sheaf} (v : Hom X (Power K Y)) (i : K) (s : Hom U X) :
    (read v i).comp s = read (v.comp s) i := rfl

theorem mul_reindex {U : Sheaf} (g : Hom X Four.Matrix) (s : Hom U X) :
    (mul g).comp s = mul (g.comp s) := by
  change E.comp s (mul g) = mul (g.comp s)
  unfold mul
  rw [reindex]
  rfl

#print axioms all_labels
end
end ToposProof.Gravity.Coordinates
