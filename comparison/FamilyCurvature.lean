import comparison.FamilyParallel
import comparison.Observation

/-! The square around two spacetime directions measures the curvature formed
with the spacetime derivatives of the connection. The far edge is the value of
the same connection at the displaced point, with the parameter unchanged. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul
noncomputable section

variable {J : Type} [Fintype J] [DecidableEq J] {P : Domain J} {Y : Sheaf} {A : Stage}

private theorem collect {R : Type*} [CommRing R] (d : R) (u v f : K → R) (g : K → K → R) :
    ∑ j, v j * (f j + d * ∑ i, u i * g i j) =
      (∑ j, v j * f j) + d * ∑ i, u i * ∑ j, v j * g i j := by
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem symbol_step (g h : Matrix₂ (total P)) (p : Hom Y (Whole P)) (u : Hom Y V)
    (d : Hom Y delta) (b c a : K) (x : Y.space.obj A) :
    (entry₃ ((symbols g h).comp (Relative.step p u d)) b c a).app x =
      (entry₃ ((symbols g h).comp p) b c a).app x + inc.app (d.app x) *
        ∑ i : K, (Coordinates.read u i).app x * (entry₄ ((jet g h).comp p) i b c a).app x := by
  have value_at (q : Hom Y (Whole P)) :
      (entry₃ ((symbols g h).comp q) b c a).app x = ev (q.app x) (gamma g h a b c) :=
    congrArg (fun f : Hom (Whole P) line => f.app (q.app x)) (symbols_entry g h a b c)
  have slope_at (i : K) : (entry₄ ((jet g h).comp p) i b c a).app x =
      ev (p.app x) (D i (gamma g h a b c)) :=
    congrArg (fun f : Hom (Whole P) line => f.app (p.app x)) (jet_entry g h a c i b)
  simp only [value_at, slope_at]
  exact step_ev p u d _ x

private theorem ext₂ {X A B C : Sheaf} {f g : Hom X (functions A (functions B C))}
    (h : ∀ {Y : Sheaf} (p : Hom Y X) (u : Hom Y A) (v : Hom Y B),
      call (call (f.comp p) u) v = call (call (g.comp p) u) v) : f = g := by
  refine Base.exp_ext (E := E) (A := A) (B := functions B C) ?_
  intro Y p u
  refine Base.exp_ext (E := E) (A := B) (B := C) ?_
  intro Z s v
  exact h (p.comp s) (u.comp s) v

omit [DecidableEq J] in
/-- A table T of first-order changes of C produces the far edge of the square. -/
theorem far_edge (C : Hom (Whole P) Cube) (T : Hom (Whole P) Table)
    (moves : ∀ {Y : Sheaf} (p : Hom Y (Whole P)) (u : Hom Y V) (d : Hom Y delta) (b c a : K)
      {A : Stage} (x : Y.space.obj A),
      (entry₃ (C.comp (Relative.step p u d)) b c a).app x =
        (entry₃ (C.comp p) b c a).app x + inc.app (d.app x) *
          ∑ i : K, (Coordinates.read u i).app x * (entry₄ (T.comp p) i b c a).app x)
    (p : Hom Y (Whole P)) (u v w : Hom Y V) (d : Hom Y delta) :
    apply₂ ((extension C).comp (Relative.step p u d)) v w =
      apply₂ (call (call ((Jet.edge (extension C) (rates T)).comp p) u) d) v w := by
  apply Coordinates.ext
  intro a
  apply Morph.ext
  intro A x
  rw [Jet.edge_pull, Jet.edge_apply, Jet.rates_pull, rates_apply, Jet.extension_pull,
    Jet.extension_pull]
  simp only [apply₂, extension_apply, moves, entry₄]
  simp only [collect]

private theorem regroup {X Z W : Sheaf} (f : Hom Y Z) (p : Hom X Y) (t : Hom W X) :
    (f.comp p).comp t = f.comp (p.comp t) := rfl

omit [DecidableEq J] in
private theorem step_pull {X : Sheaf} (p : Hom Y (Whole P)) (u : Hom Y V) (d : Hom Y delta)
    (t : Hom X Y) :
    (Relative.step p u d).comp t = Relative.step (p.comp t) (u.comp t) (d.comp t) := rfl

omit [DecidableEq J] in
theorem displaced_edge (C : Hom (Whole P) Cube) (N : Hom (Whole P) Jet.Nearby)
    (e : ∀ {Y : Sheaf} (p : Hom Y (Whole P)) (u v w : Hom Y V) (d : Hom Y delta),
      apply₂ ((extension C).comp (Relative.step p u d)) v w =
        apply₂ (call (call (N.comp p) u) d) v w) :
    Relative.displaced (extension C) = N := by
  apply ext₂ (A := V) (B := delta) (C := ΓSpace)
  intro Y p u d
  rw [Relative.displaced_step]
  apply ext₂ (A := V) (B := V) (C := V)
  intro Z t v w
  rw [app_reindex, app_reindex, regroup, regroup, step_pull]
  exact e (p.comp t) (u.comp t) v w (d.comp t)

/-- The table used in the curvature certificate is the connection at a vertical step. -/
theorem displaced_eq (g h : Matrix₂ (total P)) :
    Relative.displaced (connection g h) =
      Jet.edge (connection g h) (rates (jet g h)) :=
  displaced_edge _ _ (far_edge _ _ fun p u d b c a _ x =>
    symbol_step g h p u d b c a x)

variable (g h : Matrix₂ (total P))

theorem extended (laws : Jet.Certified) :
    Jet.PatchExtension.claim (axes _) (symbols g h) (connection g h) (rates (jet g h)) := by
  apply Jet.PatchExtension.applyTo (sumOp _) _ _ _ (jet g h) _ laws.patch_extension
  · exact Jet.standard_frame laws _
  · exact Jet.compute_extension (symbols g h)
  · exact Jet.compute_speed (jet g h)

theorem curved (laws : Jet.Certified) :
    Jet.PatchCurvature.claim (connection g h) (rates (jet g h))
      (Relative.displaced (connection g h)) (riemann g h) := by
  have e := extended g h laws
  rw [displaced_eq g h]
  exact Jet.PatchCurvature.applyTo _ _ _ _ laws.patch_curvature e.1.1 e.2
    (Jet.compute_edge _ _) (Jet.compute_curve _ _)

omit [Fintype J] [DecidableEq J] in
theorem forced_here {X : Sheaf} {G : Hom X ΓSpace} {N : Hom X Jet.Nearby} {C B : Hom X Rate}
    (f : Jet.Forced.valid G N C) (m : Jet.Measured.valid G N B) : B = C :=
  Jet.forced_at f (E.ident X) m

theorem measured_iff (laws : Jet.Certified) (B : Hom (Whole P) Rate) :
    Jet.Measured.valid (connection g h) (Relative.displaced (connection g h)) B ↔
      B = riemann g h := by
  have k := curved g h laws
  constructor
  · intro m
    exact forced_here k.2 m
  · intro e
    rw [e]
    exact k.1.2.2.2

theorem traced (laws : Jet.Certified) :
    Jet.PatchRicci.claim (sumOp _) (riemann g h) (ricciForm g h) := by
  have tensor := (curved g h laws).1.2.2.1
  exact Jet.PatchRicci.applyTo _ _ _ _ laws.patch_ricci (Jet.standard_frame laws _) tensor
    (Jet.compute_ricci _)

variable {g h}

theorem scalar_law (laws : Jet.Certified) (m : GR.Metric g h) :
    Jet.PatchScalar.claim (sumOp _) (axes _) (metric g) (ricciForm g h) (traceOf g h) := by
  have inv := ((inverse_metric g h).mpr m).2
  exact Jet.PatchScalar.applyTo _ _ _ (metric h) _ _ laws.patch_scalar
    (Jet.standard_frame laws _) inv (traced g h laws).1 (Jet.compute_scalar _ _)

#print axioms displaced_eq
#print axioms measured_iff
#print axioms scalar_law
end
end ToposProof.Gravity.Families
