import gravity.Classifier

/-! The line, square-zero subobject and the affine isomorphism as arrows
of the very topos used by the semantic interpreter. -/
namespace ToposProof.Gravity
open GR.Synthetic GR.Synthetic.Formal Base
noncomputable section
variable {X Y Z : Sheaf}

abbrev line : Sheaf := ⟨R, line_sheaf⟩
abbrev delta : Sheaf := ⟨Delta, delta_sheaf⟩

def zero : Hom terminal line := ⟨fun _ => 0, fun _ _ => rfl⟩
def unit : Hom terminal line := ⟨fun _ => 1, fun _ _ => rfl⟩
def plus : Hom (pairSheaf line line) line := ⟨fun p => p.1 + p.2, fun _ _ => rfl⟩
def times : Hom (pairSheaf line line) line := ⟨fun p => p.1 * p.2, fun _ _ => rfl⟩
def negate : Hom line line := ⟨fun x => -x, fun _ _ => rfl⟩
abbrev inc : Hom delta line := forget

theorem distinct : zero ≠ unit := by
  intro h
  let U : GR.Smooth.Domain Unit := ⟨Set.univ, isOpen_univ⟩
  let T : Test := ⟨Unit,U,[]⟩
  let p : GR.Smooth.Point U := ⟨fun _ => 0, Set.mem_univ _⟩
  let ev := (value T.shape p).comp (read T (Arrow.id T.alg))
  have e : (0 : R.obj T.alg) = 1 :=
    congrArg (fun f : Hom terminal line => f.app (A := T.alg) PUnit.unit) h
  exact zero_ne_one (α := ℝ) (by simpa using congrArg ev e)

theorem nondegenerate : ¬ Holds (E.bottom terminal) :=
  fun h => distinct ((hold_equal (E := E) (X := terminal) (A := line) zero unit).mp
    (bottom_elim h _))

theorem inc_injective {A : Stage} {x y : Delta.obj A} (e : inc.app x = inc.app y) : x = y :=
  (infinitesimal A).injective (Subtype.ext e)

theorem inc_mono : IsMono inc :=
  fun _ _ h => Morph.ext fun A x => inc_injective
    (congrArg (fun f => f.app (A := A) x) h)

def factorD (x : Hom X line) (hx : ∀ A (v : X.space.obj A), x.app v * x.app v = 0) :
    Hom X delta where
  app {A} v := (infinitesimal A).symm ⟨x.app v, hx A v⟩
  natural u v := inc_injective (x.natural u v)

theorem square_subobject (x : Hom X line) :
    (∃! d : Hom X delta, inc.comp d = x) ↔
    ∀ A (v : X.space.obj A), x.app v * x.app v = 0 := by
  constructor
  · rintro ⟨d, rfl, _⟩ A v
    exact square (d.app v)
  · intro hx
    exact ⟨factorD x hx, rfl, fun d hd => inc_mono d _ hd⟩

abbrev lines := pairSheaf line line
abbrev paths := functions delta line

def affine : Hom lines paths := Formal.KL.inv
def coefficients : Hom paths lines := Formal.KL.hom

theorem affine_formula {A B : Stage} (p : lines.space.obj A)
    (u : Arrow A B) (d : Delta.obj B) :
    (affine.app p).app u d = R.map u p.1 + inc.app d * R.map u p.2 :=
  linear_formula p u d

theorem affine_isomorphism :
    coefficients.comp affine = Morph.id lines.space ∧
    affine.comp coefficients = Morph.id paths.space :=
  ⟨Morph.ext fun A p => (Formal.KL.component A).apply_symm_apply p,
   Morph.ext fun A F => (Formal.KL.component A).symm_apply_apply F⟩

/-- Unique coefficients for an entire family, natural in arbitrary sheaf
parameters. The displayed equation uses the canonical affine arrow. -/
theorem kl_in_context (f : Hom X paths) : ∃! p : Hom X lines, affine.comp p = f := by
  refine ⟨coefficients.comp f, ?_, ?_⟩
  · exact congrArg (fun t : Hom paths paths => t.comp f) affine_isomorphism.2
  · rintro p rfl
    exact congrArg (fun t : Hom lines lines => t.comp p) affine_isomorphism.1.symm

def named (f : Hom X Y) : Hom terminal (functions X Y) :=
  GR.Synthetic.curry terminal.space X.space Y.space (f.comp (E.snd terminal X))

def named₂ (f : Hom (pairSheaf X Y) Z) : Hom terminal (functions X (functions Y Z)) :=
  named (GR.Synthetic.curry _ _ _ f)

#print axioms nondegenerate
#print axioms square_subobject
#print axioms kl_in_context
end
end ToposProof.Gravity
