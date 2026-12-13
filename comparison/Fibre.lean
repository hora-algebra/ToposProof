import comparison.Vertical
import comparison.Flat

/-! Read out the ten fields on X × V. The two non-algebraic tests
use the connection and metric on a displaced edge in this same fibre. -/
namespace ToposProof.Gravity.Relative
open Base Model Four Coordinates Koszul ChartProblem
noncomputable section

abbrev World (X : Sheaf) := pairSheaf X V
abbrev Data (X : Sheaf) := Section (model I) X prescribed
abbrev Fields (X : Sheaf) := Section (model I) X configuration
abbrev Extra (X : Sheaf) := Section (model I) X geometry
abbrev Given (X : Sheaf) := Hom X ((model I).obj datum)
abbrev Unknown (X : Sheaf) := Hom X ((model I).obj state)
abbrev Aux (X : Sheaf) := Hom X ((model I).obj aux)
abbrev dataOn {X : Sheaf} (p : Given X) := prescribed.display (model I) vec p
abbrev fieldsOn {X : Sheaf} (m : Unknown X) := configuration.display (model I) vec m
abbrev extraOn {X : Sheaf} (a : Aux X) := geometry.display (model I) vec a

variable {X Y : Sheaf}

abbrev one {A B : Sheaf} (p : Hom X (pairSheaf A B)) : Hom X A := E.comp p (E.fst A B)
abbrev two {A B : Sheaf} (p : Hom X (pairSheaf A B)) : Hom X B := E.comp p (E.snd A B)

abbrev cosmological (p : Data X) : Hom (World X) line := one p
abbrev coupling (p : Data X) : Hom (World X) line := one (two p)
abbrev source (p : Data X) : Hom (World X) Form₂ := two (two p)
abbrev matrix (m : Fields X) : Hom (World X) Four.Matrix := one m
abbrev velocity (m : Fields X) : Hom (World X) V := two m
abbrev pairing (a : Extra X) : Hom (World X) Form₂ := one a
abbrev symbols (a : Extra X) : Hom (World X) ΓSpace := one (two a)
abbrev tensor (a : Extra X) : Hom (World X) Rate := one (two (two a))
abbrev ricci (a : Extra X) : Hom (World X) Form₂ := one (two (two (two a)))
abbrev scalar (a : Extra X) : Hom (World X) line := two (two (two (two a)))

/-- Supply the family and the generic point of its spacetime chart. -/
abbrev initial (p : Given X) (m : Unknown X) (a : Aux X) :=
  (Family.assign Flat.settings p m).cons (a := aux) a
abbrev input (p : Given X) (m : Unknown X) (a : Aux X) :=
  (initial p m a).up vec

theorem push_eval {g h : Ctx} {b : Ty} (ρ : (model I).Env h X) (σ : ToposProof.Sub g h)
    (t : Tm h b) :
    ρ.substituted (Vertical.push σ t) = (ρ.substituted σ).cons (eval t ρ) := by
  apply Env.ext
  intro i j
  cases j <;> rfl

theorem each {ρ : (model I).Env Vertical.inputs X} {p : Form Vertical.site} :
    Holds (eval (Vertical.everywhere p) ρ) ↔ Holds (eval p (ρ.up vec)) :=
  hold_every _

variable (p : Given X) (m : Unknown X) (a : Aux X)

theorem operations : (input p m a).substituted Vertical.base = environment (World X) := by
  apply Env.ext
  intro b j
  rfl

theorem read_matrix : eval Vertical.matrix (input p m a) = matrix (fieldsOn m) := rfl
theorem read_pairing : eval Vertical.pairing (input p m a) = pairing (extraOn a) := rfl
theorem read_symbols : eval Vertical.symbol (input p m a) = symbols (extraOn a) := rfl

theorem read_connection :
    eval Vertical.connection (input p m a) =
      E.comp (E.fst X V) (E.curry (symbols (extraOn a))) := by
  have h : E.curry (symbols (extraOn a)) = one (two a) := E.eta _
  rw [h]
  rfl

theorem read_metric :
    eval Vertical.metric (input p m a) =
      E.comp (E.fst X V) (E.curry (pairing (extraOn a))) := by
  have h : E.curry (pairing (extraOn a)) = one a := E.eta _
  rw [h]
  rfl

#print axioms operations
#print axioms read_connection
end
end ToposProof.Gravity.Relative
