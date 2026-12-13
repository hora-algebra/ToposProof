import comparison.RelativeEquation

/-! Relative solutions on a fixed spacetime V. The solution consists
of the metric and the observer. The geometric fields that realize the
laws on X × V are unique and stable under changes of parameter. -/
namespace ToposProof.Gravity.Relative
open Base Model Four Coordinates Koszul ChartProblem
noncomputable section
variable {X Y : Sheaf}

/-- The chart and uniqueness certificates are supplied separately. -/
structure Checked : Prop where
  standard : Law I Jet.CoordinateSystem.goal
  unique : Law I uniqueness

def Realizes (p : Data X) (m : Fields X) (a : Extra X) : Prop :=
  Perfect (matrix m) ∧ pairing a = Coordinates.form (matrix m) ∧
  Jet.ConnectionLinear.valid (symbols a) ∧ Symmetric (symbols a) ∧
  IsParallel (pairing a) (symbols a) ∧
  Jet.Measured.valid (symbols a) (displaced (symbols a)) (tensor a) ∧
  Contracts (tensor a) (ricci a) ∧ Raises (pairing a) (ricci a) (scalar a) ∧
  Lorentz.HasFrame (pairing a) ∧ Order.Strict (apply₂ (pairing a) (velocity m) (velocity m)) ∧
  Jet.RicciLinear.valid (source p) ∧
  Einstein (pairing a) (ricci a) (scalar a) (cosmological p) (coupling p) (source p)

def Solves (p : Data X) (m : Fields X) : Prop := ∃ a : Extra X, Realizes p m a

theorem realizes_iff (p : Data X) (m : Fields X) (a : Extra X) :
    Realizes p m a ↔ Laws p m a := by
  simp only [Realizes, Laws, Geometric, Physical, torsion_iff, preserves_iff,
    equation_iff, and_assoc]

abbrev along {B : Sheaf} (s : Hom Y X) (f : Hom (World X) B) :=
  E.comp (lift (E := E) s V) f

theorem along_data (d : Given X) (s : Hom Y X) :
    dataOn (E.comp s d) = along s (dataOn d) :=
  Tuple.display_pull (model I) vec prescribed d s

theorem along_extra (a : Aux X) (s : Hom Y X) :
    extraOn (E.comp s a) = along s (extraOn a) :=
  Tuple.display_pull (model I) vec geometry a s

variable (h : Checked) (d : Given X) (m : Fields X)

abbrev pack (m : Fields X) : Unknown X := bundle (model I) configuration m
abbrev tuple (a : Extra X) : Aux X := bundle (model I) geometry a
abbrev Arrows (d : Given X) := Over Flat.settings d
abbrev value (z : Arrows d) : Fields X := read Flat.settings d z

theorem holds_iff (a : Extra X) (c : Law I Jet.CoordinateSystem.goal) :
    Exhibits Flat.settings d (pack m) (tuple a) ↔ Realizes (dataOn d) m a := by
  rw [realizes_iff, exhibits _ _ _ c, fieldsOn, pack, bundle, Tuple.display_collect,
    extraOn, tuple, bundle, Tuple.display_collect]

include h

theorem unique_fields : Valid Flat.settings d m ↔
    ∃ a : Extra X, Realizes (dataOn d) m a ∧
      ∀ {W : Sheaf} (s : Hom W X) (b : Extra W),
        Realizes (along s (dataOn d)) (along s m) b → b = along s a := by
  have eq := determined (ops I) (sumOp E.one) (Coordinates.axes E.one) d (pack m) h.unique
  constructor
  · intro ok
    obtain ⟨a,r,u⟩ := eq.mp ok
    have r' := (exhibits _ _ _ h.standard).mp r
    rw [fieldsOn, pack, bundle, Tuple.display_collect] at r'
    refine ⟨extraOn a, (realizes_iff _ _ _).mpr r', ?_⟩
    intro W s b law
    rw [← along_data] at law
    have witness := (holds_iff _ _ _ h.standard).mpr law
    have same : E.comp s (pack m) = pack (along s m) :=
      Tuple.collect_pull (model I) vec configuration m s
    rw [← same] at witness
    have id := congrArg extraOn (u s (tuple b) witness)
    rw [extraOn, tuple, bundle, Tuple.display_collect] at id
    exact id.trans (along_extra a s)
  · rintro ⟨a,r,_⟩
    apply exists_here (tuple a)
    exact (holds_iff d m a h.standard).mpr r

theorem solves_iff : Solves (dataOn d) m ↔ Valid Flat.settings d m := by
  constructor
  · rintro ⟨a,r⟩
    apply exists_here (tuple a)
    exact (holds_iff d m a h.standard).mpr r
  · intro v
    obtain ⟨a,r,_⟩ := (unique_fields h d m).mp v
    exact ⟨a,r⟩

theorem comparison : Solves (dataOn d) m ↔ ∃ z : Arrows d, value d z = m ∧
    ∀ w : Arrows d, value d w = m → w = z :=
  (solves_iff h d m).trans (bijection _ _ _)

theorem restriction (s : Hom Y X) (ok : Solves (dataOn d) m) :
    Solves (along s (dataOn d)) (along s m) := by
  rw [← along_data, solves_iff h]
  exact Relative.reindex Flat.settings d m s ((solves_iff h d m).mp ok)

theorem matching (s : Hom Y X) (e : E.Epi s) (f : Fields Y)
    (agree : ∀ {W : Sheaf} (a b : Hom W Y), E.comp a s = E.comp b s → along a f = along b f)
    (ok : Solves (along s (dataOn d)) f) :
    ∃ k : Fields X, Solves (dataOn d) k ∧ along s k = f ∧
      ∀ g : Fields X, along s g = f → g = k := by
  rw [← along_data, solves_iff h] at ok
  obtain ⟨k,c,r,u⟩ := descent Flat.settings d s e f agree ok
  exact ⟨k,(solves_iff h d k).mpr c,r,u⟩

omit h in
theorem base_change (s : Hom Y X) (z : Arrows d) :
    value (E.comp s d) (Family.change _ s z) = along s (value d z) :=
  natural _ _ _ _

theorem read_solves (z : Arrows d) : Solves (dataOn d) (value d z) := by
  apply (comparison h d _).mpr
  refine ⟨z,rfl,?_⟩
  intro w eq
  have same := (factor Flat.settings d _ w).mp eq
  rw [value, read, bundle, Tuple.collect_display] at same
  exact Subtype.ext (Family.ext _ (w.property.trans z.property.symm) same)

def Solutions (p : Data X) := {f : Fields X // Solves p f}

/-- Select the unique factor in the external Lean category. -/
def equivalence : Arrows d ≃ Solutions (dataOn d) :=
  Equiv.ofBijective (fun z => ⟨value d z, read_solves h d z⟩) (by
    constructor
    · intro w z e
      have eq : value d w = value d z := congrArg Subtype.val e
      obtain ⟨k,_,u⟩ := (comparison h d _).mp (read_solves h d z)
      exact (u w eq).trans (u z rfl).symm
    · intro f
      obtain ⟨z,r,_⟩ := (comparison h d _).mp f.property
      exact ⟨z,Subtype.ext r⟩)

theorem natural_equivalence (s : Hom Y X) (z : Arrows d) :
    (equivalence h (E.comp s d) (Family.change _ s z)).val =
      along s (equivalence h d z).val :=
  base_change d s z

#print axioms equivalence
#print axioms natural_equivalence
#print axioms unique_fields
#print axioms comparison
#print axioms restriction
#print axioms matching
#print axioms base_change
end
end ToposProof.Gravity.Relative
