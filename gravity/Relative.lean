import gravity.ChartProblem
import metatheory.Tuples

/-! Generalized elements over prescribed data are fields on the product
of the parameter and the spacetime chart. Parameter maps act on the
first factor only. Matching along a cover is equality on the product. -/
namespace ToposProof.Gravity.Relative
open Base Model ChartProblem
universe u v
abbrev number := Ty.atom 2
abbrev vec := Ty.arr (.atom 1) number
abbrev form := Ty.arr vec (.arr vec number)
abbrev connection := Ty.arr vec (.arr vec vec)
abbrev curvature := Ty.arr vec connection
abbrev prescribed : Tuple := .both (.slot number) (.both (.slot number) (.slot form))
abbrev configuration : Tuple := .both (.slot axes) (.slot vec)
abbrev geometry : Tuple :=
  .both (.slot form) (.both (.slot connection) (.both (.slot curvature)
    (.both (.slot form) (.slot number))))

variable {C : Base.{u,v}} {M : Model C} {X Y : C.Obj}

abbrev Section (M : Model C) (X : C.Obj) (t : Tuple) :=
  C.Hom (C.prod X (M.obj vec)) (M.obj t.fibre)

abbrev bundle (M : Model C) (t : Tuple) (f : Section M X t) := t.collect M vec f

variable [Topos C] (σ : M.Env fixed C.one) (d : C.Hom X (M.obj datum))
  (m : Section M X configuration)

abbrev Over := Family.Over (problem σ) d

def read (z : Over σ d) : Section M X configuration :=
  configuration.display M vec (z.val ≫ₜ pair σ)

def Valid := ChartProblem.Satisfies σ d (bundle M configuration m)

theorem factor (z : Over σ d) :
    read σ d z = m ↔ z.val ≫ₜ pair σ = bundle M configuration m := by
  constructor
  · intro h
    rw [← h, read, bundle, Tuple.collect_display]
  · intro h
    rw [read, h, bundle, Tuple.display_collect]

theorem bijection :
    Valid σ d m ↔ ∃ z : Over σ d, read σ d z = m ∧
      ∀ w : Over σ d, read σ d w = m → w = z := by
  rw [Valid, represents]
  constructor
  · rintro ⟨z,a,b,h⟩
    exact ⟨⟨z,a⟩, (factor _ _ _ _).mpr b,
      fun w hw => Subtype.ext (h _ w.property ((factor _ _ _ _).mp hw))⟩
  · rintro ⟨z,h,uniq⟩
    exact ⟨z.val,z.property,(factor _ _ _ _).mp h,
      fun w hw kw => congrArg Subtype.val (uniq ⟨w,hw⟩ ((factor _ _ _ _).mpr kw))⟩

variable (p : C.Hom Y X)

theorem natural (z : Over σ d) :
    read σ (p ≫ₜ d) (Family.change _ p z) = lift p (M.obj vec) ≫ₜ read σ d z := by
  unfold read Family.change
  rw [assoc, Tuple.display_pull]

theorem reindex (h : Valid σ d m) :
    Valid σ (p ≫ₜ d) (lift p (M.obj vec) ≫ₜ m) := by
  rw [Valid, bundle, ← Tuple.collect_pull]
  exact ChartProblem.pull _ _ _ p h

theorem local_iff (e : Epi p) :
    Valid σ (p ≫ₜ d) (lift p (M.obj vec) ≫ₜ m) ↔ Valid σ d m := by
  rw [Valid, bundle, ← Tuple.collect_pull, ChartProblem.read, Valid, ChartProblem.read]
  exact Family.descent _ _ e _ _

theorem descent (e : Epi p) (f : Section M Y configuration)
    (agree : ∀ {W} (a b : C.Hom W Y), a ≫ₜ p = b ≫ₜ p →
      lift a (M.obj vec) ≫ₜ f = lift b (M.obj vec) ≫ₜ f)
    (h : Valid σ (p ≫ₜ d) f) :
    ∃ m : Section M X configuration, Valid σ d m ∧ lift p (M.obj vec) ≫ₜ m = f ∧
      ∀ g : Section M X configuration, lift p (M.obj vec) ≫ₜ g = f → g = m := by
  have matchFields : Family.Matching p (bundle M configuration f) := by
    intro W a b eq
    rw [bundle, Tuple.collect_pull, Tuple.collect_pull, agree a b eq]
  obtain ⟨k,hk⟩ := Family.glue p _ e matchFields
  let m := configuration.display M vec k
  have eq : lift p (M.obj vec) ≫ₜ m = f := by
    unfold m
    rw [← Tuple.display_pull, hk, bundle, Tuple.display_collect]
  refine ⟨m,(local_iff σ d m p e).mp (by rwa [eq]),eq,?_⟩
  intro g same
  have unique : bundle M configuration g = k := e _ _ (by
    rw [hk, bundle, Tuple.collect_pull, same])
  rw [← Tuple.display_collect M vec configuration g]
  exact congrArg (configuration.display M vec) unique

#print axioms bijection
#print axioms natural
#print axioms local_iff
#print axioms descent
end ToposProof.Gravity.Relative
