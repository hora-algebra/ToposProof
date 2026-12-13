import gravity.Tangential

/-! Interpret the gluing and separation laws with arbitrary sheaf parameters.
No choice of an ordinary point or of a chart enters the formulas. -/
namespace ToposProof.Gravity.Tangent
open GR.Synthetic GR.Synthetic.Formal Base Model ToposProof.Gravity.Fans
noncomputable section
variable {X : Space.{0}} (h : GR.Synthetic.Fans X) {n : ℕ} {U : Sheaf}

abbrev paths (X : Space.{0}) := functions delta (points X)
abbrev fillers (X : Space.{0}) (n : ℕ) := functions (fan n) (points X)

def tuple (p : Hom U (points X)) (v : Fin n → Hom U (paths X))
    (hv : ∀ i, (atZero (complete X)).comp (v i) = p) :
    Morph U.space (based (complete X) (Fin n)) where
  app a := ⟨p.app a, fun i => (v i).app a, fun i => congrArg (fun f => f.app a) (hv i)⟩
  natural u a := Fibre.ext (p.natural u a) fun i => (v i).natural u a

def fill (p : Hom U (points X)) (v : Fin n → Hom U (paths X))
    (hv : ∀ i, (atZero (complete X)).comp (v i) = p) : Hom U (fillers X n) :=
  (Disk.split (Fin n) h).inv.comp (tuple p v hv)

theorem fill_at (p : Hom U (points X)) (v : Fin n → Hom U (paths X))
    (hv : ∀ i, (atZero (complete X)).comp (v i) = p)
    (i : Fin n) {A : Stage} (a : U.space.obj A) (t : Delta.obj A) :
    ((fill h p v hv).app a).app (Arrow.id A) ((Fans.axis i).app t) =
      ((v i).app a).app (Arrow.id A) t := by
  let e := (Disk.split (Fin n) h).component A
  have leg : (Disk.restrict (axes (Fin n)) i (complete X)).app ((fill h p v hv).app a)
      = (v i).app a :=
    (Disk.legs (Fin n) h i _).symm.trans
      (congrArg (fun s => s.leg i) (e.apply_symm_apply ((tuple p v hv).app a)))
  exact congrArg (fun u => u.app (Arrow.id A) t) leg

include h in
theorem glue2_valid : Law X law_glue2 := by
  simp only [Law, law_glue2, all_at, imp_at]
  intro U _ x V t y W u same
  let v : Fin 2 → Hom W (paths X) := ![E.comp (E.comp u t) x, E.comp u y]
  let p := (atZero (complete X)).comp (v 0)
  have hv (i : Fin 2) : (atZero (complete X)).comp (v i) = p := by
    fin_cases i
    · rfl
    · exact ((hold_equal _ _).mp same).symm
  apply exists_here (a := .arr f m) (M := model X) (fill h p v hv)
  apply (hold_meet _ _).mpr
  constructor
  all_goals
    apply (hold_every _).mpr
    apply (hold_equal _ _).mpr
    apply Morph.ext
    rintro A ⟨a,d⟩
  · exact fill_at h p v hv 0 a d
  · exact fill_at h p v hv 1 a d

include h in
theorem glue3_valid : Law X law_glue3 := by
  simp only [Law, law_glue3, all_at, imp_at]
  intro U _ x V t y W u z Z a eq B b eq'
  let v : Fin 3 → Hom B (paths X) :=
    ![E.comp (E.comp (E.comp (E.comp b a) u) t) x, E.comp (E.comp (E.comp b a) u) y,
      E.comp (E.comp b a) z]
  let p := (atZero (complete X)).comp (v 1)
  have hv (i : Fin 3) : (atZero (complete X)).comp (v i) = p := by
    fin_cases i
    · exact congrArg (fun q : Hom Z (points X) => E.comp b q) ((hold_equal _ _).mp eq)
    · rfl
    · exact ((hold_equal _ _).mp eq').symm
  apply exists_here (a := .arr g m) (M := model X) (fill h p v hv)
  apply (hold_meet _ _).mpr
  refine ⟨?_,(hold_meet _ _).mpr ⟨?_,?_⟩⟩
  all_goals
    apply (hold_every _).mpr
    apply (hold_equal _ _).mpr
    apply Morph.ext
    rintro A ⟨a,d⟩
  · exact fill_at h p v hv 0 a d
  · exact fill_at h p v hv 1 a d
  · exact fill_at h p v hv 2 a d

include h in
theorem separate2_valid : Law X law_separate2 := by
  simp only [Law, law_separate2, all_at, imp_at]
  intro U _ x V t y W u first Z z second
  let a : Hom Z (fillers X 2) := E.comp (E.comp (E.comp z u) t) x
  let b : Hom Z (fillers X 2) := E.comp (E.comp z u) y
  apply (hold_equal _ _).mpr
  change a = b
  apply Morph.ext
  intro A w
  let e := (Disk.split (Fin 2) h).component A
  apply e.injective
  have eq (i : Fin 2) : (e (a.app w)).leg i = (e (b.app w)).leg i := by
    refine (Disk.legs (Fin 2) h i (a.app w)).trans (Eq.trans ?_
      (Disk.legs (Fin 2) h i (b.app w)).symm)
    apply Family.ext
    intro B φ d
    let read := fun q : (fillers X 2).space.obj B =>
      q.app (Arrow.id B) ((Fans.axis i).app d)
    refine (congrArg read (a.natural φ w)).trans (Eq.trans ?_
      (congrArg read (b.natural φ w)).symm)
    dsimp only [read]
    fin_cases i
    · have same := (hold_equal _ _).mp
        (first (E.comp (E.fst Z delta) z) (E.snd Z delta))
      exact congrArg (fun q : Hom (pairSheaf Z delta) (points X) =>
        q.app (Z.space.map φ w,d)) same
    · have same := (hold_equal _ _).mp (second (E.fst Z delta) (E.snd Z delta))
      exact congrArg (fun q : Hom (pairSheaf Z delta) (points X) =>
        q.app (Z.space.map φ w,d)) same
  exact Fibre.ext (((e (a.app w)).origin 0).symm.trans
    ((congrArg (atZero _).app (eq 0)).trans ((e (b.app w)).origin 0))) eq

#print axioms glue2_valid
#print axioms glue3_valid
#print axioms separate2_valid
end
end ToposProof.Gravity.Tangent
