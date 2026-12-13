import gravity.TangentModel

/-! Equality and existence of mutually annihilating coordinates. -/
namespace ToposProof.Gravity.Tangent
open GR.Synthetic GR.Synthetic.Formal Base Model ToposProof.Gravity.Fans
noncomputable section
variable (X : Space.{0})

theorem orthogonal2_valid : Law X law_orthogonal2 := by
  simp only [Law, law_orthogonal2, eval, interpBind, hold_every, interpBinary, hold_equal]
  apply Morph.ext
  rintro A ⟨_,z⟩
  exact joint (n := 2) z 0 1

theorem orthogonal3_valid : Law X law_orthogonal3 := by
  simp only [Law, law_orthogonal3, eval, interpBind, hold_every, interpBinary, hold_meet,
    hold_equal]
  refine ⟨?_,?_,?_⟩
  all_goals
    apply Morph.ext
    rintro A ⟨_,z⟩
  · exact joint (n := 3) z 0 1
  · exact joint (n := 3) z 0 2
  · exact joint (n := 3) z 1 2

theorem ext2_valid : Law X law_ext2 := by
  simp only [Law, law_ext2, all_at, imp_at]
  intro U _ x V t y W u h Z z k
  apply (hold_equal _ _).mpr
  apply Morph.ext
  intro A a
  apply Fans.ext (n := 2)
  intro i
  fin_cases i
  · exact congrArg (fun f : Hom W delta => f.app (z.app a)) ((hold_equal _ _).mp h)
  · exact congrArg (fun f : Hom Z delta => f.app a) ((hold_equal _ _).mp k)

theorem ext3_valid : Law X law_ext3 := by
  simp only [Law, law_ext3, all_at, imp_at]
  intro U _ x V t y W u h Z z k B b l
  apply (hold_equal _ _).mpr
  apply Morph.ext
  intro A a
  apply Fans.ext (n := 3)
  intro i
  fin_cases i
  · exact congrArg (fun f : Hom W delta => f.app (z.app (b.app a))) ((hold_equal _ _).mp h)
  · exact congrArg (fun f : Hom Z delta => f.app (b.app a)) ((hold_equal _ _).mp k)
  · exact congrArg (fun f : Hom B delta => f.app a) ((hold_equal _ _).mp l)

theorem covers2_valid : Law X law_covers2 := by
  simp only [Law, law_covers2, all_at, imp_at]
  intro U _ x V t y W u h
  let v : Fin 2 → Hom W delta := ![E.comp (E.comp u t) x, E.comp u y]
  have hv (A) (a : W.space.obj A) : Disk.Joint (fun i => inc.app ((v i).app a)) := by
    have cross : inc.app ((v 0).app a) * inc.app ((v 1).app a) = 0 :=
      congrArg (fun f : Hom W line => f.app a) ((hold_equal _ _).mp h)
    intro i j
    fin_cases i <;> fin_cases j
    · exact square _
    · exact cross
    · exact (mul_comm _ _).trans cross
    · exact square _
  apply exists_here (a := f) (M := model X) (assemble v hv)
  apply (hold_meet _ _).mpr
  exact ⟨(hold_equal _ _).mpr (component v hv 0), (hold_equal _ _).mpr (component v hv 1)⟩

theorem covers3_valid : Law X law_covers3 := by
  simp only [Law, law_covers3, all_at, imp_at]
  intro U _ x V t y W u z Z b h
  let v : Fin 3 → Hom Z delta := ![E.comp (E.comp (E.comp b u) t) x,
    E.comp (E.comp b u) y, E.comp b z]
  obtain ⟨h₁,h'⟩ := (hold_meet _ _).mp h
  obtain ⟨h₂,h₃⟩ := (hold_meet _ _).mp h'
  have hv (A) (a : Z.space.obj A) : Disk.Joint (fun i => inc.app ((v i).app a)) := by
    have c₁ : inc.app ((v 0).app a) * inc.app ((v 1).app a) = 0 :=
      congrArg (fun f : Hom Z line => f.app a) ((hold_equal _ _).mp h₁)
    have c₂ : inc.app ((v 0).app a) * inc.app ((v 2).app a) = 0 :=
      congrArg (fun f : Hom Z line => f.app a) ((hold_equal _ _).mp h₂)
    have c₃ : inc.app ((v 1).app a) * inc.app ((v 2).app a) = 0 :=
      congrArg (fun f : Hom Z line => f.app a) ((hold_equal _ _).mp h₃)
    intro i j
    fin_cases i <;> fin_cases j
    · exact square _
    · exact c₁
    · exact c₂
    · exact (mul_comm _ _).trans c₁
    · exact square _
    · exact c₃
    · exact (mul_comm _ _).trans c₂
    · exact (mul_comm _ _).trans c₃
    · exact square _
  apply exists_here (a := g) (M := model X) (assemble v hv)
  apply (hold_meet _ _).mpr
  refine ⟨(hold_equal _ _).mpr (component v hv 0), (hold_meet _ _).mpr ?_⟩
  exact ⟨(hold_equal _ _).mpr (component v hv 1), (hold_equal _ _).mpr (component v hv 2)⟩

end
end ToposProof.Gravity.Tangent
