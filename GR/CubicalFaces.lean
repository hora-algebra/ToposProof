import GR.CubicalStokes

/-!
# The two appearances of a codimension-two face

Inserting frozen coordinates in opposite orders gives equal smooth
maps on equal open domains. Thus the cells themselves agree, before
passing to integrals or to a quotient by degenerate cells.
-/
noncomputable section
namespace GR.Synthetic.Cubical
open GR.Smooth Formal Formal.Forms
variable {X : Space.{0}} {n m : ℕ}

theorem insert_insert (i : Fin (n+2)) (j : Fin (n+1)) (a b : ℝ) (x : Coord n) :
    insert i a (insert j b x) =
      insert (i.succAbove j) b (insert (j.predAbove i) a x) := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove i k with h | ⟨l,rfl⟩
  · subst k
    rw [insert,Fin.insertNth_apply_same]
    conv_rhs =>
      arg 4
      rw [← Fin.succAbove_succAbove_predAbove i j]
    simp only [insert,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · rcases Fin.eq_self_or_eq_succAbove j l with h | ⟨k,rfl⟩
    · subst l
      simp only [insert,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
    · conv_rhs =>
        arg 4
        rw [← Fin.succAbove_succAbove_succAbove_predAbove i j k]
      simp only [insert,Fin.insertNth_apply_succAbove]

private theorem compare_cells (c : Cell X m) (u v : Box n)
    (f : Map u.dom c.box.dom) (g : Map v.dom c.box.dom)
    (a : u.lo = v.lo) (b : u.hi = v.hi) (s : u.dom.carrier = v.dom.carrier)
    (h : f.fn = g.fn) :
    (⟨u,c.plot.comp (completeMap (realizeMap f))⟩ : Cell X n) =
      ⟨v,c.plot.comp (completeMap (realizeMap g))⟩ := by
  have e : u = v := by
    rcases u with ⟨⟨_,_⟩,_,_,_,_⟩
    rcases v with ⟨⟨_,_⟩,_,_,_,_⟩
    congr 2
  subst v
  have q : f = g := by
    cases f
    cases g
    congr
  rw [q]

theorem Cell.face_face (c : Cell X (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) (a b : Bool) :
    (c.face i a).face j b = (c.face (i.succAbove j) b).face (j.predAbove i) a := by
  let f := (c.box.inclusion i a).comp ((c.box.face i a).inclusion j b)
  let g := (c.box.inclusion (i.succAbove j) b).comp
    ((c.box.face (i.succAbove j) b).inclusion (j.predAbove i) a)
  have e : f.fn = g.fn := by
    funext x
    change insert i _ (insert j _ x) = insert (i.succAbove j) _ (insert (j.predAbove i) _ x)
    rw [insert_insert]
    have d : (c.box.face (i.succAbove j) b).endpoint (j.predAbove i) a = c.box.endpoint i a := by
      simp only [Box.endpoint, Box.face,Function.comp_apply,Fin.succAbove_succAbove_predAbove]
    rw [d]
    rfl
  have k : ((c.box.face i a).face j b).dom.carrier =
      ((c.box.face (i.succAbove j) b).face (j.predAbove i) a).dom.carrier :=
    congrArg (fun t => t ⁻¹' c.box.dom.carrier) e
  have h := compare_cells c _ _ f g
    (funext fun l => congrArg c.box.lo (Fin.succAbove_succAbove_succAbove_predAbove i j l).symm)
    (funext fun l => congrArg c.box.hi (Fin.succAbove_succAbove_succAbove_predAbove i j l).symm) k e
  unfold f g at h
  rw [← realize_comp,← realize_comp,complete_comp,complete_comp] at h
  exact h

end GR.Synthetic.Cubical
