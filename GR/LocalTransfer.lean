import GR.ProbeTransfer

/-!
# Equivalence of spaces of fields

Restriction to matching probes characterizes the action of every local
map on fields. The construction respects composition. In particular a
locally represented equivalence has inverse pullbacks on global fields.
-/
noncomputable section
namespace GR.Synthetic.FieldKind
open GR.Smooth
variable {X Y Z : Space.{0}} {P : FieldKind} {hx : Fans X} {hy : Fans Y} {hz : Fans Z}

structure Ready (P : FieldKind) {X : Space.{0}} (h : Fans X) : Prop where
  glues : P.Glues
  descent : P.Descends h
  separated : ProbeSeparated X

variable (dx : P.Ready hx) (dy : P.Ready hy) (dz : P.Ready hz)

def change (dx : P.Ready hx) (dy : P.Ready hy) (a : LocalMap X Y) (y : P.obj Y) :=
  (P.exists_pull a hy y hx dx.glues dx.descent dy.separated).choose

theorem change_spec (a : LocalMap X Y) (y : P.obj Y) :
    P.Correspond a hy y hx (change dx dy a y) :=
  (P.exists_pull a hy y hx dx.glues dx.descent dy.separated).choose_spec.1

theorem change_comp (a : LocalMap X Y) (b : LocalMap Y Z) (z : P.obj Z) :
    change dx dy a (change dy dz b z) = change dx dz (b.comp a) z := by
  refine P.unique_pull _ _ _ _ dx.glues dx.descent ?_ (change_spec dx dz (b.comp a) z)
  intro I _ U p q eq
  apply P.local_eq dx.glues
  intro x
  obtain ⟨V,k,hx,r,hr⟩ := a.localize p x
  have em : Matches b.act r (q.pre (.inc k)) := fun w =>
    (congrArg b.act (hr w).symm).trans (eq.pre (.inc k) w)
  refine ⟨V,k,hx,?_⟩
  rw [P.cut_pre,P.cut_pre,change_spec dx dy a _ _ _ hr, change_spec dy dz b _ _ _ em]

theorem change_etale (f : Morph X Y) (e : Etale f) (y : P.obj Y) :
    change dx dy (.ofEtale f e) y = P.pull hx hy f e y := by
  refine P.unique_pull _ _ _ _ dx.glues dx.descent (change_spec dx dy _ _) ?_
  intro I _ U p q h
  have eq : f.comp p.map = q.map := dy.separated h
  let r : Probe U Y := ⟨f.comp p.map,Etale.comp e p.etale⟩
  have er : r = q := Probe.ext eq
  exact (P.compose _ _ _ p.map f p.etale e y).trans (congrArg (fun t => P.test hy t y) er)

theorem change_inv (e : LocalEquiv X Y) (y : P.obj Y) :
    change dy dx e.invMap (change dx dy e.toMap y) = y := by
  refine P.unique_pull _ _ _ _ dy.glues dy.descent (change_spec dy dx e.invMap _) ?_
  intro I _ U p q h
  exact (change_spec dx dy e.toMap y q p (e.symm.reverse h)).symm

def equivalence (dx : P.Ready hx) (dy : P.Ready hy) (e : LocalEquiv X Y) :
    P.obj Y ≃ P.obj X where
  toFun := change dx dy e.toMap
  invFun := change dy dx e.invMap
  left_inv := change_inv dx dy e
  right_inv := change_inv dy dx e.symm

end GR.Synthetic.FieldKind
