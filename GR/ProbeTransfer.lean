import GR.ChartTheory

/-!
# Transport of fields under locally represented equivalences

Lift a change of presentation over small opens, then glue the results.
The universal property quantifies over all matching probes, so it is
independent of choices of small domains and of representatives.
-/
noncomputable section
namespace GR.Synthetic.FieldKind
open GR.Smooth
variable (P : FieldKind) {X Y : Space.{0}} {I J : Type} [Fintype I] [Fintype J]
  {U : Domain I} {W : Domain J} (a : LocalMap X Y) (hy : Fans Y) (y : P.obj Y)

def Represents (p : Probe U X) (t : P.At U) : Prop :=
  ∀ {J : Type} [Fintype J] {W : Domain J} (r : Probe W (openSpace U)) (q : Probe W Y),
    Matches a.act (p.pre r) q → P.onProbe r t = P.test hy q y

theorem represents_unique (gl : P.Glues) (p : Probe U X)
    {s t : P.At U} (hs : P.Represents a hy y p s) (ht : P.Represents a hy y p t) : s = t := by
  apply P.local_eq gl
  intro x
  obtain ⟨V,k,hx,q,hq⟩ := a.localize p x
  exact ⟨V,k,hx,(hs _ q hq).trans (ht _ q hq).symm⟩

theorem represents_pre (p : Probe U X) {t : P.At U} (h : P.Represents a hy y p t)
    (r : Probe W (openSpace U)) : P.Represents a hy y (p.pre r) (P.onProbe r t) := by
  intro K _ D k q hq
  rw [P.on_pre]
  exact h (r.pre k) q hq

theorem represents_exists (gl : P.Glues) (sep : ProbeSeparated Y) (p : Probe U X) :
    ∃ t : P.At U, P.Represents a hy y p t := by
  choose V sub mem q hq using a.localize p
  let z := fun x => P.test hy (q x) y
  have compat : P.Agree V z := by
    intro x t
    let l : Probe (meet (V x) (V t)) (openSpace (V x)) := .inc (fun _ h => h.1)
    let r : Probe (meet (V x) (V t)) (openSpace (V t)) := .inc (fun _ h => h.2)
    have eq : (q x).pre l = (q t).pre r := Probe.ext (sep fun u =>
      ((hq x).pre l u).symm.trans ((hq t).pre r u))
    exact (P.test_pre hy _ l _).trans
      ((congrArg (fun b => P.test hy b y) eq).trans (P.test_pre hy _ r _).symm)
  obtain ⟨t,ht,_⟩ := gl V sub mem z compat
  refine ⟨t,?_⟩
  intro J _ W r b hb
  apply P.local_eq gl
  intro x
  let c := realPoint (r.value x)
  obtain ⟨L,k,hx,s,hs⟩ := r.shrink (sub c) x (mem c)
  have eq : b.pre (.inc k) = (q c).pre s := by
    apply Probe.ext
    apply sep
    intro u
    refine ((hb.pre (.inc k)) u).symm.trans ?_
    change a.act ((p.pre (r.pre (.inc k))).value u) = _
    rw [← hs]
    exact (hq c).pre s u
  refine ⟨L,k,hx,?_⟩
  have e : P.onProbe (.inc (sub c)) t = P.test hy (q c) y := ht c
  unfold cut
  rw [P.on_pre,← hs,← P.on_pre,e,P.test_pre,P.test_pre,eq]

variable (hx : Fans X)

def Correspond (x : P.obj X) : Prop :=
  ∀ {I : Type} [Fintype I] {U : Domain I} (p : Probe U X) (q : Probe U Y),
    Matches a.act p q → P.test hx p x = P.test hy q y

theorem unique_pull (gl : P.Glues) (dx : P.Descends hx) {x x' : P.obj X}
    (h : P.Correspond a hy y hx x) (k : P.Correspond a hy y hx x') : x = x' := by
  apply P.test_ext dx
  intro I _ U p
  apply P.local_eq gl
  intro z
  obtain ⟨V,i,hz,q,hq⟩ := a.localize p z
  refine ⟨V,i,hz,?_⟩
  rw [P.cut_pre,P.cut_pre,h _ _ hq,k _ _ hq]

theorem exists_pull (gl : P.Glues) (dx : P.Descends hx) (sep : ProbeSeparated Y) :
    ∃! x : P.obj X, P.Correspond a hy y hx x := by
  let z {I : Type} [Fintype I] {U : Domain I} (p : Probe U X) :=
    (P.represents_exists a hy y gl sep p).choose
  have h {I : Type} [Fintype I] {U : Domain I} (p : Probe U X) :
      P.Represents a hy y p (z p) := (P.represents_exists _ _ _ gl sep p).choose_spec
  obtain ⟨x,tx,_⟩ := dx (fun p => z p) (fun p r => P.represents_unique a hy y gl _
    (P.represents_pre a hy y p (h p) r) (h (p.pre r)))
  have c : P.Correspond a hy y hx x := by
    intro I _ U p q k
    rw [tx]
    exact (P.identity _ _).symm.trans (h p (.id U) q k)
  exact ⟨x,c,fun _ e => P.unique_pull _ _ _ _ gl dx e c⟩

end GR.Synthetic.FieldKind
