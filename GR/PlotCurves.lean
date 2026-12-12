import GR.LocalReality

/-!
# Effective descent for ordinary curves into the sheaf of plots

The local smooth paths defined using representatives give exactly
the curves into the associated sheaf. The statement also applies
to internal paths as targets.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Set
universe u
variable {X : Space.{u}} {Y : Space.{1}} {f : Morph X Y}
  {J : Set ℝ} {o : IsOpen J} {x : ℝ → X.obj body}

theorem sheaf_separated (s : ProbeSeparated X) (h : LocalIso f) (sy : IsSheaf Y) :
    ProbeSeparated Y := by
  intro I _ U c d e
  apply (mapsInto Y).local_eq (glues_maps sy)
  intro t
  obtain ⟨V,i,p,v,k⟩ := lift_open h c t
  obtain ⟨W,j,q,w,b⟩ := lift_open h d t
  have l : (meet V W).carrier ⊆ V.carrier := fun _ a => a.1
  have r : (meet V W).carrier ⊆ W.carrier := fun _ a => a.2
  have m : v.comp (includeOpen l) = w.comp (includeOpen r) := by
    apply s
    intro y
    apply (realEquiv h).injective
    exact (congrArg (fun z => z.app ((includeOpen l).app (bodyPoint y))) k).trans
      ((e ⟨y.val,i (l y.property)⟩).trans
        (congrArg (fun z => z.app ((includeOpen r).app (bodyPoint y))) b).symm)
  exact ⟨_,l.trans i,⟨p,q⟩,(congrArg (fun a => a.comp (includeOpen l)) k.symm).trans
    ((congrArg f.comp m).trans (congrArg (fun a => a.comp (includeOpen r)) b))⟩

theorem time_local_eq (sy : IsSheaf Y) {v w : LineOf o Y}
    (e : ∀ t ∈ J, ∃ (D : Set ℝ) (l : IsOpen D) (i : D ⊆ J),
      t ∈ D ∧ v.comp (Motion.cut o l i) = w.comp (Motion.cut o l i)) : v = w := by
  apply (mapsInto Y).local_eq (glues_maps sy)
  intro t
  obtain ⟨D,l,i,m,k⟩ := e (t.val ()) t.property
  exact ⟨time l,fun _ h => i h,m,k⟩

def Represents (f : Morph X Y) (c : LineOf o Y) (x : ℝ → X.obj body) : Prop :=
  ∀ t, ∀ m : t ∈ J, c.app (instant o m) = f.app (x t)

theorem Represents.cutTo {c : LineOf o Y} (p : Represents f c x)
    {D : Set ℝ} (l : IsOpen D) (i : D ⊆ J) :
    Represents f (c.comp (Motion.cut o l i)) x := fun t m => p t (i m)

theorem Represents.smooth {c : LineOf o Y} (p : Represents f c x) (h : LocalIso f) :
    SmoothPath X J x := by
  intro t m
  obtain ⟨D,l,i,k,d,e⟩ := lift_time h c m
  refine ⟨D,l,k,d,fun r b => (realEquiv h).injective ?_⟩
  exact (congrArg (fun z => z.app (instant l b)) e).trans (p r (i b))

theorem Represents.unique {c d : LineOf o Y} (s : ProbeSeparated Y)
    (p : Represents f c x) (q : Represents f d x) : c = d := by
  apply s
  intro t
  obtain ⟨r,m,e⟩ := all_instants o (bodyPoint t)
  rw [← e]
  exact (p r m).trans (q r m).symm

theorem plot_of_smooth (o : IsOpen J) (s : ProbeSeparated X) (h : LocalIso f)
    (sy : IsSheaf Y) (p : SmoothPath X J x) : ∃! c : LineOf o Y, Represents f c x := by
  have sep : ProbeSeparated Y := sheaf_separated s h sy
  have localData (t : Point (time o)) := p.around o (show t.val () ∈ J from t.property)
  choose D m d e using localData
  let U (t : Point (time o)) := time (D t).opened
  have sub (t : Point (time o)) : (U t).carrier ⊆ (time o).carrier := fun _ b => (D t).sub b
  let z (t : Point (time o)) := f.comp (d t)
  have a : (mapsInto Y).Agree U z := by
    intro t r
    apply sep
    intro b
    exact congrArg f.app (((e t) (b.val ()) b.property.1).trans ((e r) _ b.property.2).symm)
  obtain ⟨c,b,_⟩ := glues_maps sy U sub m z a
  have k : Represents f c x := by
    intro t r
    let q : Point (time o) := ⟨fun _ => t,r⟩
    exact (congrArg (fun y : Morph (openSpace (U q)) Y => y.app (instant (D q).opened (m q)))
      (b q)).trans (congrArg f.app (e q t (m q)))
  exact ⟨c,k,fun _ a => Represents.unique sep a k⟩

end GR.Synthetic.Motion
