import GR.Clock

/-!
# Parallel fields and metric preservation on finite curves

A field along a curve gives a square at every instant, with velocity
and field as sides. Its horizontality uses only the connector and the
constant path. Metric compatibility gives conservation on the entire
connected interval, including at generalized instants.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan Set
universe u v
variable {J : Set ℝ} {o : IsOpen J} {A : Stage} {X : Space.{u}} {Y : Space.{v}}
  {c : LineOf o X} {K : Connector X} {L : Connector Y} {w z : Along c}

def Along.square (w : Along c) (s : (Time o).obj A) :
    Square ((speed c).atPoint s) (w.atPoint s) :=
  ⟨(velocity o w.val).app s,w.property ((clock o).sectionMap.app s),velocity_foot w.val s⟩

theorem horizontal_iff :
    Horizontal K w ↔ ∀ {B : Stage} (s : (Time o).obj B), K.Horizontal (w.square s) :=
  ⟨fun h _ s => Subtype.ext (h s),fun h _ s => congrArg Subtype.val (h s)⟩

def Along.through (f : Morph X Y) (w : Along c) : Along (f.comp c) :=
  ⟨(T.map f).comp w.val, fun {A} s => (f.natural (reduceBase A) _).trans
    (congrArg f.app (w.property s))⟩

theorem horizontal_through (f : Morph X Y) (e : Etale f)
    (h : (T.map f).comp K.map = L.map.comp (T.map (T.map f))) :
    Horizontal L (w.through f) ↔ Horizontal K w :=
  (horizontal_iff.trans (show (∀ {B : Stage} (s : (Time o).obj B),
    L.Horizontal ((w.through f).square s)) ↔ _ from
      ⟨fun a _ s => (K.horizontal_through L f e h (w.square s)).mp (a s),
       fun a _ s => (K.horizontal_through L f e h (w.square s)).mpr (a s)⟩)).trans
    horizontal_iff.symm

theorem freeFall_through (f : Morph X Y) (e : Etale f)
    (h : (T.map f).comp K.map = L.map.comp (T.map (T.map f))) :
    FreeFall L (f.comp c) ↔ FreeFall K c :=
  horizontal_through (w:=speed c) f e h

def pairing (g : Bilinear X) (w z : Along c) : Functions (time o) := by
  refine ⟨fun _ s => g.value (w.atPoint s) (z.atPoint s),?_⟩
  intro B C φ s
  refine (g.val.property _ _ φ (.of (c.app s) (Tensor.two (w.atPoint s) (z.atPoint s)))).trans ?_
  refine congrArg (g.val.val C) (PathTuple.ext (c.natural φ s) ?_)
  rintro (_|_)
  · exact z.val.natural φ s
  · exact w.val.natural φ s

variable {g : Bilinear X}

theorem pairing_deriv (co : K.Compatible g) (hz : PairsZero g)
    (hw : Horizontal K w) (hu : Horizontal K z) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (readTime (pairing g w z)) (0 : ℝ) t := by
  have h := readTime_deriv (pairing g w z) ht
  let s := instant o ht
  have e : (g.value (w.square s).leg (z.square s).leg).snd = 0 := by
    rw [co,show K.eval (w.square s) = _ from horizontal_iff.mp hw s,
      show K.eval (z.square s) = _ from horizontal_iff.mp hu s,
      (hz _).1,(hz _).2,zero_add]
  exact e ▸ (show HasDerivAt _ (g.value (w.square s).leg (z.square s).leg).snd t from h)

theorem pairing_constant (co : K.Compatible g) (hz : PairsZero g)
    (hw : Horizontal K w) (hu : Horizontal K z) (con : IsPreconnected J)
    {a : ℝ} (ha : a ∈ J) :
    pairing g w z = smoothEquiv _ (C _ (g.value (w.atPoint (instant o ha))
      (z.atPoint (instant o ha)))) := by
  have d := fun t ht => pairing_deriv co hz hw hu (t:=t) ht
  apply body_detects
  intro p
  obtain ⟨t,m,rfl⟩ := all_instants o p
  have e := o.is_const_of_deriv_eq_zero con
    (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
    (fun {t} ht => (d t ht).deriv) m ha
  rw [readTime_value _ m,readTime_value _ ha] at e
  exact e

end GR.Synthetic.Motion
