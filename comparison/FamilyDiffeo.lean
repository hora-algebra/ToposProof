import comparison.FamilyTerminal
import comparison.Covariance

/-! Diffeomorphisms of ℝ⁴ acting on global solution arrows. A tangent vector a at
x is carried to b at φ(x) when φ(x + d a) = φ(x) + d b for all infinitesimal d, at
every stage. This describes the pullback of the metric and observer on 1 × V, and
the comparison with the earlier plot solutions commutes with it. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime GR.Smooth
open Base Model Four Coordinates Koszul
open scoped ContDiff Manifold
noncomputable section

variable {Y : Sheaf}

namespace Change
variable (φ : Change)

/-- The coordinate change as an endomorphism of the internal vector space V. -/
def onEvents : Hom V V := tabulate fun a => onV (Families.lift (φ.map a) (φ.smooth a))

def Carries (x a b : Hom Y V) : Prop :=
  ∀ {Z : Sheaf} (s : Hom Z Y) (d : Hom Z delta),
    φ.onEvents.comp (Jet.advance (x.comp s) d (a.comp s)) =
      Jet.advance (φ.onEvents.comp (x.comp s)) d (b.comp s)

/-- The fields m' are the pullback of m: the pairing is evaluated on carried
vectors, and the observer of m' is carried to the observer of m. -/
def Pullback (m m' : Relative.Fields terminal) : Prop :=
  (∀ {Y : Sheaf} (x a a' b b' : Hom Y V), φ.Carries x a a' → φ.Carries x b b' →
    apply₂ ((form (Relative.matrix m')).comp (event x)) a b =
      apply₂ ((form (Relative.matrix m)).comp (event (φ.onEvents.comp x))) a' b') ∧
  ∀ {Y : Sheaf} (x : Hom Y V), φ.Carries x ((Relative.velocity m').comp (event x))
    ((Relative.velocity m).comp (event (φ.onEvents.comp x)))

abbrev family : ParamChange pointDomain := ParamChange.const pointDomain φ

theorem scalars_event (f : Functions (total pointDomain)) (p : Hom Y (Whole pointDomain)) :
    (scalars pointDomain f).comp p = (onV (slice origin f)).comp (Relative.two p) := by
  have e : p = (Base.lift (E := E) point V).comp (event (Relative.two p)) := by
    apply Morph.ext
    intro A y
    exact Prod.ext (congrArg (fun q : Hom Y (Param pointDomain) => q.app y)
      (point_unique (Relative.one p) (point.comp (E.bang Y)))) rfl
  have k := congrArg (fun q : Hom (Relative.World terminal) line =>
    q.comp (event (Relative.two p))) (scalars_point f)
  refine (congrArg (scalars pointDomain f).comp e).trans ?_
  exact k

theorem slice_map (a : K) :
    slice origin (φ.family.mapF a) = Families.lift (φ.map a) (φ.smooth a) := by
  apply read_injective
  funext v
  rw [read_slice, JointlySmooth.value, read_lift]
  rfl

theorem shear_event (p : Hom Y (Whole pointDomain)) :
    Relative.two (φ.family.shear.comp p) = φ.onEvents.comp (Relative.two p) := by
  apply Coordinates.ext
  intro a
  change (Coordinates.read (vector φ.family.mapF) a).comp p =
    (Coordinates.read φ.onEvents a).comp (Relative.two p)
  rw [vector, Coordinates.entry, onEvents, Coordinates.entry, scalars_event, slice_map]

theorem carries_iff (p : Hom Y (Whole pointDomain)) (a b : Hom Y V) :
    φ.Carries (Relative.two p) a b ↔ φ.family.Pushes p a b := by
  have both {Z : Sheaf} (s : Hom Z Y) (d : Hom Z delta) :
      φ.family.shear.comp (Relative.step (p.comp s) (a.comp s) d) =
        Relative.step (φ.family.shear.comp (p.comp s)) (b.comp s) d ↔
      φ.onEvents.comp (Jet.advance ((Relative.two p).comp s) d (a.comp s)) =
        Jet.advance (φ.onEvents.comp ((Relative.two p).comp s)) d (b.comp s) := by
    have l := φ.shear_event (Relative.step (p.comp s) (a.comp s) d)
    have r := φ.shear_event (p.comp s)
    have right : Relative.two (Relative.step (φ.family.shear.comp (p.comp s)) (b.comp s) d) =
        Jet.advance (φ.onEvents.comp ((Relative.two p).comp s)) d (b.comp s) :=
      congrArg (fun q => Jet.advance q d (b.comp s)) r
    constructor
    · intro e
      exact l.symm.trans ((congrArg Relative.two e).trans right)
    · intro e
      apply Morph.ext
      intro A z
      refine Prod.ext rfl ?_
      exact congrArg (fun q : Hom Z V => q.app z) (l.trans (e.trans right.symm))
  exact ⟨fun h _ s d => (both s d).mpr (h s d), fun h _ s d => (both s d).mp (h s d)⟩

abbrev spread (m : Relative.Fields terminal) : Relative.Fields (Param pointDomain) :=
  Relative.along (E.bang (Param pointDomain)) m

theorem spread_matrix (m : Relative.Fields terminal) (p : Hom Y (Whole pointDomain)) :
    (form (Relative.matrix (spread m))).comp p =
      (form (Relative.matrix m)).comp (event (Relative.two p)) := by
  rw [Lorentz.form_pull, Lorentz.form_pull]
  rfl

theorem pullback_family (m m' : Relative.Fields terminal) :
    φ.Pullback m m' ↔ φ.family.Pulls (spread m) (spread m') := by
  constructor
  · rintro ⟨g,u⟩
    constructor
    · intro Y p v w
      have e := g (Relative.two p) v _ w _
        ((φ.carries_iff p _ _).mpr (φ.family.pushes p v))
        ((φ.carries_iff p _ _).mpr (φ.family.pushes p w))
      rw [spread_matrix, spread_matrix, shear_event]
      exact e
    · intro Y p
      have e := (φ.family.pushes_iff p _ _).mp ((φ.carries_iff p _ _).mp (u (Relative.two p)))
      refine e.symm.trans ?_
      rw [← shear_event]
      rfl
  · rintro ⟨g,u⟩
    constructor
    · intro Y x a a' b b' ha hb
      let p := (Base.lift (E := E) point V).comp (event x)
      have ea := (φ.family.pushes_iff p _ _).mp ((φ.carries_iff p a a').mp ha)
      have eb := (φ.family.pushes_iff p _ _).mp ((φ.carries_iff p b b').mp hb)
      have e := g p a b
      rw [spread_matrix, spread_matrix, shear_event, ← ea, ← eb] at e
      exact e
    · intro Y x
      let p := (Base.lift (E := E) point V).comp (event x)
      apply (φ.carries_iff p _ _).mpr
      apply (φ.family.pushes_iff p _ _).mpr
      have e := u p
      refine Eq.trans ?_ e.symm
      have k := φ.shear_event p
      change (Relative.velocity m).comp (event (φ.onEvents.comp x)) =
        (Relative.velocity m).comp (event (Relative.two (φ.family.shear.comp p)))
      rw [k]
      rfl
end Change

theorem fields_ordinary (g : Label → Label → Fn whole) (u : Label → Fn whole) :
    (fields pointDomain (Change.spread (ordinary g u))).val =
      (fun i j _ => read (g i j), fun i _ => read (u i)) := by
  have hg (i j : Label) : JointlySmooth pointDomain fun _ => read (g i j) :=
    ParamChange.const_smooth (read_smooth (g i j))
  have hu (i : Label) : JointlySmooth pointDomain fun _ => read (u i) :=
    ParamChange.const_smooth (read_smooth (u i))
  have sg (i j : Label) : slice origin (hg i j).function = g i j := by
    apply read_injective
    funext v
    rw [read_slice, JointlySmooth.value]
  have su (i : Label) : slice origin (hu i).function = u i := by
    apply read_injective
    funext v
    rw [read_slice, JointlySmooth.value]
  have e : Change.spread (ordinary g u) =
      unknown (fun i j => (hg i j).function) (fun i => (hu i).function) := by
    have k := unknown_point (fun i j => (hg i j).function) (fun i => (hu i).function)
    simp only [sg, su] at k
    rw [← k]
    change (unknown _ _).comp (Base.lift (E := E) (point.comp (E.bang _)) V) = _
    rw [point_bang]
    rfl
  rw [e]
  refine (read_unknown _ _).trans ?_
  simp only [JointlySmooth.value]

/-- The internal pullback is given by the usual Jacobian formulas. -/
theorem pullback_ordinary (φ : Change) (g g' : Label → Label → Fn whole)
    (u u' : Label → Fn whole) :
    φ.Pullback (ordinary g u) (ordinary g' u') ↔
      (fun i j => read (g' i j)) = φ.onTensor (fun i j => read (g i j)) ∧
      (fun i => read (u' i)) = φ.onVector (fun i => read (u i)) := by
  rw [φ.pullback_family, ParamChange.pulls_iff, fields_ordinary, fields_ordinary]
  constructor
  · intro e
    constructor
    · funext i j
      exact congrArg (fun z : (Label → Label → Point pointDomain → Spacetime → ℝ) ×
        (Label → Point pointDomain → Spacetime → ℝ) => z.1 i j origin) e
    · funext i
      exact congrArg (fun z : (Label → Label → Point pointDomain → Spacetime → ℝ) ×
        (Label → Point pointDomain → Spacetime → ℝ) => z.2 i origin) e
  · rintro ⟨a,b⟩
    refine Prod.ext ?_ ?_
    · funext i j p
      exact congrFun (congrFun a i) j
    · funext i p
      exact congrFun b i

variable (Λ κ : Flat.Scalar) (S : Flat.Tensor)
  (e : Spacetime ≃ₘ⟮𝓘(ℝ, Label → ℝ), 𝓘(ℝ, Label → ℝ)⟯ Spacetime)

/-- For arrows over data related by a diffeomorphism, the internal pullback
relation is the action on the earlier plot solutions. -/
theorem global_natural (h : Relative.Checked) (laws : Jet.Certified)
    (w : Relative.Arrows (flatData Λ κ S))
    (w' : Relative.Arrows (flatData (scalarAlong (rechart e) Λ) (scalarAlong (rechart e) κ)
      (sourceAlong (rechart e) S))) :
    (ofDiffeomorph e).Pullback (Relative.value _ w) (Relative.value _ w') ↔
      toEarlier _ _ _ h laws w' =
        Jet.pull (rechart e) Λ κ S laws (toEarlier Λ κ S h laws w) := by
  obtain ⟨z,rfl⟩ := (recovered Λ κ S h laws).surjective w
  obtain ⟨z',rfl⟩ := (recovered _ _ _ h laws).surjective w'
  have left := pullback_ordinary (ofDiffeomorph e) (fun i j => z.val.1.g.val 0 i j)
    (fun i j => z'.val.1.g.val 0 i j) (fun i => z.val.2.val 0 i) (fun i => z'.val.2.val 0 i)
  rw [recovered_value, recovered_value, earlier_agrees, earlier_agrees,
    ← Jet.diffeomorphism, (Jet.correspondence _ _ _ laws).apply_eq_iff_eq,
    ← (coordinates _ _ _).apply_eq_iff_eq, Subtype.ext_iff, coordinates_natural]
  rw [Prod.ext_iff]
  exact left

/-- The recovered solution of the transferred data is the internal pullback. -/
theorem recovered_natural (h : Relative.Checked) (laws : Jet.Certified)
    (z : SmoothSpacetimes Λ κ S) :
    (ofDiffeomorph e).Pullback (Relative.value _ (recovered Λ κ S h laws z))
      (Relative.value _ (recovered _ _ _ h laws (ordinaryTransfer (rechart e) Λ κ S z))) := by
  apply (global_natural Λ κ S e h laws _ _).mpr
  rw [earlier_agrees, earlier_agrees, Jet.diffeomorphism]

#print axioms pullback_ordinary
#print axioms global_natural
#print axioms recovered_natural
end
end ToposProof.Gravity.Families
