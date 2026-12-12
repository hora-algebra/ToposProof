import GR.RealStage
import GR.CurveTransport

/-!
# The infinitesimal clock on an open interval

Evaluation of any scalar on the unit-speed infinitesimal path has
linear coefficient equal to its ordinary derivative. One can thus
read an equation on a curve without choosing global coordinates on
its target.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan TrivSqZeroExt Filter Set
open scoped ContDiff Topology
universe u
variable {J : Set ℝ} (o : IsOpen J) {A : Stage} {X : Space.{u}}

def time : Domain Unit :=
  ⟨(fun z : Unit → ℝ => z ()) ⁻¹' J,o.preimage (continuous_apply ())⟩

abbrev Time := openSpace (time o)
abbrev LineOf (X : Space.{u}) := Morph (Time o) X

def instant {t : ℝ} (h : t ∈ J) : Pt (time o) body :=
  bodyPoint ⟨fun _ => t,h⟩

theorem all_instants (p : Pt (time o) body) : ∃ t, ∃ h : t ∈ J, instant o h = p :=
  ⟨_,(realPoint p).property,rfl⟩

def clock : VectorField (Time o) := (VectorField.components _).symm fun _ => 1

def velocity (c : LineOf o X) : LineOf o (T X) := (T.map c).comp (clock o).sectionMap

variable {o}

theorem velocity_foot (c : LineOf o X) (s : (Time o).obj A) :
    (T.projection X).app ((velocity o c).app s) = c.app s :=
  c.natural (reduceBase A) ((clock o).sectionMap.app s)

def Along (c : LineOf o X) := {w : LineOf o (T X) //
  ∀ {A : Stage} (s : (Time o).obj A), (T.projection X).app (w.app s) = c.app s}

def speed (c : LineOf o X) : Along c := ⟨velocity o c,velocity_foot c⟩

def Along.atPoint {c : LineOf o X} (w : Along c) (s : (Time o).obj A) : TangentAt X (c.app s) :=
  ⟨w.val.app s,w.property s⟩

def Horizontal (K : Connector X) {c : LineOf o X} (w : Along c) : Prop :=
  ∀ {A : Stage} (s : (Time o).obj A),
    K.map.app ((velocity o w.val).app s) = (zeroPath (X:=X) (c.app s)).val

def FreeFall (K : Connector X) (c : LineOf o X) : Prop := Horizontal K (speed c)

def readTime (f : Functions (time o)) : ℝ → ℝ := fun t => value f (fun _ => t)

theorem readTime_smooth (f : Functions (time o)) : ContDiffOn ℝ ∞ (readTime f) J :=
  (value_smooth f).comp (contDiffOn_pi.mpr fun _ => contDiffOn_id) fun _ a => a

theorem readTime_value (f : Functions (time o)) {t : ℝ} (ht : t ∈ J) :
    readTime f t = f.val body (instant o ht) := by
  obtain ⟨g,rfl⟩ := (smoothEquiv _).surjective f
  unfold readTime value
  rw [RingEquiv.symm_apply_apply]
  exact ext_val g.val ⟨_,ht⟩

theorem readTime_deriv (f : Functions (time o)) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (readTime f)
      (f.val body.tangent ((clock o).sectionMap.app (instant o ht))).snd t := by
  obtain ⟨g,rfl⟩ := (smoothEquiv _).surjective f
  let p : Point (time o) := ⟨fun _ => t,ht⟩
  have b : HasDerivAt (fun r : ℝ => fun _ : Unit => r) (dir ()) t := by
    apply hasDerivAt_pi.mpr
    rintro ⟨⟩
    simpa [dir] using hasDerivAt_id' t
  have d := (GR.Smooth.diff g p).hasFDerivAt.comp_hasDerivAt t b
  have e : (clock o).sectionMap.app (instant o ht) = liftPoint (bodyPoint p) (axis ()) := by
    apply Subtype.ext
    funext i
    cases i
    rfl
  rw [e]
  change HasDerivAt (readTime _) (slope (realize g) (bodyPoint p) (axis ())) t
  rw [synthetic_derivative]
  unfold readTime value
  rw [RingEquiv.symm_apply_apply]
  exact d

theorem deriv_from_clock (f : Functions (time o)) {u : ℝ → ℝ}
    (h : ∀ t, ∀ m : t ∈ J, u t = f.val body (instant o m)) {t : ℝ} (m : t ∈ J) :
    HasDerivAt u (f.val body.tangent ((clock o).sectionMap.app (instant o m))).snd t :=
  (readTime_deriv f m).congr_of_eventuallyEq (eventually_of_mem (o.mem_nhds m)
    fun r hr => (h r hr).trans (readTime_value f hr).symm)

end GR.Synthetic.Motion
