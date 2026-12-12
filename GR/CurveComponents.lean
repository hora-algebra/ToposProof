import GR.AlongCurve
import GR.OpenEtale

/-!
# Reading and constructing smooth curves and fields in a chart

The values at real instants determine a whole map with time domain.
A field is determined by its components at those instants as well.
The mixed coefficient of its double path is the ordinary derivative
of those components.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Fan TrivSqZeroExt Set
open scoped ContDiff
variable {I : Type} [Fintype I] {U : Domain I} {J : Set ℝ}
  {o : IsOpen J} {c : LineOf o (openSpace U)} {A : Stage}

def coordinate (c : LineOf o (openSpace U)) (i : I) : Functions (time o) :=
  ⟨fun _ s => (c.app s).val i, fun _ _ φ s => congrArg (fun y => y.val i) (c.natural φ s)⟩

def track (c : LineOf o (openSpace U)) : Curve U J where
  path t i := readTime (coordinate c i) t
  maps t ht := by
    have h : (fun i => readTime (coordinate c i) t) = (c.app (instant o ht)).val :=
      funext fun i => readTime_value (coordinate c i) ht
    change (fun i => readTime (coordinate c i) t) ∈ U.carrier
    rw [h]
    exact (realPoint (c.app (instant o ht))).property
  smooth := contDiffOn_pi.mpr fun _ => readTime_smooth _

theorem track_eq (c : LineOf o (openSpace U)) {t : ℝ} (ht : t ∈ J) :
    (track c).path t = (c.app (instant o ht)).val :=
  funext fun i => readTime_value (coordinate c i) ht

theorem track_ext {d : LineOf o (openSpace U)}
    (h : EqOn (track c).path (track d).path J) : c = d := by
  apply chart_ext
  intro p
  obtain ⟨t,m,e⟩ := all_instants o (bodyPoint p)
  rw [← e]
  exact Subtype.ext ((track_eq c m).symm.trans ((h m).trans (track_eq d m)))

def Curve.asLine (x : Curve U J) (o : IsOpen J) : LineOf o (openSpace U) :=
  realizeMap ⟨x.path ∘ (fun t => t ()),
    x.smooth.comp (contDiff_apply ℝ (fun _ : Unit => ℝ) ()).contDiffOn (fun _ m => m),
    fun _ m => x.maps m⟩

theorem Curve.asLine_track (x : Curve U J) (o : IsOpen J) :
    EqOn (track (x.asLine o)).path x.path J := by
  intro t ht
  rw [track_eq _ ht,asLine,instant,body_map]
  rfl

def Along.component (w : Along c) (i : I) : Functions (time o) := by
  refine ⟨fun _ s => ((w.val.app s).val i).snd,?_⟩
  intro B D φ s
  exact (congrArg snd (φ.tangent_apply ((w.val.app s).val i))).symm.trans
    (congrArg (fun y => (y.val i).snd) (w.val.natural φ s))

def Along.field (w : Along c) (t : ℝ) (i : I) : ℝ := readTime (w.component i) t

theorem Along.field_eq (w : Along c) {t : ℝ} (ht : t ∈ J) :
    w.field t = coords _ (w.atPoint (instant o ht)) :=
  funext fun i => readTime_value (w.component i) ht

theorem Along.field_smooth (w : Along c) : ContDiffOn ℝ ∞ w.field J :=
  contDiffOn_pi.mpr fun _ => readTime_smooth _

theorem Along.field_ext {w z : Along c} (h : EqOn w.field z.field J) : w = z := by
  have e (i : I) : w.component i = z.component i := by
    apply body_detects
    intro p
    obtain ⟨t,m,rfl⟩ := all_instants o p
    exact (readTime_value (w.component i) m).symm.trans
      ((congrFun (h m) i).trans (readTime_value (z.component i) m))
  apply Subtype.ext
  apply Morph.ext
  intro B s
  apply Subtype.ext
  funext i
  apply TrivSqZeroExt.ext
  · exact congrArg (fun p => p.val i) ((w.property s).trans (z.property s).symm)
  · exact congrArg (fun f : Functions (time o) => f.val B s) (e i)

theorem track_deriv (c : LineOf o (openSpace U)) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (track c).path (coords _ ((speed c).atPoint (instant o ht))) t :=
  hasDerivAt_pi.mpr fun i => readTime_deriv (coordinate c i) ht

theorem Along.field_deriv (w : Along c) {t : ℝ} (ht : t ∈ J) :
    HasDerivAt w.field (Grid.mixed (w.square (instant o ht)).point) t :=
  hasDerivAt_pi.mpr fun i => readTime_deriv (w.component i) ht

theorem speed_eq (c : LineOf o (openSpace U)) :
    EqOn (speed c).field (deriv (track c).path) J :=
  fun _ ht => ((speed c).field_eq ht).trans (track_deriv c ht).deriv.symm

end GR.Synthetic.Motion
