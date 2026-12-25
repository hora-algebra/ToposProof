import comparison.VariationRing
import comparison.DiskPoints
import comparison.Fields
import GR.InfinitesimalVariation

/-! Scalar fields on D × V are the dual numbers over the ordinary smooth
functions on ℝ⁴. The coefficient of ε is the slope supplied by the
Kock–Lawvere isomorphism in the context V. Vertical differentiation acts
on the two coefficients separately. -/
namespace ToposProof.Gravity.Relative.First
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul Chart
open TrivSqZeroExt
open scoped DualNumber
noncomputable section
variable {X Y : Sheaf} {A : Stage}

/-- All of ℝ⁴ as a coordinate patch. -/
abbrev whole : GR.Smooth.Domain K := ⟨Set.univ, isOpen_univ⟩

abbrev Smooth := Functions whole

def place (k : K) : Smooth := ⟨fun _ x => x.val k, fun _ _ _ _ => rfl⟩

theorem place_smooth (k : K) : place k = smoothEquiv whole (coord whole k) :=
  Subtype.ext <| funext fun A => funext fun x => (A.projections x.property k).symm

theorem diff_place (i k : K) : diff i (place k) = if i = k then 1 else 0 := by
  rw [place_smooth, diff_eq, d_coord]
  split
  · exact map_one _
  · exact map_zero _

/-- Four scalars are a generalized point of the patch. -/
def toChart : Hom V (Region whole) where
  app v := {
    val T φ := ⟨fun k => (Labels.coords v k).val T φ, fun _ _ => Set.mem_univ _⟩
    natural T W φ ψ := Subtype.ext (funext fun k => (Labels.coords v k).natural T W φ ψ) }
  natural {A B} φ v := by
    apply Sample.ext
    intro T ψ
    apply Subtype.ext
    funext k
    exact congrArg (fun r : R.obj B => r.val T ψ) (Labels.coords_map φ v k).symm

def ofChart : Hom (Region whole) V := tabulate fun k => display whole (place k)

theorem read_toChart (v : V.space.obj A) (k : K) :
    atPlot (toChart.app v) (place k) = Labels.coords v k := rfl

theorem read_ofChart (x : (Region whole).space.obj A) (k : K) :
    Labels.coords (ofChart.app x) k = atPlot x (place k) :=
  Labels.coords_assemble (Y := line) _ k

theorem plot_ext {x y : (Region whole).space.obj A}
    (h : ∀ k, atPlot x (place k) = atPlot y (place k)) : x = y := by
  apply Sample.ext
  intro T φ
  apply Subtype.ext
  funext k
  exact congrArg (fun r : R.obj A => r.val T φ) (h k)

theorem to_of : toChart.comp ofChart = Morph.id (Region whole).space :=
  Morph.ext fun _ x => plot_ext fun k => read_ofChart x k

theorem of_to : ofChart.comp toChart = Morph.id V.space :=
  Morph.ext fun _ v => Labels.coords_ext (Y := line) fun k => read_ofChart (toChart.app v) k

theorem of_to_app (v : V.space.obj A) : ofChart.app (toChart.app v) = v :=
  congrArg (fun f : Hom V V => f.app v) of_to

theorem to_of_app (x : (Region whole).space.obj A) : toChart.app (ofChart.app x) = x :=
  congrArg (fun f : Hom (Region whole) (Region whole) => f.app x) to_of

/-- The internal affine displacement is the infinitesimal shift of the chart. -/
theorem toChart_advance (v : Hom X V) (h : Hom X delta) (u : Hom X V) :
    toChart.comp (Jet.advance v h u) = Chart.shift (toChart.comp v) u h := by
  apply Morph.ext
  intro A x
  apply plot_ext
  intro k
  rw [shift_scalar]
  simp only [diff_place, apply_ite (atPlot _), map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Labels.coords_assemble (Y := line) _ k

/-- A smooth function, constant in the disk. -/
def field : Smooth →+* Hom (World delta) line where
  toFun a := (display whole a).comp (toChart.comp (E.snd delta V))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem field_app (a : Smooth) (p : (World delta).space.obj A) :
    (field a).app p = atPlot (toChart.app p.2) a := rfl

/-- The coordinate of the disk. -/
def eps : Hom (World delta) line := inc.comp (E.fst delta V)

theorem eps_app (p : (World delta).space.obj A) : eps.app p = inc.app p.1 := rfl

theorem eps_square : eps * eps = 0 := Morph.ext fun _ p => square p.1

def dualHom : Smooth[ε] →+* Hom (World delta) line where
  toFun z := field z.fst + eps * field z.snd
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by
    simp only [fst_add, snd_add, map_add]
    ring
  map_mul' x y := by
    simp only [fst_mul, DualNumber.snd_mul, map_add, map_mul]
    linear_combination (-(field x.snd * field y.snd)) * eps_square

theorem dualHom_app (z : Smooth[ε]) (p : (World delta).space.obj A) :
    (dualHom z).app p = atPlot (toChart.app p.2) z.fst +
      inc.app p.1 * atPlot (toChart.app p.2) z.snd := rfl

/-- A field on D × V as a family of infinitesimal paths over V. -/
def paths (f : Hom (World delta) line) : Hom V Gravity.paths :=
  E.curry (X := V) (A := delta) (B := line) (f.comp (E.pair (E.snd V delta) (E.fst V delta)))

theorem paths_app {B : Stage} (f : Hom (World delta) line) (v : V.space.obj A)
    (φ : Arrow A B) (d : Delta.obj B) :
    ((paths f).app v).app φ d = f.app (d, V.space.map φ v) := rfl

theorem paths_injective {f g : Hom (World delta) line} (h : paths f = paths g) : f = g := by
  apply Morph.ext
  rintro A ⟨d, v⟩
  have k := congrArg (fun F : Hom V Gravity.paths => (F.app v).app (Arrow.id A) d) h
  dsimp only at k
  rw [paths_app, paths_app, V.space.identity] at k
  exact k

def parts (z : Smooth[ε]) : Hom V lines :=
  E.pair ((display whole z.fst).comp toChart) ((display whole z.snd).comp toChart)

theorem paths_dual (z : Smooth[ε]) : paths (dualHom z) = affine.comp (parts z) := by
  apply Morph.ext
  intro A v
  apply GR.Synthetic.Family.ext
  intro B φ d
  refine Eq.trans ?_ (affine_formula ((parts z).app v) φ d).symm
  rw [paths_app, dualHom_app]
  exact congrArg₂ (fun a b => a + inc.app d * b)
    (((display whole z.fst).comp toChart).natural φ v).symm
    (((display whole z.snd).comp toChart).natural φ v).symm

theorem chart_injective {f g : Hom (Region whole) line}
    (h : f.comp toChart = g.comp toChart) : f = g := by
  apply Morph.ext
  intro A x
  have k := congrArg (fun F : Hom V line => F.app (ofChart.app x)) h
  change f.app (toChart.app (ofChart.app x)) = g.app (toChart.app (ofChart.app x)) at k
  rwa [to_of_app] at k

theorem dual_bijective : Function.Bijective dualHom := by
  constructor
  · intro z w e
    have k := congrArg paths e
    rw [paths_dual, paths_dual] at k
    have same := (kl_in_context _).unique k rfl
    apply TrivSqZeroExt.ext
    · exact (display whole).injective
        (chart_injective (congrArg (fun p : Hom V lines => (E.fst line line).comp p) same))
    · exact (display whole).injective
        (chart_injective (congrArg (fun p : Hom V lines => (E.snd line line).comp p) same))
  · intro f
    obtain ⟨p, hp, _⟩ := kl_in_context (paths f)
    let a := (display whole).symm (((E.fst line line).comp p).comp ofChart)
    let b := (display whole).symm (((E.snd line line).comp p).comp ofChart)
    refine ⟨inl a + inr b, paths_injective ((paths_dual _).trans (Eq.trans ?_ hp))⟩
    apply congrArg affine.comp
    unfold parts
    rw [fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add]
    apply Morph.ext
    intro A v
    change ((display whole a).app (toChart.app v), (display whole b).app (toChart.app v)) = p.app v
    simp only [a, b, Equiv.apply_symm_apply]
    change ((p.app (ofChart.app (toChart.app v))).1, (p.app (ofChart.app (toChart.app v))).2) = _
    rw [of_to_app]

/-- Scalar fields on D × V, with their ring structure. -/
def dual : Smooth[ε] ≃+* Hom (World delta) line := RingEquiv.ofBijective dualHom dual_bijective

theorem dual_eq (z : Smooth[ε]) : dual z = field z.fst + eps * field z.snd := rfl

theorem dual_app (z : Smooth[ε]) (p : (World delta).space.obj A) :
    (dual z).app p = atPlot (toChart.app p.2) z.fst +
      inc.app p.1 * atPlot (toChart.app p.2) z.snd := rfl

theorem dual_inl (a : Smooth) : dual (inl a) = field a := by
  rw [dual_eq, fst_inl, snd_inl, map_zero, mul_zero, add_zero]

theorem dual_eps : dual (inr 1) = eps := by
  rw [dual_eq, fst_inr, snd_inr, map_zero, map_one, mul_one, zero_add]

theorem dual_half : dual (inl (chartHalf whole)) = halfOn (World delta) := by
  rw [dual_inl]
  exact Morph.ext fun _ p => half_at (toChart.app p.2)

private theorem vertical_app (p : Hom Y (World delta)) (u : Hom Y V) (h : Hom Y delta)
    (y : Y.space.obj A) : ((step p u h).app y).1 = (p.app y).1 := rfl

/-- Partial derivatives on D × V, acting coefficientwise. -/
def slopes : Slopes delta where
  d i f := dual (GR.Variation.prolong diff i (dual.symm f))
  law f Y p u h A y := by
    obtain ⟨z, rfl⟩ := dual.surjective f
    simp only [RingEquiv.symm_apply_apply]
    have far (a : Smooth) : atPlot (toChart.app ((step p u h).app y).2) a =
        atPlot (toChart.app (p.app y).2) a + inc.app (h.app y) *
          ∑ i : K, (Coordinates.read u i).app y * atPlot (toChart.app (p.app y).2) (diff i a) := by
      refine Eq.trans ?_ (shift_scalar (toChart.comp (two p)) u h a y)
      exact congrArg (fun q : Hom Y (Region whole) => atPlot (q.app y) a)
        (toChart_advance (two p) h u)
    have near (i : K) : (dual (GR.Variation.prolong diff i z)).app (p.app y) =
        atPlot (toChart.app (p.app y).2) (diff i z.fst) +
          inc.app (p.app y).1 * atPlot (toChart.app (p.app y).2) (diff i z.snd) := rfl
    have swap (c : R.obj A) (r s : K → R.obj A) :
        ∑ i, r i * (c * s i) = c * ∑ i, r i * s i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [near, mul_add, Finset.sum_add_distrib, swap]
    rw [dual_app, dual_app, far, far, vertical_app]
    ring

theorem slopes_dual (i : K) (z : Smooth[ε]) :
    slopes.d i (dual z) = dual (GR.Variation.prolong diff i z) :=
  congrArg (fun w => dual (GR.Variation.prolong diff i w)) (dual.symm_apply_apply z)

/-- The spacetime at the origin of the disk. -/
def zeroSection : Hom V (World delta) := E.pair (Dilation.origin V) (E.ident V)

theorem dual_zero (z : Smooth[ε]) :
    (dual z).comp zeroSection = (display whole z.fst).comp toChart := by
  apply Morph.ext
  intro A v
  change (dual z).app ((Dilation.origin V).app v, v) = _
  rw [dual_app, Dilation.zero_at, zero_mul, add_zero]
  rfl

/-- Every ordinary point of the disk gives the same restriction, and it
does not see the coefficient of ε. -/
theorem dual_ordinary (t : Hom terminal delta) (z : Smooth[ε]) :
    (dual z).comp (E.pair (E.comp (E.bang V) t) (E.ident V)) =
      (display whole z.fst).comp toChart := by
  rw [Dilation.ordinary t]
  exact dual_zero z

/-- Real reductions of a field on D × V do not see the coefficient of ε. -/
theorem dual_observe (z : Smooth[ε]) (p : (World delta).space.obj A)
    (T : Test) (φ : Arrow A T.alg) (x : GR.Smooth.Point T.dom) :
    observe T φ x ((dual z).app p) = observe T φ x (atPlot (toChart.app p.2) z.fst) := by
  have nil : observe T φ x (inc.app p.1) = 0 :=
    mul_self_eq_zero.mp (by rw [← map_mul, square, map_zero])
  rw [dual_app, map_add, map_mul, nil, zero_mul, add_zero]

#print axioms toChart_advance
#print axioms dual
#print axioms slopes
#print axioms slopes_dual
#print axioms dual_half
#print axioms dual_zero
#print axioms dual_ordinary
#print axioms dual_observe
end
end ToposProof.Gravity.Relative.First
