import comparison.Applied
import comparison.Square
import comparison.FamilyPlain
import comparison.FamilyCovariance

/-! The plots of ℝ⁴ as a manifold contain the vector space V through the
chart at the origin. On straight infinitesimal paths x + d a in V, the metric
and the observer obtained from an ordinary Einstein solution are given by the
ordinary components of that solution. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth GR.Synthetic.Spacetime Base Model Four
open Coordinates Labels Fan
open scoped ContDiff Manifold DualNumber
noncomputable section
variable {X Y : Sheaf} {A : Stage}

/-- A vector with four coordinates is a point of the coordinate space ℝ⁴. -/
def place : Hom V (Plain whole) where
  app z := {
    val W φ := ⟨fun i => (Labels.coords (Y := line) z i).val W φ, fun _ _ => trivial⟩
    natural T W φ ψ := Subtype.ext <| funext fun i =>
      (Labels.coords (Y := line) z i).natural T W φ ψ }
  natural {_ C} φ z := Sample.ext fun W ψ => Subtype.ext <| funext fun i =>
    congrArg (fun r : R.obj C => r.val W ψ) (coords_map (Y := line) φ z i).symm

def unplace : Hom (Plain whole) V where
  app z := Labels.assemble (Y := line) fun i => {
    val W φ := (z.val W φ).val i
    natural T W φ ψ := congrArg (fun q : Pt whole W.alg => q.val i) (z.natural T W φ ψ) }
  natural φ _ := assemble_map (Y := line) φ _

theorem unplace_place : unplace.comp place = Morph.id _ :=
  Morph.ext fun _ _ => coords_ext (Y := line) fun i => coords_assemble (Y := line) _ i

theorem place_unplace : place.comp unplace = Morph.id _ :=
  Morph.ext fun A _ => Sample.ext fun W φ => Subtype.ext <| funext fun i =>
    congrArg (fun r : R.obj A => r.val W φ) (coords_assemble (Y := line) _ i)

/-- A smooth function on ℝ⁴ as a scalar on V. -/
def onV (f : Fn whole) : Hom V line := (display whole (smoothEquiv whole f)).comp place

/-- The plots of ℝ⁴ regarded as a manifold with its standard atlas. -/
abbrev Plots : Sheaf :=
  ⟨complete (glued K Spacetime), complete_sheaf (glued K Spacetime)⟩

/-- The inclusion through the chart at the origin. -/
def chartPlots : Hom (Plain whole) Plots :=
  (sample_local (openSpace whole)).extend (complete_sheaf (glued K Spacetime))
    (embedChart K (0 : Spacetime))

def embed : Hom V Plots := chartPlots.comp place

theorem embed_at (z : V.space.obj A) (W : Test) (φ : Arrow A W.alg) :
    Plots.space.map φ (embed.app z) =
      (embedChart K (0 : Spacetime)).app ((place.app z).val W φ) := by
  refine (chartPlots.natural φ (place.app z)).trans ?_
  refine (congrArg chartPlots.app (sample_at (place.app z) W φ)).trans ?_
  exact (sample_local (openSpace whole)).extend_app (complete_sheaf (glued K Spacetime)) _ _

/-- Sections of a sheaf agree when they agree on all tests. -/
theorem test_ext {Z : Space} (s : IsSheaf Z) {x y : Z.obj A}
    (h : ∀ (W : Test) (φ : Arrow A W.alg), Z.map φ x = Z.map φ y) : x = y :=
  ((sampleIso s).component A).injective (Sample.ext h)

theorem embed_injective {x x' : Hom Y V} (h : embed.comp x = embed.comp x') : x = x' := by
  apply Coordinates.ext
  intro i
  apply Morph.ext
  intro A y
  apply Sample.ext
  intro W φ
  have e := (embed_at (x.app y) W φ).symm.trans
    ((congrArg (fun f : Hom Y Plots => Plots.space.map φ (f.app y)) h).trans
      (embed_at (x'.app y) W φ))
  exact congrArg (fun q : Pt whole W.alg => q.val i) (chart_inj W e)

/-- The path d ↦ x + d a. -/
def straight (x a : Hom Y V) : Hom Y (Gravity.functions delta Plots) :=
  E.curry (embed.comp (Jet.advance (x.comp (E.fst Y delta)) (E.snd Y delta)
    (a.comp (E.fst Y delta))))

theorem straight_call (x a : Hom X V) (s : Hom Y X) (d : Hom Y delta) :
    call ((straight x a).comp s) d =
      embed.comp (Jet.advance (x.comp s) d (a.comp s)) :=
  curry_apply (E := E) _ s d

theorem advance_app (x a : Hom Y V) (d : Hom Y delta) (y : Y.space.obj A) (i : K) :
    Labels.coords (Y := line) ((Jet.advance x d a).app y) i =
      (Coordinates.read x i).app y + inc.app (d.app y) * (Coordinates.read a i).app y :=
  coords_assemble (Y := line) _ i

section tests
variable (x a b : Hom Y V) (y : Y.space.obj A) (W : Test) (φ : Arrow A W.alg)

/-- The coordinates of x and of a on a test. -/
def pointAt : Pt whole W.alg := (place.app (x.app y)).val W φ
def slopeAt (i : K) : W.alg.ring := ((Coordinates.read a i).app y).val W φ

abbrev legAt : TangentAt (openSpace whole) (pointAt x y W φ) :=
  toTangent (pointAt x y W φ) (slopeAt a y W φ)

theorem pathRead_app {Z : Space} (s : IsSheaf Z) (F : (exponential Delta Z).obj W.alg) :
    pathRead s W F = F.app (includeBase W.alg) ((sample D).app (genericInf W.alg)) :=
  Z.identity _

theorem straight_at :
    (Gravity.functions delta Plots).space.map φ ((straight x a).app y) =
      (pathUnit (glued K Spacetime)).app
        ((into K (0 : Spacetime)).app (legAt x a y W φ).val) := by
  have s : IsSheaf Plots.space := Plots.sheaf
  apply (pathRead s W).injective
  refine (pathRead_app W s _).trans (Eq.trans ?_
    (pathRead_unit W ((into K (0 : Spacetime)).app (legAt x a y W φ).val)).symm)
  let ψ := (includeBase W.alg).comp φ
  let z := (Jet.advance (x.comp (E.fst Y delta)) (E.snd Y delta) (a.comp (E.fst Y delta))).app
    (A := W.alg.tangent) (Y.space.map ψ y, (sample D).app (genericInf W.alg))
  change embed.app z = _
  have e := embed_at z W.tangent (Arrow.id _)
  refine ((Plots.space.identity (embed.app z)).symm.trans e).trans
    (congrArg (embedChart K (0 : Spacetime)).app ?_)
  apply Subtype.ext
  funext i
  have val (u : Hom Y V) : ((Coordinates.read u i).app (Y.space.map ψ y)).val W.tangent
      (Arrow.id _) = (includeBase W.alg).hom (((Coordinates.read u i).app y).val W φ) := by
    rw [← (Coordinates.read u i).natural]
    exact (((Coordinates.read u i).app y).natural W W.tangent φ (includeBase W.alg)).symm
  have k := congrArg (Formal.read W.tangent (Arrow.id _)) (advance_app
    (x.comp (E.fst Y delta)) (a.comp (E.fst Y delta)) (E.snd Y delta)
    (A := W.alg.tangent) (Y.space.map ψ y, (sample D).app (genericInf W.alg)) i)
  refine k.trans ?_
  let p : W.alg.ring[ε] :=
    ((Coordinates.read x i).app (Y.space.map ψ y)).val W.tangent (Arrow.id _)
  let q : W.alg.ring[ε] :=
    ((Coordinates.read a i).app (Y.space.map ψ y)).val W.tangent (Arrow.id _)
  change p + ε * q = _
  refine (congrArg₂ (fun p q : W.alg.ring[ε] => p + ε * q) (val x) (val a)).trans ?_
  apply TrivSqZeroExt.ext
  · change ((Coordinates.read x i).app y).val W φ + 0 * _ = _
    rw [zero_mul, add_zero]
    rfl
  · change (0 : W.alg.ring) + (0 * 0 + 1 * ((Coordinates.read a i).app y).val W φ) = _
    rw [zero_mul, one_mul, zero_add, zero_add]
    rfl

end tests

theorem straight_origin (x a : Hom Y V) (y : Y.space.obj A) :
    (atZero Plots.space).app ((straight x a).app y) = (embed.comp x).app y := by
  apply test_ext Plots.sheaf
  intro W φ
  rw [(atZero Plots.space).natural, straight_at, path_base]
  exact (embed_at (x.app y) W φ).symm

/-- The paths x + d a and x + d b with their common origin x. -/
def pairPath (x a b : Hom Y V) : Hom Y (Equation.pairs (glued K Spacetime)) where
  app y := ⟨(embed.comp x).app y, Tensor.two ((straight x a).app y) ((straight x b).app y),
    fun k => by cases k <;> exact straight_origin x _ y⟩
  natural φ y := Fibre.ext ((embed.comp x).natural φ y) fun k => by
    cases k
    · exact (straight x b).natural φ y
    · exact (straight x a).natural φ y

theorem pairPath_base (x a b : Hom Y V) :
    (Fibre.baseMap (atZero Plots.space) Bool).comp (pairPath x a b) = embed.comp x := rfl

theorem pairPath_first (x a b : Hom Y V) :
    (Fibre.legMap (atZero Plots.space) true).comp (pairPath x a b) = straight x a := rfl

theorem pairPath_second (x a b : Hom Y V) :
    (Fibre.legMap (atZero Plots.space) false).comp (pairPath x a b) = straight x b := rfl

theorem pairPath_at (x a b : Hom Y V) (y : Y.space.obj A) (W : Test) (φ : Arrow A W.alg) :
    (Equation.pairs (glued K Spacetime)).space.map φ ((pairPath x a b).app y) =
      (tupleUnit (glued K Spacetime) Bool).app
        (.of ((into K (0 : Spacetime)).app (pointAt x y W φ))
          (Tensor.two (push (into K (0 : Spacetime)) (legAt x a y W φ))
            (push (into K (0 : Spacetime)) (legAt x b y W φ)))) := by
  refine Fibre.ext (embed_at (x.app y) W φ) fun k => ?_
  cases k
  · exact straight_at x b y W φ
  · exact straight_at x a y W φ

/-- A bilinear function of paths, evaluated on two straight paths. -/
theorem tensor_straight (g : Bilinear (glued K Spacetime)) (m : K → K → Fn whole)
    (hm : ∀ i j, (bilinear K Spacetime g).val 0 i j = smoothEquiv whole (m i j))
    (x a b : Hom Y V) (y : Y.space.obj A) :
    ((tensorOf g).val.comp (pairPath x a b)).app y =
      ∑ i, ∑ j, (Coordinates.read a i).app y * (Coordinates.read b j).app y *
        (onV (m i j)).app (x.app y) := by
  apply Sample.ext
  intro W φ
  change _ = Formal.read W φ (∑ i, ∑ j, (Coordinates.read a i).app y *
    (Coordinates.read b j).app y * (onV (m i j)).app (x.app y))
  simp only [map_sum, map_mul]
  have e := congrArg (fun r : R.obj W.alg => r.val W (Arrow.id _))
    (((tensorOf g).val.natural φ ((pairPath x a b).app y)).trans
      (congrArg (tensorOf g).val.app (pairPath_at x a b y W φ)))
  refine e.trans ((tensorOf_read g W _).trans ?_)
  refine (pairing_at g (pointAt x y W φ) (legAt x a y W φ) (legAt x b y W φ)).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hm]
  rfl

/-- The section given by a vector field, along points of V. -/
theorem section_straight (v : VectorField (glued K Spacetime)) (u : K → Fn whole)
    (hu : ∀ i, (vectorFields K Spacetime v).val 0 i = smoothEquiv whole (u i))
    (x : Hom Y V) :
    (sectionOf v).val.comp (embed.comp x) =
      straight x (tabulate fun i => (onV (u i)).comp x) := by
  apply Morph.ext
  intro A y
  apply test_ext (path_sheaf (glued K Spacetime))
  intro W φ
  refine Eq.trans ?_ (straight_at x _ y W φ).symm
  refine ((sectionOf v).val.natural φ (embed.app (x.app y))).trans ?_
  rw [embed_at]
  refine (section_value v ((into K (0 : Spacetime)).app (pointAt x y W φ))).trans ?_
  apply congrArg (pathUnit (glued K Spacetime)).app
  refine (lifted_spec v 0 (pointAt x y W φ)).symm.trans ?_
  apply congrArg (into K (0 : Spacetime)).app
  refine (congrArg Subtype.val ((coords (pointAt x y W φ)).symm_apply_apply
    ((localField v 0).value (pointAt x y W φ)))).symm.trans ?_
  have same : coords (pointAt x y W φ) ((localField v 0).value (pointAt x y W φ)) =
      slopeAt (tabulate fun i => (onV (u i)).comp x) y W φ := by
    funext i
    unfold slopeAt
    rw [entry]
    exact congrArg (fun f : Functions whole => f.val W.alg (pointAt x y W φ)) (hu i)
  exact congrArg (fun w => (toTangent (pointAt x y W φ) w).val) same

/-- A straight path determines its direction. -/
theorem straight_injective {x a b : Hom Y V} (h : straight x a = straight x b) : a = b := by
  apply Coordinates.ext
  intro i
  apply Morph.ext
  intro A y
  apply Sample.ext
  intro W φ
  have e := (straight_at x a y W φ).symm.trans
    ((congrArg (fun f : Hom Y (Gravity.functions delta Plots) =>
      (Gravity.functions delta Plots).space.map φ (f.app y)) h).trans (straight_at x b y W φ))
  have k := into_injective (0 : Spacetime) (path_injective (separated K Spacetime) W e)
  exact congrArg (fun q : Pt whole W.alg.tangent => (q.val i).snd) k

/-- Matrices with the same pairing on straight paths are equal. -/
theorem matrix_ext {m n : Hom V Four.Matrix}
    (h : ∀ {Y : Sheaf} (x a b : Hom Y V),
      apply₂ (form (m.comp x)) a b = apply₂ (form (n.comp x)) a b) : m = n := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  apply Morph.ext
  intro A x
  have k := congrArg (fun f : Hom V line => f.app x) (h (E.ident V) (axis V i) (axis V j))
  exact (form_basis _ i j x).symm.trans (k.trans (form_basis _ i j x))

variable (Λ κ : (Ordinary Spacetime).Scalar) (S : (Ordinary Spacetime).Tensor)

/-- The metric and the observer attached to an ordinary solution, on V. -/
theorem correspondence_read (c : Jet.Certified) (z : SmoothSpacetimes Λ κ S) :
    (∀ {Y : Sheaf} (x a b : Hom Y V) {A : Stage} (y : Y.space.obj A),
      ((Jet.correspondence Λ κ S c z).val.1.val.val.comp (pairPath x a b)).app y =
        ∑ i, ∑ j, (Coordinates.read a i).app y * (Coordinates.read b j).app y *
          (onV (z.val.1.g.val 0 i j)).app (x.app y)) ∧
    (∀ {Y : Sheaf} (x : Hom Y V),
      (Jet.correspondence Λ κ S c z).val.2.val.comp (embed.comp x) =
        straight x (tabulate fun i => (onV (z.val.2.val 0 i)).comp x)) := by
  let P := presentation K Spacetime
  constructor
  · intro Y x a b A y
    let g := (metricEquiv K Spacetime).symm (P.geometry z.val.1)
    refine tensor_straight g.val (fun i j => z.val.1.g.val 0 i j) (fun i j => ?_) x a b y
    have e : bilinear K Spacetime g.val = (P.geometry z.val.1).g :=
      (bilinear K Spacetime).apply_symm_apply _
    rw [e]
    rfl
  · intro Y x
    let v := (vectorFields K Spacetime).symm (P.vector z.val.2)
    refine section_straight v (fun i => z.val.2.val 0 i) (fun i => ?_) x
    have e : vectorFields K Spacetime v = P.vector z.val.2 :=
      (vectorFields K Spacetime).apply_symm_apply _
    rw [e]
    rfl

#print axioms tensor_straight
#print axioms section_straight
#print axioms straight_injective
#print axioms matrix_ext
#print axioms correspondence_read
end
end ToposProof.Gravity.Families
