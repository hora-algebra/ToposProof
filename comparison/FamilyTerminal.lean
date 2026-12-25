import comparison.FamilyReparam
import comparison.FamilyShear
import comparison.FamilyPlots

/-! Global arrows into the solution object. Over the terminal sheaf a relative
solution is one Einstein solution on ℝ⁴. The resulting equivalence with the
ordinary solutions agrees with the earlier passage to metrics on infinitesimal
paths, evaluated on the straight paths d ↦ x + d a. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime GR.Smooth
open Base Model Four Coordinates Koszul
open scoped ContDiff Manifold
noncomputable section

/-- The terminal sheaf is the sheaf of plots of the one-point domain. -/
def point : Hom terminal (Param pointDomain) where
  app {_} _ := {
    val _ _ := ⟨fun i => i.elim0, fun _ _ => trivial⟩
    natural _ _ _ _ := Subtype.ext (funext fun i => i.elim0) }
  natural _ _ := Sample.ext fun _ _ => Subtype.ext (funext fun i => i.elim0)

theorem point_unique {Y : Sheaf} (a b : Hom Y (Param pointDomain)) : a = b :=
  Morph.ext fun _ _ => Sample.ext fun _ _ => Subtype.ext (funext fun i => i.elim0)

theorem point_bang : point.comp (E.bang (Param pointDomain)) = Morph.id _ := point_unique _ _

variable {Y : Sheaf} {A : Stage}

/-- An event with values in ℝ⁴, over the unique parameter. -/
abbrev event (x : Hom Y V) : Hom Y (Relative.World terminal) := E.pair (E.bang Y) x

theorem scalars_point (f : Functions (total pointDomain)) :
    Relative.along point (scalars pointDomain f) =
      (onV (slice origin f)).comp (E.snd terminal V) := by
  apply Morph.ext
  intro A z
  apply Sample.ext
  intro W φ
  let t := (place.app z.2).val W φ
  let g := (smoothEquiv (total pointDomain)).symm f
  have s := W.alg.subst t.property (sliceMap origin) (W.alg.maps t.property (sliceMap origin)) g
  have e : (fun l => W.alg.act t.property ((sliceMap origin).pullback
      (coord (total pointDomain) l))) =
      (((join pointDomain).app ((Base.lift (E := E) point V).app z)).val W φ).val := by
    funext l
    cases l with
    | inl j => exact j.elim0
    | inr i =>
      have k : (sliceMap origin).pullback (coord (total pointDomain) (.inr i)) =
          coord whole i := by
        apply GR.Smooth.ext
        intro y
        rw [Map.pull_apply]
        rfl
      rw [k]
      exact W.alg.projections t.property i
  rw [act_congr _ (((join pointDomain).app
    ((Base.lift (E := E) point V).app z)).val W φ).property e] at s
  have k : f = smoothEquiv _ g := ((smoothEquiv (total pointDomain)).apply_symm_apply f).symm
  change (ev ((Base.lift (E := E) point V).app z) f).val W φ = _
  rw [k, ev_sample]
  refine s.symm.trans ?_
  have q : slice origin (smoothEquiv _ g) = (sliceMap origin).pullback g :=
    congrArg (sliceMap origin).pullback ((smoothEquiv (total pointDomain)).symm_apply_apply g)
  rw [q]
  rfl

section fields
variable {Λ κ : Spacetime → ℝ} {S : Label → Label → Spacetime → ℝ}
  (hΛ : ContDiff ℝ ∞ Λ) (hκ : ContDiff ℝ ∞ κ) (hS : ∀ i j, ContDiff ℝ ∞ (S i j))

/-- Ordinary data on ℝ⁴ as a global element of the object of prescribed data. -/
def constant : Relative.Given terminal := E.comp point (given (constantData hΛ hκ hS))

def lower (w : Relative.Arrows (constant hΛ hκ hS)) :
    Relative.Arrows (given (constantData hΛ hκ hS)) :=
  ⟨E.comp (E.bang _) w.val, by
    refine (congrArg (E.comp (E.bang (Param pointDomain))) w.property).trans ?_
    change (given (constantData hΛ hκ hS)).comp (point.comp (E.bang _)) = _
    rw [point_bang]
    rfl⟩

def raise (w : Relative.Arrows (given (constantData hΛ hκ hS))) :
    Relative.Arrows (constant hΛ hκ hS) :=
  ⟨E.comp point w.val, congrArg (E.comp point) w.property⟩

/-- Passing from the one-point domain to the terminal sheaf loses nothing. -/
def terminalArrows :
    Relative.Arrows (constant hΛ hκ hS) ≃ Relative.Arrows (given (constantData hΛ hκ hS)) where
  toFun := lower hΛ hκ hS
  invFun := raise hΛ hκ hS
  left_inv _ := Subtype.ext rfl
  right_inv w := Subtype.ext (by
    change w.val.comp (point.comp (E.bang _)) = w.val
    rw [point_bang]
    rfl)

/-- Arrows from the terminal sheaf over fixed data are the ordinary Lorentz
metrics and timelike observers on ℝ⁴ solving the Einstein equation. -/
def globalSolutions (h : Relative.Checked) (laws : Jet.Certified) :
    Relative.Arrows (constant hΛ hκ hS) ≃ Coordinate Λ κ S :=
  (terminalArrows hΛ hκ hS).trans ((arrows h laws _).trans (pointFamily hΛ hκ hS))

/-- Ordinary fields on ℝ⁴ as fields on 1 × V. -/
def ordinary (g : Label → Label → Fn whole) (u : Label → Fn whole) : Relative.Fields terminal :=
  E.pair (tabulate fun i => tabulate fun j => (onV (g i j)).comp (E.snd terminal V))
    (tabulate fun i => (onV (u i)).comp (E.snd terminal V))

theorem ordinary_entry (g : Label → Label → Fn whole) (u : Label → Fn whole) (i j : K) :
    entry₂ (Relative.matrix (ordinary g u)) i j = (onV (g i j)).comp (E.snd terminal V) := by
  change Coordinates.read (Coordinates.read (tabulate _) i) j = _
  rw [Coordinates.entry, Coordinates.entry]

theorem ordinary_velocity (g : Label → Label → Fn whole) (u : Label → Fn whole) (x : Hom Y V) :
    (Relative.velocity (ordinary g u)).comp (event x) = tabulate fun i => (onV (u i)).comp x := by
  apply Coordinates.ext
  intro i
  rw [Coordinates.entry]
  change (Coordinates.read (tabulate _) i).comp (event x) = _
  rw [Coordinates.entry]
  rfl

theorem unknown_point (g : Matrix₂ (total pointDomain)) (u : K → Functions (total pointDomain)) :
    Relative.along point (unknown g u) =
      ordinary (fun i j => slice origin (g i j)) (fun i => slice origin (u i)) := by
  have a : Relative.along point (metric g) = tabulate fun i => tabulate fun j =>
      (onV (slice origin (g i j))).comp (E.snd terminal V) := by
    apply Coordinates.ext
    intro i
    apply Coordinates.ext
    intro j
    rw [Coordinates.entry, Coordinates.entry]
    change Relative.along point (entry₂ (metric g) i j) = _
    rw [metric_entry, scalars_point]
  have b : Relative.along point (vector u) = tabulate fun i =>
      (onV (slice origin (u i))).comp (E.snd terminal V) := by
    apply Coordinates.ext
    intro i
    rw [Coordinates.entry]
    change Relative.along point (Coordinates.read (vector u) i) = _
    rw [vector, Coordinates.entry, scalars_point]
  exact congrArg₂ (E.pair (X := Relative.World terminal) (A := Four.Matrix) (B := V)) a b

/-- Every field on 1 × V has ordinary smooth components. The metric and observer
of an arrow are the components of the corresponding ordinary solution. -/
theorem global_value (h : Relative.Checked) (laws : Jet.Certified)
    (w : Relative.Arrows (constant hΛ hκ hS)) (g : Label → Label → Fn whole)
    (u : Label → Fn whole)
    (hg : ∀ i j, read (g i j) = (globalSolutions hΛ hκ hS h laws w).val.1 i j)
    (hu : ∀ i, read (u i) = (globalSolutions hΛ hκ hS h laws w).val.2 i) :
    Relative.value _ w = ordinary g u := by
  let w' := lower hΛ hκ hS w
  have back : Relative.value (constant hΛ hκ hS) w =
      Relative.along point (Relative.value _ w') :=
    (congrArg (Relative.value (constant hΛ hκ hS))
      ((terminalArrows hΛ hκ hS).symm_apply_apply w).symm).trans
      (Relative.base_change (given (constantData hΛ hκ hS)) point w')
  obtain ⟨a,b,e⟩ := unknown_onto (Relative.value _ w')
  have r : (fields pointDomain (unknown a b)).val = _ := read_unknown a b
  rw [e] at r
  have ga (i j : K) : slice origin (a i j) = g i j := by
    apply read_injective
    rw [hg, slice_eq]
    exact (congrArg (fun z : (Label → Label → Point pointDomain → Spacetime → ℝ) ×
      (Label → Point pointDomain → Spacetime → ℝ) => z.1 i j origin) r).symm
  have ub (i : K) : slice origin (b i) = u i := by
    apply read_injective
    rw [hu, slice_eq]
    exact (congrArg (fun z : (Label → Label → Point pointDomain → Spacetime → ℝ) ×
      (Label → Point pointDomain → Spacetime → ℝ) => z.2 i origin) r).symm
  rw [back, ← e, unknown_point]
  simp only [ga, ub]
end fields

/-- Every pair of fields on 1 × V has ordinary smooth components. -/
theorem ordinary_onto (m : Relative.Fields terminal) : ∃ g u, ordinary g u = m := by
  obtain ⟨g,u,e⟩ := unknown_onto (Relative.along (E.bang (Param pointDomain)) m)
  refine ⟨_, _, (unknown_point g u).symm.trans ?_⟩
  rw [e]
  rfl

/-- Global prescriptions with a bilinear source are exactly the ordinary data. -/
theorem constant_onto (d : Relative.Given terminal)
    (linear : Jet.RicciLinear.valid (Relative.source (Relative.dataOn d))) :
    ∃ (Λ κ : Spacetime → ℝ) (S : Label → Label → Spacetime → ℝ) (hΛ : ContDiff ℝ ∞ Λ)
      (hκ : ContDiff ℝ ∞ κ) (hS : ∀ i j, ContDiff ℝ ∞ (S i j)), constant hΛ hκ hS = d := by
  have pulled : Jet.RicciLinear.valid (Relative.source
      (Relative.dataOn (E.comp (E.bang (Param pointDomain)) d))) := by
    rw [Relative.along_data]
    exact linear_pull linear (Base.lift (E := E) (E.bang (Param pointDomain)) V)
  obtain ⟨D,e⟩ := given_onto _ pulled
  refine ⟨D.Λ origin, D.κ origin, fun i j => D.S i j origin, D.smoothΛ.at_point origin,
    D.smoothκ.at_point origin, fun i j => (D.smoothS i j).at_point origin, ?_⟩
  have same : constantData (D.smoothΛ.at_point origin) (D.smoothκ.at_point origin)
      (fun i j => (D.smoothS i j).at_point origin) = D := by
    have a : (fun _ => D.Λ origin) = D.Λ := funext fun p => by rw [eq_origin p]
    have b : (fun _ => D.κ origin) = D.κ := funext fun p => by rw [eq_origin p]
    have c : (fun i j _ => D.S i j origin) = D.S :=
      funext fun i => funext fun j => funext fun p => by rw [eq_origin p]
    cases D
    unfold constantData
    congr
  rw [constant, same, e]
  rfl

#print axioms ordinary_onto
#print axioms constant_onto
#print axioms scalars_point
#print axioms globalSolutions
#print axioms global_value

section earlier
variable (Λ κ : Flat.Scalar) (S : Flat.Tensor)

/-- The data of the earlier comparison as a global element. -/
abbrev flatData : Relative.Given terminal :=
  constant (Λ := readScalar Λ) (κ := readScalar κ) (S := readTensor S)
    (read_smooth _) (read_smooth _) (fun _ _ => read_smooth _)

/-- Both directions of the comparison on ℝ⁴ through the solution object. -/
def recovered (h : Relative.Checked) (laws : Jet.Certified) :
    SmoothSpacetimes Λ κ S ≃ Relative.Arrows (flatData Λ κ S) :=
  (coordinates Λ κ S).trans (globalSolutions _ _ _ h laws).symm

theorem recovered_value (h : Relative.Checked) (laws : Jet.Certified)
    (z : SmoothSpacetimes Λ κ S) :
    Relative.value _ (recovered Λ κ S h laws z) =
      ordinary (fun i j => z.val.1.g.val 0 i j) (fun i => z.val.2.val 0 i) := by
  have e : globalSolutions _ _ _ h laws (recovered Λ κ S h laws z) = coordinates Λ κ S z :=
    Equiv.apply_symm_apply _ _
  apply global_value _ _ _ h laws
  · intro i j
    rw [e]
    rfl
  · intro i
    rw [e]
    rfl

/-- An arrow and a metric on infinitesimal paths describe the same solution when
they agree on straight paths at every generalized event of V. -/
def SameSolution (w : Relative.Arrows (flatData Λ κ S)) (s : Jet.Solutions Λ κ S) : Prop :=
  (∀ {Y : Sheaf} (x a b : Hom Y V),
    apply₂ ((form (Relative.matrix (Relative.value _ w))).comp (event x)) a b =
      s.val.1.val.val.comp (pairPath x a b)) ∧
  ∀ {Y : Sheaf} (x : Hom Y V), s.val.2.val.comp (embed.comp x) =
    straight x ((Relative.velocity (Relative.value _ w)).comp (event x))

theorem same_unique {w w' : Relative.Arrows (flatData Λ κ S)} {s : Jet.Solutions Λ κ S}
    (h : Relative.Checked) (a : SameSolution Λ κ S w s) (b : SameSolution Λ κ S w' s) :
    w = w' := by
  apply (Relative.equivalence h _).injective
  apply Subtype.ext
  change Relative.value _ w = Relative.value _ w'
  have whole_event : event (E.snd terminal V) = Morph.id (Relative.World terminal).space := rfl
  have g : Relative.matrix (Relative.value _ w) = Relative.matrix (Relative.value _ w') := by
    apply Coordinates.ext
    intro i
    apply Coordinates.ext
    intro j
    apply Morph.ext
    intro A x
    have e := (a.1 (E.snd terminal V) (axis _ i) (axis _ j)).trans
      (b.1 (E.snd terminal V) (axis _ i) (axis _ j)).symm
    rw [whole_event] at e
    have k := congrArg (fun f : Hom (Relative.World terminal) line => f.app x) e
    exact (form_basis _ i j x).symm.trans (k.trans (form_basis _ i j x))
  have u : Relative.velocity (Relative.value _ w) = Relative.velocity (Relative.value _ w') :=
    straight_injective ((a.2 (E.snd terminal V)).symm.trans (b.2 (E.snd terminal V)))
  exact congrArg₂ (E.pair (X := Relative.World terminal) (A := Four.Matrix) (B := V)) g u

/-- The new arrow and the earlier plot solution agree on all straight paths. -/
theorem recovered_same (h : Relative.Checked) (laws : Jet.Certified)
    (z : SmoothSpacetimes Λ κ S) :
    SameSolution Λ κ S (recovered Λ κ S h laws z) (Jet.correspondence Λ κ S laws z) := by
  obtain ⟨m,v⟩ := correspondence_read Λ κ S laws z
  unfold SameSolution
  rw [recovered_value]
  constructor
  · intro Y x a b
    apply Morph.ext
    intro A y
    rw [Lorentz.form_pull, Lorentz.form_gram]
    refine Eq.trans ?_ (m x a b y).symm
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    exact congrArg (fun f : Hom (Relative.World terminal) line => f.app ((event x).app y))
      (ordinary_entry (fun i j => z.val.1.g.val 0 i j) (fun i => z.val.2.val 0 i) i j)
  · intro Y x
    refine (v x).trans (congrArg (straight x) ?_)
    exact (ordinary_velocity (fun i j => z.val.1.g.val 0 i j) (fun i => z.val.2.val 0 i) x).symm

/-- The composite of the two equivalences is determined by agreement on paths. -/
def toEarlier (h : Relative.Checked) (laws : Jet.Certified) :
    Relative.Arrows (flatData Λ κ S) ≃ Jet.Solutions Λ κ S :=
  (recovered Λ κ S h laws).symm.trans (Jet.correspondence Λ κ S laws)

theorem earlier_agrees (h : Relative.Checked) (laws : Jet.Certified)
    (z : SmoothSpacetimes Λ κ S) :
    toEarlier Λ κ S h laws (recovered Λ κ S h laws z) = Jet.correspondence Λ κ S laws z := by
  rw [toEarlier, Equiv.trans_apply, Equiv.symm_apply_apply]

theorem earlier_iff (h : Relative.Checked) (laws : Jet.Certified)
    (w : Relative.Arrows (flatData Λ κ S)) (s : Jet.Solutions Λ κ S) :
    toEarlier Λ κ S h laws w = s ↔ SameSolution Λ κ S w s := by
  obtain ⟨z,rfl⟩ := (Jet.correspondence Λ κ S laws).surjective s
  have e := recovered_same Λ κ S h laws z
  constructor
  · intro k
    have q : w = recovered Λ κ S h laws z := by
      apply (toEarlier Λ κ S h laws).injective
      rw [k, earlier_agrees]
    rw [q]
    exact e
  · intro k
    rw [same_unique Λ κ S h k e, earlier_agrees]
end earlier

#print axioms recovered
#print axioms recovered_value
#print axioms same_unique
#print axioms recovered_same
#print axioms earlier_iff
end
end ToposProof.Gravity.Families
