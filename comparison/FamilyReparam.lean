import comparison.FamilySolutions
import comparison.FamilyActions

/-! Pullback of relative solutions along a smooth map F of parameter domains is
the family p ↦ (g at F(p), u at F(p)). Every map between the two sheaves of plots
comes from such an F. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul
noncomputable section

section
variable {L M : Type} [Fintype L] [Fintype M] {U : Domain L} {V : Domain M}

/-- The map of sheaves of plots given by a smooth map. -/
def onPlots (F : Map U V) : Hom (Plain U) (Plain V) := sampledMap (realizeMap F)

theorem onPlots_full (f : Hom (Plain U) (Plain V)) : ∃ F : Map U V, onPlots F = f := full f

theorem display_along (F : Map U V) (f : Functions V) :
    (display V f).comp (onPlots F) = display U (along F f) := by
  obtain ⟨f,rfl⟩ := (smoothEquiv V).surjective f
  have e : along F (smoothEquiv V f) = GR.Synthetic.restrict (realizeMap F) (smoothEquiv V f) := by
    rw [restrict_smooth]
    exact congrArg (fun g => smoothEquiv U (F.pullback g)) ((smoothEquiv V).symm_apply_apply f)
  rw [e]
  rfl
end

variable {J J' : Type} [Fintype J] [Fintype J'] {P : Domain J} {P' : Domain J'} (F : Map P' P)

theorem join_param : (join P).comp (Base.lift (E := E) (onPlots F) V) =
    (onPlots (paramMap F)).comp (join P') := by
  apply Morph.ext
  intro A z
  apply Sample.ext
  intro W φ
  apply Subtype.ext
  funext l
  let x := ((join P').app z).val W φ
  cases l with
  | inl j =>
    let H : Map (total P') P' := ⟨fun z j => z (.inl j), smooth_left.contDiffOn, fun _ h => h⟩
    have first (i : J') : H.pullback (coord P' i) = coord (total P') (.inl i) := by
      apply GR.Smooth.ext
      intro y
      rw [Map.pull_apply]
      rfl
    have both : (paramMap F).pullback (coord (total P) (.inl j)) =
        H.pullback (F.pullback (coord P j)) := by
      apply GR.Smooth.ext
      intro y
      rw [Map.pull_apply, Map.pull_apply, Map.pull_apply]
      rfl
    change W.alg.act (z.1.val W φ).property (F.pullback (coord P j)) =
      W.alg.act x.property ((paramMap F).pullback (coord (total P) (.inl j)))
    have s := W.alg.subst x.property H (W.alg.maps x.property H) (F.pullback (coord P j))
    have e : (fun i => W.alg.act x.property (H.pullback (coord P' i))) = (z.1.val W φ).val := by
      funext i
      rw [first]
      exact W.alg.projections x.property (.inl i)
    rw [act_congr _ (z.1.val W φ).property e] at s
    rw [both]
    exact s.symm
  | inr k =>
    have second : (paramMap F).pullback (coord (total P) (.inr k)) =
        coord (total P') (.inr k) := by
      apply GR.Smooth.ext
      intro y
      rw [Map.pull_apply]
      rfl
    change x.val (.inr k) = W.alg.act x.property ((paramMap F).pullback (coord (total P) (.inr k)))
    rw [second]
    exact (W.alg.projections x.property (.inr k)).symm

theorem scalars_param (f : Functions (total P)) :
    Relative.along (onPlots F) (scalars P f) = scalars P' (pullParam F f) := by
  change (display (total P) f).comp ((join P).comp (Base.lift (E := E) (onPlots F) V)) = _
  rw [join_param]
  change ((display (total P) f).comp (onPlots (paramMap F))).comp (join P') = _
  rw [display_along]
  rfl

theorem metric_param (g : Matrix₂ (total P)) :
    Relative.along (onPlots F) (metric g) = metric fun i j => pullParam F (g i j) := by
  apply Coordinates.ext
  intro i
  apply Coordinates.ext
  intro j
  change Relative.along (onPlots F) (entry₂ (metric g) i j) = entry₂ (metric _) i j
  rw [metric_entry, metric_entry, scalars_param]

theorem vector_param (u : K → Functions (total P)) :
    Relative.along (onPlots F) (vector u) = vector fun i => pullParam F (u i) := by
  apply Coordinates.ext
  intro i
  change Relative.along (onPlots F) (Coordinates.read (vector u) i) = Coordinates.read (vector _) i
  rw [vector, vector, Coordinates.entry, Coordinates.entry, scalars_param]

theorem unknown_param (g : Matrix₂ (total P)) (u : K → Functions (total P)) :
    Relative.along (onPlots F) (unknown g u) =
      unknown (fun i j => pullParam F (g i j)) (fun i => pullParam F (u i)) := by
  change E.pair (Relative.along (onPlots F) (metric g)) (Relative.along (onPlots F) (vector u)) = _
  rw [metric_param, vector_param]
  rfl

theorem prescribed_param (Λ κ : Functions (total P)) (s : Matrix₂ (total P)) :
    Relative.along (onPlots F) (prescribed Λ κ s) =
      prescribed (pullParam F Λ) (pullParam F κ) (fun i j => pullParam F (s i j)) := by
  change E.pair (Relative.along (onPlots F) (scalars P Λ))
    (E.pair (Relative.along (onPlots F) (scalars P κ))
      ((form (metric s)).comp (Base.lift (E := E) (onPlots F) V))) = _
  rw [scalars_param, scalars_param, Lorentz.form_pull]
  have e : (metric s).comp (Base.lift (E := E) (onPlots F) V) = _ := metric_param F s
  rw [e]
  rfl

theorem function_reparam {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f)
    (k : JointlySmooth P' fun p v => f (F.atPt p) v) :
    k.function = pullParam F h.function :=
  total_ext fun p v => by rw [JointlySmooth.value, value_pullParam, JointlySmooth.value]

theorem data_reparam (D : Prescribed P) :
    dataOf (D.reparam F) = Relative.along (onPlots F) (dataOf D) := by
  rw [dataOf, dataOf, prescribed_param]
  congr 1
  · exact function_reparam F D.smoothΛ _
  · exact function_reparam F D.smoothκ _
  · funext i j
    exact function_reparam F (D.smoothS i j) _

theorem given_reparam (D : Prescribed P) :
    given (D.reparam F) = E.comp (onPlots F) (given D) := by
  rw [given, data_reparam, given]
  exact (Tuple.collect_pull (model I) vec Relative.prescribed (dataOf D) (onPlots F)).symm

/-- Pullback of fields on X × V reads the members at the images of the parameters. -/
theorem fields_reparam (m : Relative.Fields (Param P)) :
    (fields P' (Relative.along (onPlots F) m)).val =
      (fun i j p => (fields P m).val.1 i j (F.atPt p),
        fun i p => (fields P m).val.2 i (F.atPt p)) := by
  obtain ⟨g,u,rfl⟩ := unknown_onto m
  rw [unknown_param]
  have a : (fields P' (unknown (fun i j => pullParam F (g i j))
    fun i => pullParam F (u i))).val = _ := read_unknown _ _
  have b : (fields P (unknown g u)).val = _ := read_unknown g u
  rw [a, b]
  simp only [value_pullParam]

/-- Pull back an arrow into the solution object along the map of parameters. -/
def pullArrow (D : Prescribed P) (w : Relative.Arrows (given D)) :
    Relative.Arrows (given (D.reparam F)) :=
  ⟨E.comp (onPlots F) w.val, by
    rw [given_reparam]
    exact congrArg (E.comp (onPlots F)) w.property⟩

/-- The equivalence commutes with every smooth change of parameters. -/
theorem arrows_reparam (h : Relative.Checked) (laws : Jet.Certified) (D : Prescribed P)
    (w : Relative.Arrows (given D)) :
    arrows h laws (D.reparam F) (pullArrow F D w) = Family.reparam F (arrows h laws D w) := by
  apply Subtype.ext
  rw [arrows_val]
  have k : Relative.value (given (D.reparam F)) (pullArrow F D w) =
      Relative.along (onPlots F) (Relative.value (given D) w) :=
    Relative.base_change (given D) (onPlots F) w
  rw [k, fields_reparam]
  rfl

#print axioms onPlots_full
#print axioms given_reparam
#print axioms fields_reparam
#print axioms arrows_reparam
end
end ToposProof.Gravity.Families
