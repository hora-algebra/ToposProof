import comparison.FamilyDescent
import comparison.FamilyOpenRead

/-! Einstein solutions on a smooth four-manifold M as compatible families of
global points of the solution object. For every smooth open embedding φ of ℝ⁴ in
M there is an arrow over the data pulled back along φ. A smaller copy φ ∘ ψ
carries the internal pullback along ψ of the arrow at φ. Such families glue to
exactly one solution on M. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Synthetic.Spacetime GR.Smooth
open GR.Synthetic.FieldKind
open Base Model Four Coordinates Koszul
open scoped ContDiff Manifold
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Label → ℝ) M]
  [IsManifold 𝓘(ℝ, Label → ℝ) ∞ M]

section data
variable (φ : Placement M)

/-- Pullback of the prescribed scalars and of the source to a copy of ℝ⁴. -/
def placedScalar (Λ : (Ordinary M).Scalar) : Flat.Scalar :=
  ordinaryScalar (pullScalar φ.map (pathScalar Λ))

def placedSource (S : (Ordinary M).Tensor) : Flat.Tensor :=
  ordinaryBilinear K Spacetime (pullSource φ.map (pathSource S))

theorem path_placedScalar (Λ : (Ordinary M).Scalar) :
    pathScalar (placedScalar φ Λ) = pullScalar φ.map (pathScalar Λ) :=
  ordinaryScalar.symm_apply_apply _

theorem path_placedSource (S : (Ordinary M).Tensor) :
    pathSource (placedSource φ S) = pullSource φ.map (pathSource S) :=
  (ordinaryBilinear K Spacetime).symm_apply_apply _

/-- The pulled-back function is composition with φ. -/
theorem placedScalar_value (Λ : (Ordinary M).Scalar) (v : Spacetime) :
    (manifoldScalars K Spacetime (pullScalar φ.map (pathScalar Λ))).val v =
      (manifoldScalars K M (pathScalar Λ)).val (φ.val v) := by
  obtain ⟨y,rfl⟩ := (points K Spacetime).surjective v
  obtain ⟨U,r,b,t,rfl,h⟩ := local_lift φ.map y
  have e := congrArg (fun a : Scalar (openSpace U) => a.val body t)
    (match_scalar φ.map h (pathScalar Λ))
  have k : φ.val (points K Spacetime (r.map.app t)) = forget (b.map.app t) := by
    have a : φ.map.act (r.map.app t) = b.map.app t := h (realPoint t)
    rw [← a, localMap_act]
    rfl
  exact (real_value _ _).trans (e.trans ((real_value _ _).symm.trans
    (congrArg (manifoldScalars K M (pathScalar Λ)).val k.symm)))
end data

variable (Λ κ : (Ordinary M).Scalar) (S : (Ordinary M).Tensor)

abbrev pathMetric (z : (Ordinary M).Geometry) : MetricTensor (glued K M) :=
  (ordinaryMetric K M).symm z

abbrev pathVector (z : (Ordinary M).Vector) : VectorField (glued K M) := ordinaryField.symm z

variable {Λ κ S} in
theorem path_solution (z : SmoothSpacetimes Λ κ S) :
    LorentzSignature (pathMetric z.val.1).val ∧ Observer (pathMetric z.val.1).val
      (pathVector z.val.2) ∧ Einstein (pathMetric z.val.1) (pathScalar Λ) (pathScalar κ)
        (pathSource S) :=
  (intrinsicCorrespondence Λ κ S z).property

/-- Recognize a solution by its metric and vector field on infinitesimal paths. -/
def ofPaths (g : MetricTensor (glued K M)) (v : VectorField (glued K M))
    (h : LorentzSignature g.val ∧ Observer g.val v ∧
      Einstein g (pathScalar Λ) (pathScalar κ) (pathSource S)) : SmoothSpacetimes Λ κ S :=
  (intrinsicCorrespondence Λ κ S).symm ⟨(g,v), h⟩

theorem ofPaths_val (g : MetricTensor (glued K M)) (v : VectorField (glued K M)) (h) :
    (ofPaths Λ κ S g v h).val = (ordinaryMetric K M g, ordinaryField v) := rfl

/-- The ordinary solution on ℝ⁴ obtained from a solution on M and a copy φ of ℝ⁴. -/
def restrictTo (z : SmoothSpacetimes Λ κ S) (φ : Placement M) :
    SmoothSpacetimes (placedScalar φ Λ) (placedScalar φ κ) (placedSource φ S) :=
  ofPaths _ _ _ (placedMetric φ (pathMetric z.val.1)) (placedVector φ (pathVector z.val.2)) (by
    obtain ⟨a,b,c⟩ := path_solution z
    rw [path_placedScalar, path_placedScalar, path_placedSource]
    exact ⟨(lorentz_placed _).mp a φ, (observer_placed _ _).mp b φ,
      (einstein_placed _ _ _ _).mp c φ⟩)

theorem restrict_metric (z : SmoothSpacetimes Λ κ S) (φ : Placement M) :
    pathMetric (restrictTo Λ κ S z φ).val.1 = placedMetric φ (pathMetric z.val.1) :=
  (ordinaryMetric K Spacetime).symm_apply_apply _

theorem restrict_vector (z : SmoothSpacetimes Λ κ S) (φ : Placement M) :
    pathVector (restrictTo Λ κ S z φ).val.2 = placedVector φ (pathVector z.val.2) :=
  ordinaryField.symm_apply_apply _

/-- One arrow for every copy of ℝ⁴ in M. -/
abbrev Local := ∀ φ : Placement M,
  Relative.Arrows (flatData (placedScalar φ Λ) (placedScalar φ κ) (placedSource φ S))

/-- The arrow at a smaller copy is the internal pullback of the arrow at the larger one. -/
def Compatible (w : Local Λ κ S) : Prop :=
  ∀ (φ : Placement M) (ψ : Placement Spacetime),
    PullbackBy (placementMap ψ) (Relative.value _ (w φ)) (Relative.value _ (w (φ.pre ψ)))

variable (h : Relative.Checked) (laws : Jet.Certified)

def localArrows (z : SmoothSpacetimes Λ κ S) : Local Λ κ S := fun φ =>
  recovered _ _ _ h laws (restrictTo Λ κ S z φ)

theorem localArrows_value (z : SmoothSpacetimes Λ κ S) (φ : Placement M) :
    Relative.value _ (localArrows Λ κ S h laws z φ) =
      ordinary (fun i j => (restrictTo Λ κ S z φ).val.1.g.val 0 i j)
        (fun i => (restrictTo Λ κ S z φ).val.2.val 0 i) :=
  recovered_value _ _ _ h laws _

theorem compatible_iff (w : Local Λ κ S) : Compatible Λ κ S w ↔
    ∀ (φ : Placement M) (ψ : Placement Spacetime),
      let z := fun φ => (recovered _ _ _ h laws).symm (w φ)
      pullMetric ψ.map (pathMetric (z φ).val.1) = pathMetric (z (φ.pre ψ)).val.1 ∧
      pullVector ψ.map (pathVector (z φ).val.2) = pathVector (z (φ.pre ψ)).val.2 := by
  refine forall_congr' fun φ => forall_congr' fun ψ => ?_
  let z := fun φ => (recovered _ _ _ h laws).symm (w φ)
  have e (θ : Placement M) : Relative.value _ (w θ) =
      ordinary (fun i j => (z θ).val.1.g.val 0 i j) (fun i => (z θ).val.2.val 0 i) := by
    rw [← recovered_value _ _ _ h laws, Equiv.apply_symm_apply]
  rw [e, e]
  exact placement_pullback ψ _ _ _ _

theorem localArrows_compatible (z : SmoothSpacetimes Λ κ S) :
    Compatible Λ κ S (localArrows Λ κ S h laws z) := by
  apply (compatible_iff Λ κ S h laws _).mpr
  intro φ ψ
  dsimp only [localArrows]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, restrict_metric, restrict_metric,
    restrict_vector, restrict_vector]
  exact ⟨down_coherent (metrics_ready K Spacetime) (metrics_ready K M) _ φ ψ,
    down_coherent (vectors_ready K Spacetime) (vectors_ready K M) _ φ ψ⟩

theorem solution_paths {z z' : SmoothSpacetimes Λ κ S}
    (a : pathMetric z.val.1 = pathMetric z'.val.1) (b : pathVector z.val.2 = pathVector z'.val.2) :
    z = z' :=
  Subtype.ext (Prod.ext ((ordinaryMetric K M).symm.injective a) (ordinaryField.symm.injective b))

theorem localArrows_unique (w : Local Λ κ S) (c : Compatible Λ κ S w) :
    ∃! z : SmoothSpacetimes Λ κ S, localArrows Λ κ S h laws z = w := by
  let y := fun φ => (recovered _ _ _ h laws).symm (w φ)
  have k := (compatible_iff Λ κ S h laws w).mp c
  obtain ⟨⟨g,v⟩,e,u⟩ := glue_fields (fun φ => pathMetric (y φ).val.1)
    (fun φ => pathVector (y φ).val.2) (fun φ ψ => (k φ ψ).1) (fun φ ψ => (k φ ψ).2)
  have local_law (φ : Placement M) := path_solution (y φ)
  simp only [path_placedScalar, path_placedSource, ← (e _).1, ← (e _).2] at local_law
  let z := ofPaths Λ κ S g v ⟨(lorentz_placed g).mpr fun φ => (local_law φ).1,
    (observer_placed g v).mpr fun φ => (local_law φ).2.1,
    (einstein_placed g _ _ _).mpr fun φ => (local_law φ).2.2⟩
  have zg : pathMetric z.val.1 = g := (ordinaryMetric K M).symm_apply_apply g
  have zv : pathVector z.val.2 = v := ordinaryField.symm_apply_apply v
  refine ⟨z,?_,?_⟩
  · funext φ
    apply (recovered _ _ _ h laws).symm.injective
    rw [localArrows, Equiv.symm_apply_apply]
    apply solution_paths
    · rw [restrict_metric, zg]
      exact (e φ).1
    · rw [restrict_vector, zv]
      exact (e φ).2
  · intro z' h'
    have r (φ : Placement M) : restrictTo Λ κ S z' φ = y φ := by
      apply (recovered _ _ _ h laws).injective
      rw [Equiv.apply_symm_apply]
      exact congrFun h' φ
    have m := u (pathMetric z'.val.1, pathVector z'.val.2) (fun φ => by
      rw [← restrict_metric, ← restrict_vector, r]
      exact ⟨rfl, rfl⟩)
    exact solution_paths Λ κ S ((congrArg Prod.fst m).trans zg.symm)
      ((congrArg Prod.snd m).trans zv.symm)

/-- Solutions on M are the compatible families of global points of the solution object. -/
def manifoldSolutions :
    SmoothSpacetimes Λ κ S ≃ {w : Local Λ κ S // Compatible Λ κ S w} :=
  Equiv.ofBijective (fun z => ⟨localArrows Λ κ S h laws z, localArrows_compatible Λ κ S h laws z⟩)
    ⟨fun z z' e => (localArrows_unique Λ κ S h laws _
      (localArrows_compatible Λ κ S h laws z')).unique (congrArg Subtype.val e) rfl,
      fun w => by
        obtain ⟨z,e,_⟩ := localArrows_unique Λ κ S h laws w.val w.property
        exact ⟨z, Subtype.ext e⟩⟩

/-- On each copy of ℝ⁴ the arrow agrees with the earlier solution on
infinitesimal paths of M, pulled back along the embedding. -/
theorem manifold_agrees (z : SmoothSpacetimes Λ κ S) (φ : Placement M) :
    SameSolution _ _ _ (localArrows Λ κ S h laws z φ)
        (Jet.correspondence _ _ _ laws (restrictTo Λ κ S z φ)) ∧
      (Jet.correspondence _ _ _ laws (restrictTo Λ κ S z φ)).val =
        (metrics K Spacetime (placedMetric φ
            ((metrics K M).symm (Jet.correspondence Λ κ S laws z).val.1)),
          GR.Synthetic.Formal.fields K Spacetime (placedVector φ
            ((GR.Synthetic.Formal.fields K M).symm (Jet.correspondence Λ κ S laws z).val.2))) := by
  refine ⟨recovered_same _ _ _ h laws _, ?_⟩
  have a : (metrics K M).symm (Jet.correspondence Λ κ S laws z).val.1 = pathMetric z.val.1 :=
    (metrics K M).symm_apply_apply _
  have b : (GR.Synthetic.Formal.fields K M).symm (Jet.correspondence Λ κ S laws z).val.2 =
      pathVector z.val.2 := (GR.Synthetic.Formal.fields K M).symm_apply_apply _
  rw [a, b, ← restrict_metric, ← restrict_vector]
  rfl

section whole
variable (Λ κ : Flat.Scalar) (S : Flat.Tensor)

def wholePlacement : Placement Spacetime := ⟨id, .diffeomorph (Diffeomorph.refl _ _ _)⟩

/-- For M = ℝ⁴ the arrow at the identity is the one constructed before. -/
theorem whole_value (z : SmoothSpacetimes Λ κ S) :
    Relative.value _ (localArrows Λ κ S h laws z wholePlacement) =
      Relative.value _ (recovered Λ κ S h laws z) := by
  have id_map : wholePlacement.map = .ofEtale (Morph.id _) (Etale.id (glued K Spacetime)) := by
    apply local_map_ext
    intro x
    apply forget_injective
    exact localMap_act _ _ x
  have m : (restrictTo Λ κ S z wholePlacement).val.1 = z.val.1 := by
    apply (ordinaryMetric K Spacetime).symm.injective
    refine (restrict_metric Λ κ S z wholePlacement).trans ?_
    unfold placedMetric
    rw [id_map]
    exact (change_etale (metrics_ready K Spacetime) (metrics_ready K Spacetime) _ _ _).trans
      (FieldKind.metric.identity _ _)
  have v : (restrictTo Λ κ S z wholePlacement).val.2 = z.val.2 := by
    apply ordinaryField.symm.injective
    refine (restrict_vector Λ κ S z wholePlacement).trans ?_
    unfold placedVector
    rw [id_map]
    exact (change_etale (vectors_ready K Spacetime) (vectors_ready K Spacetime) _ _ _).trans
      (FieldKind.vector.identity _ _)
  rw [localArrows_value, recovered_value, m, v]
end whole

section naturality
variable {N : Type} [TopologicalSpace N] [ChartedSpace (Label → ℝ) N]
  [IsManifold 𝓘(ℝ, Label → ℝ) ∞ N]
  (e : N ≃ₘ⟮𝓘(ℝ, Label → ℝ), 𝓘(ℝ, Label → ℝ)⟯ M)

/-- A copy of ℝ⁴ in N seen in M. -/
abbrev image (φ : Placement N) : Placement M := φ.post (.diffeomorph e)

theorem image_map (φ : Placement N) : (rechart e).toMap.comp φ.map = (image e φ).map := by
  rw [← localMap_diffeomorph, localMap_comp]
  rfl

theorem image_data (φ : Placement N) :
    placedScalar φ (scalarAlong (rechart e) Λ) = placedScalar (image e φ) Λ ∧
      placedSource φ (sourceAlong (rechart e) S) = placedSource (image e φ) S := by
  constructor
  · unfold placedScalar
    rw [scalar_commutes, ← image_map]
    exact congrArg ordinaryScalar
      (change_comp (scalars_ready K Spacetime) (scalars_ready K N) (scalars_ready K M) φ.map
        (rechart e).toMap (pathScalar Λ))
  · unfold placedSource
    rw [source_commutes, ← image_map]
    exact congrArg (ordinaryBilinear K Spacetime)
      (change_comp (tensors_ready K Spacetime Bool) (tensors_ready K N Bool)
        (tensors_ready K M Bool) φ.map (rechart e).toMap (pathSource S))

/-- Transport along a diffeomorphism of manifolds relabels the copies of ℝ⁴. -/
theorem manifold_natural (z : SmoothSpacetimes Λ κ S) (φ : Placement N) :
    Relative.value _ (localArrows _ _ _ h laws (ordinaryTransfer (rechart e) Λ κ S z) φ) =
      Relative.value _ (localArrows Λ κ S h laws z (image e φ)) := by
  have m : (restrictTo _ _ _ (ordinaryTransfer (rechart e) Λ κ S z) φ).val.1 =
      (restrictTo Λ κ S z (image e φ)).val.1 := by
    apply (ordinaryMetric K Spacetime).symm.injective
    refine (restrict_metric _ _ _ _ φ).trans (Eq.trans ?_ (restrict_metric Λ κ S z _).symm)
    have a : pathMetric (ordinaryTransfer (rechart e) Λ κ S z).val.1 =
        pullMetric (rechart e).toMap (pathMetric z.val.1) :=
      (ordinaryMetric K N).symm_apply_apply _
    rw [a]
    unfold placedMetric
    rw [← image_map]
    exact change_comp (metrics_ready K Spacetime) (metrics_ready K N) (metrics_ready K M) φ.map
      (rechart e).toMap (pathMetric z.val.1)
  have v : (restrictTo _ _ _ (ordinaryTransfer (rechart e) Λ κ S z) φ).val.2 =
      (restrictTo Λ κ S z (image e φ)).val.2 := by
    apply ordinaryField.symm.injective
    refine (restrict_vector _ _ _ _ φ).trans (Eq.trans ?_ (restrict_vector Λ κ S z _).symm)
    have a : pathVector (ordinaryTransfer (rechart e) Λ κ S z).val.2 =
        pullVector (rechart e).toMap (pathVector z.val.2) := ordinaryField.symm_apply_apply _
    rw [a]
    unfold placedVector
    rw [← image_map]
    exact change_comp (vectors_ready K Spacetime) (vectors_ready K N) (vectors_ready K M) φ.map
      (rechart e).toMap (pathVector z.val.2)
  rw [localArrows_value, localArrows_value, m, v]
end naturality

#print axioms placedScalar_value
#print axioms localArrows_unique
#print axioms manifoldSolutions
#print axioms manifold_agrees
#print axioms whole_value
#print axioms image_data
#print axioms manifold_natural
end
end ToposProof.Gravity.Families
