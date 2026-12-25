import comparison.FamilyOpenPull
import comparison.FamilyOpen

/-! Pullback of path fields along a local map of ℝ⁴ into itself. Near every
point the map is an étale plot with ordinary components f. Hence the metric, the
source, the observer and the scalars transform by the Jacobian of f, and the
pullback of path fields is the internal pullback along f. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Spacetime GR.Smooth Fan
open Four
open scoped ContDiff Manifold
noncomputable section

/-- Scalars pull back by composition along any local map of manifolds. -/
theorem scalar_local {M N : Type} [TopologicalSpace M] [ChartedSpace (K → ℝ) M]
    [IsManifold 𝓘(ℝ, K → ℝ) ∞ M] [TopologicalSpace N] [ChartedSpace (K → ℝ) N]
    [IsManifold 𝓘(ℝ, K → ℝ) ∞ N] (a : LocalMap (glued K M) (glued K N))
    (s : Scalar (glued K N)) (y : (glued K M).obj body) :
    (manifoldScalars K M (pullScalar a s)).val (forget y) =
      (manifoldScalars K N s).val (forget (a.act y)) := by
  obtain ⟨U,r,b,t,rfl,h⟩ := local_lift a y
  have e := congrArg (fun q : Scalar (openSpace U) => q.val body t) (match_scalar a h s)
  have k : a.act (r.map.app t) = b.map.app t := h (realPoint t)
  rw [real_value, real_value, k]
  exact e

/-- The point of the glued space at v, in the chart at the origin. -/
abbrev spot (v : Spacetime) : (glued K Spacetime).obj body :=
  (into K (0 : Spacetime)).app (bodyPoint (pt v))

theorem spot_eq (v : Spacetime) : spot v = (points K Spacetime).symm v :=
  forget_injective rfl

section derivative
variable (f : Label → Fn whole)

theorem mapOf_push (v w : Spacetime) (a : Label) :
    (mapOf f).push (pt v) w a = ∑ i, w i * partialD i (read (f a)) v := by
  rw [Map.push_expand]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mapOf_jac]
  exact congrArg (w i * ·) (congrFun (read_d i (f a)) v)

/-- The restriction of the map with components f to an open subset. -/
def openMap {U : Domain K} (h : U.carrier ⊆ whole.carrier) : Map U whole :=
  (mapOf f).comp (inclusion h)

theorem inclusion_push {U : Domain K} (h : U.carrier ⊆ whole.carrier) (x : Point U)
    (w : Spacetime) : (inclusion h).push x w = w := by
  change fderiv ℝ (_root_.id : Spacetime → Spacetime) x.val w = w
  simp

theorem openMap_push {U : Domain K} (h : U.carrier ⊆ whole.carrier) (x : Point U)
    (w : Spacetime) : (openMap f h).push x w = (mapOf f).push (pt x.val) w := by
  refine (Map.push_comp (inclusion h) (mapOf f) x w).trans ?_
  rw [inclusion_push]
  rfl
end derivative

section probes
variable {U : Domain K} (m : Map U whole)

/-- A bilinear path field on a plot through the global chart. -/
theorem tensor_probe (s : Bilinear (glued K Spacetime)) (x : Point U) (v w : Spacetime) :
    s.value (push ((into K (0 : Spacetime)).comp (realizeMap m)) ((coords (bodyPoint x)).symm v))
      (push ((into K (0 : Spacetime)).comp (realizeMap m)) ((coords (bodyPoint x)).symm w)) =
    pairing (U := whole) ((ordinaryBilinear K Spacetime s).val 0) (m.atPt x)
      (m.push x v) (m.push x w) := by
  let t := (realizeMap m).app (bodyPoint x)
  have e := pairing_at s (p := (0 : Spacetime)) t
    (push (realizeMap m) ((coords (bodyPoint x)).symm v))
    (push (realizeMap m) ((coords (bodyPoint x)).symm w))
  refine e.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrFun (tangent_body m x v) i)
    (congrFun (tangent_body m x w) j)) ((read_real ((bilinear K Spacetime s).val 0 i j) t).trans
      (congrArg (fun y => eval (U := whole) y ((ordinaryBilinear K Spacetime s).val 0 i j))
        (congrArg realPoint (body_map m x))))

/-- A path vector field on a plot through the global chart. -/
theorem vector_probe (p : Probe U (glued K Spacetime))
    (hp : p.map = (into K (0 : Spacetime)).comp (realizeMap m))
    (s : VectorField (glued K Spacetime)) (x : Point U) :
    m.push x (coords (bodyPoint x) ((Etale.field p.etale s).value (bodyPoint x))) =
      onBody s 0 (m.atPt x) := by
  obtain ⟨r,er⟩ := p
  subst hp
  let t := (realizeMap m).app (bodyPoint x)
  let w := (Etale.field er s).value (bodyPoint x)
  have e : push (into K (0 : Spacetime)) (push (realizeMap m) w) =
      s.value ((into K (0 : Spacetime)).app t) :=
    Subtype.ext (Etale.field_related er s (bodyPoint x))
  have k := tangent_body m x (coords (bodyPoint x) w)
  rw [Equiv.symm_apply_apply] at k
  refine k.symm.trans ?_
  have he : coords t (push (realizeMap m) w) =
      (localFrame (I := K) (p := (0 : Spacetime)) t).basis (s.value ((into K (0 : Spacetime)).app t)) := by
    rw [← e]
    exact congrArg (coords t)
      ((tangentChart (I := K) (p := (0 : Spacetime)) t).symm_apply_apply (push (realizeMap m) w)).symm
  refine he.trans (funext fun i => ?_)
  exact (field_coords s t i).trans ((read_real ((vectorFields K Spacetime s).val 0 i) t).trans
    (congrArg (fun y => onBody s 0 y i) (congrArg realPoint (body_map m x))))
end probes

section pull
variable (a : LocalMap (glued K Spacetime) (glued K Spacetime)) (f : Label → Fn whole)
  (hf : ∀ v, forget (a.act ((points K Spacetime).symm v)) = fun b => read (f b) v)
include hf

/-- Near each point the local map is an étale plot with components f. -/
theorem local_plot (v : Spacetime) :
    ∃ (U : Domain K) (h : U.carrier ⊆ whole.carrier) (q : Probe U (glued K Spacetime)),
      v ∈ U.carrier ∧ Matches a.act ((preferred K (0 : Spacetime)).pre (.inc h)) q ∧
      q.map = (into K (0 : Spacetime)).comp (realizeMap (openMap f h)) := by
  obtain ⟨U,h,hv,q,k⟩ := a.localize (preferred K (0 : Spacetime)) (pt v)
  refine ⟨U,h,q,hv,k,probe_separated K Spacetime fun x => forget_injective ?_⟩
  have e : forget (q.value x) = fun b => read (f b) x.val := by
    rw [← k x, ← hf, ← spot_eq]
    rfl
  refine e.trans ?_
  change _ = forget ((into K (0 : Spacetime)).app ((realizeMap (openMap f h)).app (bodyPoint x)))
  rw [body_map]
  rfl

omit hf in
theorem source_plot {U : Domain K} (h : U.carrier ⊆ whole.carrier) :
    ((preferred K (0 : Spacetime)).pre (.inc h)).map =
      (into K (0 : Spacetime)).comp (realizeMap (inclusion h)) :=
  congrArg (into K (0 : Spacetime)).comp (inclusion_eq (U := whole) h).symm

private theorem tensor_law (s s' : Bilinear (glued K Spacetime))
    (match_ : ∀ {U : Domain K} (h : U.carrier ⊆ whole.carrier) (q : Probe U (glued K Spacetime)),
      Matches a.act ((preferred K (0 : Spacetime)).pre (.inc h)) q →
      Tensor.pull (glued_fans K Spacetime) ((preferred K (0 : Spacetime)).pre (.inc h)).map s' =
        Tensor.pull (glued_fans K Spacetime) q.map s) (i j : Label) (v : Spacetime) :
    read ((ordinaryBilinear K Spacetime s').val 0 i j) v =
      ∑ b, ∑ c, partialD i (read (f b)) v * partialD j (read (f c)) v *
        read ((ordinaryBilinear K Spacetime s).val 0 b c) (fun e => read (f e) v) := by
  obtain ⟨U,h,q,hv,k,hq⟩ := local_plot a f hf v
  let x : Point U := ⟨v,hv⟩
  let l := (coords (bodyPoint x)).symm (dir i)
  let r := (coords (bodyPoint x)).symm (dir j)
  have e := congrArg (fun b : Bilinear (openSpace U) => b.value l r) (match_ h q k)
  have e' := (Bilinear.value_pull _ _ _ l r).symm.trans (e.trans (Bilinear.value_pull _ _ _ l r))
  rw [source_plot, hq] at e'
  have k' := (tensor_probe (inclusion h) s' x (dir i) (dir j)).symm.trans
    (e'.trans (tensor_probe (openMap f h) s x (dir i) (dir j)))
  rw [inclusion_push, inclusion_push, openMap_push, openMap_push] at k'
  refine (pairing_dir ((ordinaryBilinear K Spacetime s').val 0) v i j).symm.trans (k'.trans ?_)
  have c (i b : Label) : (mapOf f).push (pt v) (dir i) b = partialD i (read (f b)) v := by
    rw [mapOf_push]
    simp [dir, Pi.single_apply]
  unfold pairing
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (c i b) (c j b')) rfl

/-- The components of a pulled-back source. -/
theorem source_components (s : Bilinear (glued K Spacetime)) (i j : Label) (v : Spacetime) :
    read ((ordinaryBilinear K Spacetime (pullSource a s)).val 0 i j) v =
      ∑ b, ∑ c, partialD i (read (f b)) v * partialD j (read (f c)) v *
        read ((ordinaryBilinear K Spacetime s).val 0 b c) (fun e => read (f e) v) :=
  tensor_law a f hf s _ (fun _ _ k => match_source a k s) i j v

/-- The components of a pulled-back metric. -/
theorem metric_components (g : MetricTensor (glued K Spacetime)) (i j : Label) (v : Spacetime) :
    read ((ordinaryMetric K Spacetime (pullMetric a g)).g.val 0 i j) v =
      ∑ b, ∑ c, partialD i (read (f b)) v * partialD j (read (f c)) v *
        read ((ordinaryMetric K Spacetime g).g.val 0 b c) (fun e => read (f e) v) :=
  tensor_law a f hf g.val (pullMetric a g).val
    (fun _ _ k => congrArg Subtype.val (match_metric a k g)) i j v

/-- The derivative sends the pulled-back vector field to the original one. -/
theorem vector_components (s : VectorField (glued K Spacetime)) (b : Label) (v : Spacetime) :
    ∑ i, partialD i (read (f b)) v *
        read ((ordinaryField (pullVector a s)).val 0 i) v =
      read ((ordinaryField s).val 0 b) (fun e => read (f e) v) := by
  obtain ⟨U,h,q,hv,k,hq⟩ := local_plot a f hf v
  let x : Point U := ⟨v,hv⟩
  have l := vector_probe (inclusion h) _ (source_plot h) (pullVector a s) x
  have r := vector_probe (openMap f h) q hq s x
  rw [← match_vector a k s] at r
  rw [inclusion_push] at l
  rw [l, openMap_push] at r
  refine Eq.trans ?_ (congrFun r b)
  refine Eq.trans ?_ (mapOf_push f v _ b).symm
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The Jacobian of a local map has no kernel. -/
theorem jacobian_injective (v : Spacetime) {w w' : Spacetime}
    (e : ∀ b, ∑ i, partialD i (read (f b)) v * w i = ∑ i, partialD i (read (f b)) v * w' i) :
    w = w' := by
  obtain ⟨U,h,q,hv,_,hq⟩ := local_plot a f hf v
  let x : Point U := ⟨v,hv⟩
  have p : (openMap f h).push x w = (openMap f h).push x w' := by
    funext b
    rw [openMap_push, openMap_push, mapOf_push, mapOf_push]
    simpa only [mul_comm] using e b
  rw [← tangent_body, ← tangent_body] at p
  have t := (coords ((realizeMap (openMap f h)).app (bodyPoint x))).injective p
  have inj := (q.etale (bodyPoint x)).injective
  rw [hq] at inj
  have k := inj (congrArg (push (into K (0 : Spacetime))) t)
  exact (coords (bodyPoint x)).symm.injective k

variable (N : Flat.Geometry) (z : Flat.Vector)

omit hf in
/-- The metric and the vector field pulled back along a local map, in components. -/
abbrev pulledMetric : Flat.Geometry :=
  ordinaryMetric K Spacetime (pullMetric a ((ordinaryMetric K Spacetime).symm N))

omit hf in
abbrev pulledVector : Flat.Vector := ordinaryField (pullVector a (ordinaryField.symm z))

theorem local_pullback :
    PullbackBy f (ordinary (N.g.val 0) (z.val 0))
      (ordinary ((pulledMetric a N).g.val 0) ((pulledVector a z).val 0)) := by
  apply (pullbackBy_iff f _ _ _ _).mpr
  constructor
  · intro i j v
    have e := metric_components a f hf ((ordinaryMetric K Spacetime).symm N) i j v
    rw [Equiv.apply_symm_apply] at e
    exact e
  · intro b v
    have e := vector_components a f hf (ordinaryField.symm z) b v
    rw [Equiv.apply_symm_apply] at e
    exact e

/-- The internal pullback determines the pulled-back components. -/
theorem local_pullback_iff (g : Label → Label → Fn whole) (u : Label → Fn whole) :
    PullbackBy f (ordinary (N.g.val 0) (z.val 0)) (ordinary g u) ↔
      g = (pulledMetric a N).g.val 0 ∧ u = (pulledVector a z).val 0 := by
  have here := (pullbackBy_iff f _ _ _ _).mp (local_pullback a f hf N z)
  constructor
  · intro h
    have k := (pullbackBy_iff f _ _ _ _).mp h
    constructor
    · funext i j
      apply read_injective
      funext v
      exact (k.1 i j v).trans (here.1 i j v).symm
    · have e (v : Spacetime) := jacobian_injective a f hf v
        (w := fun i => read (u i) v) (w' := fun i => read ((pulledVector a z).val 0 i) v)
        fun b => (k.2 b v).trans (here.2 b v).symm
      funext i
      apply read_injective
      funext v
      exact congrFun (e v) i
  · rintro ⟨rfl,rfl⟩
    exact local_pullback a f hf N z

/-- Pulled-back scalars are compositions with f. -/
theorem local_scalar (Λ : Flat.Scalar) (v : Spacetime) :
    readScalar (ordinaryScalar (pullScalar a (ordinaryScalar.symm Λ))) v =
      readScalar Λ (fun b => read (f b) v) := by
  have e := scalar_local a (ordinaryScalar.symm Λ) ((points K Spacetime).symm v)
  rw [hf] at e
  have l : (manifoldScalars K Spacetime (ordinaryScalar.symm Λ)).val
      (fun b => read (f b) v) = readScalar Λ (fun b => read (f b) v) := by
    have k : read ((ordinaryScalar (ordinaryScalar.symm Λ)).val fun b => read (f b) v)
        (fun b => read (f b) v) = readScalar Λ (fun b => read (f b) v) := by
      rw [Equiv.apply_symm_apply, readScalar_at]
    exact k
  refine Eq.trans ?_ (e.trans l)
  exact (congrFun (readScalar_at (ordinaryScalar (pullScalar a (ordinaryScalar.symm Λ))) v) v).symm

/-- Pulled-back sources have the tensor law. -/
theorem local_source (S : Flat.Tensor) (i j : Label) (v : Spacetime) :
    readTensor (ordinaryBilinear K Spacetime (pullSource a ((ordinaryBilinear K Spacetime).symm S)))
        i j v =
      ∑ b, ∑ c, partialD i (read (f b)) v * partialD j (read (f c)) v *
        readTensor S b c (fun e => read (f e) v) := by
  have e := source_components a f hf ((ordinaryBilinear K Spacetime).symm S) i j v
  rw [Equiv.apply_symm_apply] at e
  exact e
end pull

section placements

theorem metric_eq {N N' : Flat.Geometry} (h : N.g.val 0 = N'.g.val 0) : N = N' :=
  GR.Atlas.Geometry.determine <| flatTensors.injective <| Subtype.ext <|
    funext fun i => funext fun j => congrArg read (congrFun (congrFun h i) j)

theorem vector_eq {z z' : Flat.Vector} (h : z.val 0 = z'.val 0) : z = z' :=
  flatVectors.injective <| Subtype.ext <| funext fun i => congrArg read (congrFun h i)

variable (ψ : Placement Spacetime)

theorem placement_smooth (a : Label) : ContDiff ℝ ∞ fun v => ψ.val v a :=
  contDiff_pi.mp (contMDiff_iff_contDiff.mp ψ.property.1.contMDiff) a

/-- The components of an open embedding of ℝ⁴ into itself. -/
def placementMap (a : Label) : Fn whole := lift (fun v => ψ.val v a) (placement_smooth ψ a)

@[simp] theorem read_placementMap (a : Label) (v : Spacetime) :
    read (placementMap ψ a) v = ψ.val v a := rfl

theorem placement_act (v : Spacetime) :
    forget ((localMap ψ.val ψ.property).act ((points K Spacetime).symm v)) =
      fun b => read (placementMap ψ b) v :=
  (localMap_act ψ.val ψ.property _).trans
    (congrArg ψ.val ((points K Spacetime).apply_symm_apply v))

/-- Along an open embedding the internal pullback is the pullback of path fields. -/
theorem placement_pullback (N N' : Flat.Geometry) (z z' : Flat.Vector) :
    PullbackBy (placementMap ψ) (ordinary (fun i j => N.g.val 0 i j) (fun i => z.val 0 i))
        (ordinary (fun i j => N'.g.val 0 i j) (fun i => z'.val 0 i)) ↔
      pullMetric (localMap ψ.val ψ.property) ((ordinaryMetric K Spacetime).symm N) =
        (ordinaryMetric K Spacetime).symm N' ∧
      pullVector (localMap ψ.val ψ.property) (ordinaryField.symm z) = ordinaryField.symm z' := by
  rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply]
  refine (local_pullback_iff (localMap ψ.val ψ.property) (placementMap ψ) (placement_act ψ)
    N z (N'.g.val 0) (z'.val 0)).trans (and_congr ?_ ?_)
  · exact ⟨fun h => (metric_eq h).symm, fun h => by rw [← h]⟩
  · exact ⟨fun h => (vector_eq h).symm, fun h => by rw [← h]⟩
end placements

#print axioms scalar_local
#print axioms metric_components
#print axioms vector_components
#print axioms jacobian_injective
#print axioms local_pullback
#print axioms local_pullback_iff
#print axioms local_scalar
#print axioms local_source
#print axioms placement_pullback
end
end ToposProof.Gravity.Families
