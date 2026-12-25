import comparison.FamilyOpen
import comparison.FamilyBalls

/-! Fields on a four-manifold M are the coherent families of fields on its
embedded copies of ℝ⁴. The argument is uniform in the kind of field. Two copies
meeting at a point contain a common smaller copy, and this suffices for gluing
along arbitrary smooth probes. -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Spacetime GR.Smooth Four
open GR.Synthetic.FieldKind
open scoped ContDiff Manifold
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Label → ℝ) M]
  [IsManifold 𝓘(ℝ, Label → ℝ) ∞ M]

abbrev Placement.map (φ : Placement M) : LocalMap (glued K Spacetime) (glued K M) :=
  localMap φ.val φ.property

section
variable {P : FieldKind} (dR : P.Ready (glued_fans K Spacetime)) (dM : P.Ready (glued_fans K M))

/-- Pull a field on M back to an embedded copy of ℝ⁴. -/
def down (t : P.obj (glued K M)) (φ : Placement M) : P.obj (glued K Spacetime) :=
  change dR dM φ.map t

/-- Compatibility with every smaller embedded copy. -/
def Coherent (z : Placement M → P.obj (glued K Spacetime)) : Prop :=
  ∀ (φ : Placement M) (ψ : Placement Spacetime), change dR dR ψ.map (z φ) = z (φ.pre ψ)

theorem down_coherent (t : P.obj (glued K M)) : Coherent dR (down dR dM t) := by
  intro φ ψ
  unfold down
  rw [change_comp dR dR dM, localMap_comp]
  rfl

variable {dR} {I : Type} [Fintype I] {U W : Domain I} {z : Placement M → P.obj (glued K Spacetime)}

omit [IsManifold 𝓘(ℝ, Label → ℝ) ∞ M] in
theorem same_values (c : Coherent dR z) (q q' : Probe W (glued K Spacetime)) (φ φ' : Placement M)
    (h : ∀ x : Point W, φ.val (forget (q.value x)) = φ'.val (forget (q'.value x))) :
    P.test (glued_fans K Spacetime) q (z φ) = P.test (glued_fans K Spacetime) q' (z φ') := by
  apply P.local_eq dR.glues
  intro x
  obtain ⟨ψ,ψ',w,hw,hw',e⟩ := refine_pair φ φ' _ _ (h x)
  obtain ⟨V,sub,hx,r,hr⟩ := lift_through ψ.val ψ.property q x w hw
  have hr' : Matches ψ'.map.act r (q'.pre (.inc sub)) := by
    intro t
    apply forget_injective
    rw [localMap_act]
    apply φ'.property.2
    have a : forget (ψ.map.act (r.value t)) = forget ((q.pre (.inc sub)).value t) :=
      congrArg forget (hr t)
    rw [localMap_act] at a
    have b : φ.val (ψ.val (forget (r.value t))) = φ'.val (ψ'.val (forget (r.value t))) :=
      congrFun (congrArg Subtype.val e) (forget (r.value t))
    rw [← b, a]
    exact h ⟨t.val, sub t.property⟩
  refine ⟨V,sub,hx,?_⟩
  rw [P.cut_pre, P.cut_pre]
  have a := change_spec dR dR ψ.map (z φ) r (q.pre (.inc sub)) hr
  have b := change_spec dR dR ψ'.map (z φ') r (q'.pre (.inc sub)) hr'
  rw [← a, ← b, c φ ψ, c φ' ψ', e]

variable (z) in
/-- The local field on U determined by the values on all copies of ℝ⁴. -/
def Rep (p : Probe U (glued K M)) (t : P.At U) : Prop :=
  ∀ {J : Type} [Fintype J] {W : Domain J} (r : Probe W (openSpace U)) (φ : Placement M)
    (q : Probe W (glued K Spacetime)), Matches φ.map.act q (p.pre r) →
      P.onProbe r t = P.test (glued_fans K Spacetime) q (z φ)

theorem near (p : Probe U (glued K M)) (x : Point U) :
    ∃ (V : Domain I) (sub : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
      ∃ (φ : Placement M) (q : Probe V (glued K Spacetime)),
        Matches φ.map.act q (p.pre (.inc sub)) := by
  obtain ⟨φ,v,e⟩ := placed_at (forget (p.value x))
  obtain ⟨V,sub,hx,q,hq⟩ := lift_through φ.val φ.property p x v e
  exact ⟨V,sub,hx,φ,q,hq⟩

include dR in
theorem rep_unique (p : Probe U (glued K M)) {s t : P.At U} (hs : Rep z p s) (ht : Rep z p t) :
    s = t := by
  apply P.local_eq dR.glues
  intro x
  obtain ⟨V,sub,hx,φ,q,hq⟩ := near p x
  exact ⟨V,sub,hx,(hs _ φ q hq).trans (ht _ φ q hq).symm⟩

theorem rep_pre {J : Type} [Fintype J] {W : Domain J} (p : Probe U (glued K M)) {t : P.At U}
    (h : Rep z p t) (r : Probe W (openSpace U)) : Rep z (p.pre r) (P.onProbe r t) := by
  intro L _ D k φ q hq
  rw [P.on_pre]
  exact h (r.pre k) φ q hq

theorem rep_exists (c : Coherent dR z) (p : Probe U (glued K M)) : ∃ t : P.At U, Rep z p t := by
  choose V sub mem φ q hq using near p
  have read (x : Point U) (t : Point (V x)) :
      (φ x).val (forget ((q x).value t)) = forget (p.value ⟨t.val, sub x t.property⟩) := by
    rw [← localMap_act (φ x).val (φ x).property]
    exact congrArg forget (hq x t)
  let y := fun x => P.test (glued_fans K Spacetime) (q x) (z (φ x))
  have agree : P.Agree V y := by
    intro x x'
    refine (P.cut_pre _ _ _ _).trans (Eq.trans ?_ (P.cut_pre _ _ _ _).symm)
    apply same_values c
    intro t
    exact (read x ⟨t.val, t.property.1⟩).trans (read x' ⟨t.val, t.property.2⟩).symm
  obtain ⟨t,ht,_⟩ := dR.glues V sub mem y agree
  refine ⟨t,?_⟩
  intro J _ W r θ b hb
  apply P.local_eq dR.glues
  intro x
  let a := realPoint (r.value x)
  obtain ⟨L,k,hx,s,hs⟩ := r.shrink (sub a) x (mem a)
  refine ⟨L,k,hx,?_⟩
  have e : P.onProbe (.inc (sub a)) t = P.test _ (q a) (z (φ a)) := ht a
  rw [P.cut_pre]
  unfold cut
  rw [P.on_pre, ← hs, ← P.on_pre, e, P.test_pre]
  apply same_values c
  intro u
  have l := read a (realPoint (s.value u))
  have m : forget ((p.pre r).value ⟨u.val, k u.property⟩) =
      θ.val (forget (b.value ⟨u.val, k u.property⟩)) := by
    rw [← localMap_act θ.val θ.property]
    exact (congrArg forget (hb ⟨u.val, k u.property⟩)).symm
  refine Eq.trans l (Eq.trans ?_ m)
  have g := congrArg (fun f : Probe L (openSpace U) => forget (p.map.app (f.value u))) hs
  exact g

/-- Coherent families on the copies of ℝ⁴ glue uniquely. -/
theorem glue_placements (c : Coherent dR z) :
    ∃! t : P.obj (glued K M), ∀ φ, down dR dM t φ = z φ := by
  let y {I : Type} [Fintype I] {U : Domain I} (p : Probe U (glued K M)) : P.At U :=
    (rep_exists c p).choose
  have hy {I : Type} [Fintype I] {U : Domain I} (p : Probe U (glued K M)) : Rep z p (y p) :=
    (rep_exists c p).choose_spec
  obtain ⟨t,ht,_⟩ := dM.descent (fun p => y p) (fun p r =>
    rep_unique (dR := dR) _ (rep_pre p (hy p) r) (hy (p.pre r)))
  refine ⟨t,?_,?_⟩
  · intro φ
    refine P.unique_pull _ _ _ _ dR.glues dR.descent (change_spec dR dM φ.map t) ?_
    intro I _ U p q h
    rw [ht]
    exact ((P.identity _ _).symm.trans (hy q (.id U) φ p h)).symm
  · intro t' h'
    apply P.test_ext dM.descent
    intro I _ U p
    apply P.local_eq dM.glues
    intro x
    obtain ⟨V,sub,hx,φ,q,hq⟩ := near p x
    refine ⟨V,sub,hx,?_⟩
    rw [P.cut_pre, P.cut_pre, ← change_spec dR dM φ.map _ q _ hq, ht]
    exact (congrArg (P.test (glued_fans K Spacetime) q) (h' φ)).trans (hy _ (.id V) φ q hq).symm |>.trans
      (P.identity _ _)
end

section solutions
variable (φ : Placement M)

abbrev placedMetric (g : MetricTensor (glued K M)) : MetricTensor (glued K Spacetime) :=
  pullMetric φ.map g
abbrev placedVector (v : VectorField (glued K M)) : VectorField (glued K Spacetime) :=
  pullVector φ.map v

/-- Every ordinary point of M lies on a probe that also maps to a copy of ℝ⁴. -/
theorem covering_lift (y : (glued K M).obj body) :
    ∃ (φ : Placement M) (U : Domain K) (p : Probe U (glued K Spacetime))
      (q : Probe U (glued K M)) (x : Pt U body), q.map.app x = y ∧ Matches φ.map.act p q := by
  obtain ⟨φ,v,e⟩ := placed_at (forget y)
  obtain ⟨U,p,q,x,hx,h⟩ := local_lift φ.map ((points K Spacetime).symm v)
  refine ⟨φ,U,p,q,x,?_,h⟩
  apply forget_injective
  have a : forget (φ.map.act (p.map.app x)) = forget (q.map.app x) :=
    congrArg forget (h (realPoint x))
  rw [← a, localMap_act, hx]
  exact (congrArg φ.val ((points K Spacetime).apply_symm_apply v)).trans e

theorem lorentz_placed (g : MetricTensor (glued K M)) :
    LorentzSignature g.val ↔ ∀ φ : Placement M, LorentzSignature (placedMetric φ g).val := by
  refine ⟨fun h φ => lorentz_change φ.map h, fun h => (lorentz_body g).mpr fun y => ?_⟩
  obtain ⟨φ,U,p,q,x,rfl,m⟩ := covering_lift y
  have k := match_metric φ.map m g
  apply (frame_image (Tensor.chart_fans U) (glued_fans Four M) q.etale
    (pull_isometry (glued_fans Four M) q.map g.val) x _).mp
  have e := (frame_image (Tensor.chart_fans U) (glued_fans Four Spacetime) p.etale
    (pull_isometry (glued_fans Four Spacetime) p.map (placedMetric φ g).val) x
      (RingHom.id ℝ)).mpr ((lorentz_body _).mp (h φ) _)
  have b := congrArg (fun t : MetricTensor (openSpace U) => t.val) k
  exact Eq.mp (congrArg (fun t => HasLorentzFrame t x (RingHom.id ℝ)) b) e

theorem observer_placed (g : MetricTensor (glued K M)) (v : VectorField (glued K M)) :
    Observer g.val v ↔ ∀ φ : Placement M, Observer (placedMetric φ g).val (placedVector φ v) := by
  refine ⟨fun h φ => cooriented_change φ.map (g := g) h, fun h =>
    (cooriented_body g.val v v).mpr fun y => ?_⟩
  obtain ⟨φ,U,p,q,x,rfl,m⟩ := covering_lift y
  have k := match_metric φ.map m g
  have l := match_vector φ.map m v
  have a := pair_restrict (Tensor.chart_fans U) (glued_fans Four M) q.etale g v v x
  have b := pair_restrict (Tensor.chart_fans U) (glued_fans Four Spacetime) p.etale
    (placedMetric φ g) (placedVector φ v) (placedVector φ v) x
  rw [k, l] at b
  rw [← a, b]
  exact (cooriented_body _ _ _).mp (h φ) _

theorem einstein_placed (g : MetricTensor (glued K M)) (Λ κ : Scalar (glued K M))
    (S : Bilinear (glued K M)) :
    Einstein g Λ κ S ↔ ∀ φ : Placement M, Einstein (placedMetric φ g) (pullScalar φ.map Λ)
      (pullScalar φ.map κ) (pullSource φ.map S) := by
  refine ⟨fun h φ => einstein_change φ.map h, fun h => ?_⟩
  apply (intrinsic_iff _ _ _ _).mpr
  apply (body_balance _ _ _ _ _).mpr
  intro y
  obtain ⟨φ,U,p,q,x,rfl,m⟩ := covering_lift y
  apply einstein_at_image _ _ _ _ (Tensor.chart_fans U) q.etale
    (k := Etale.metric q.etale (Tensor.chart_fans _) (glued_fans K M) g)
    (pull_isometry (glued_fans K M) q.map _) _ x
  rw [← match_metric φ.map m, ← match_scalar φ.map m, ← match_scalar φ.map m,
    ← match_source φ.map m]
  exact (h φ).pull (Tensor.chart_fans U) (glued_fans K Spacetime) p.etale
end solutions

/-- A coherent family of metrics and observers on the copies of ℝ⁴ is the
restriction of exactly one metric and one observer on M. -/
theorem glue_fields (g : Placement M → MetricTensor (glued K Spacetime))
    (v : Placement M → VectorField (glued K Spacetime))
    (cg : ∀ φ (ψ : Placement Spacetime), pullMetric ψ.map (g φ) = g (φ.pre ψ))
    (cv : ∀ φ (ψ : Placement Spacetime), pullVector ψ.map (v φ) = v (φ.pre ψ)) :
    ∃! z : MetricTensor (glued K M) × VectorField (glued K M),
      ∀ φ, placedMetric φ z.1 = g φ ∧ placedVector φ z.2 = v φ := by
  obtain ⟨a,ha,ua⟩ := glue_placements (dR := metrics_ready K Spacetime) (metrics_ready K M) (z := g) cg
  obtain ⟨b,hb,ub⟩ := glue_placements (dR := vectors_ready K Spacetime) (vectors_ready K M) (z := v) cv
  exact ⟨(a,b), fun φ => ⟨ha φ, hb φ⟩, fun z h =>
    Prod.ext (ua z.1 fun φ => (h φ).1) (ub z.2 fun φ => (h φ).2)⟩

#print axioms lorentz_placed
#print axioms observer_placed
#print axioms einstein_placed
#print axioms glue_fields
#print axioms same_values
#print axioms glue_placements
end
end ToposProof.Gravity.Families
