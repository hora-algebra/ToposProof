import representation.FiniteRigid
import representation.TitsForm

/-! Among the diagrams with given dimensions take one with the fewest
endomorphisms. If it is a direct sum of A and B, then B has no nonsplit
extension by A, since the middle term of such an extension has the same
dimensions and fewer endomorphisms. Hence if every indecomposable diagram is
rigid, so is this one, and the Euler form writes the Tits form of its dimension
vector as the dimension of its endomorphisms. The Tits form is then positive. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
open Parallel (VertexFinite)
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q]

/-- Morphisms, as a subspace of the families of linear maps. -/
abbrev Homs (V W : OppRep K Q) := LinearMap.ker (coboundary V W)

def homDim (V W : OppRep K Q) : ℕ := Module.finrank K (Homs V W)

variable {A B V W X Y Z : OppRep K Q}

def pre (f : X ⟶ Y) (Z : OppRep K Q) : Homs Y Z →ₗ[K] Homs X Z where
  toFun h := ⟨fun i => (h.val i).comp (f.app i), (kernelHom X Z).symm
    (f ≫ kernelHom Y Z h) |>.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def after (Z : OppRep K Q) (f : X ⟶ Y) : Homs Z X →ₗ[K] Homs Z Y where
  toFun h := ⟨fun i => (f.app i).comp (h.val i), (kernelHom Z Y).symm
    (kernelHom Z X h ≫ f) |>.property⟩
  map_add' g h := Subtype.ext (funext fun i => LinearMap.ext fun x =>
    map_add (f.app i) (g.val i x) (h.val i x))
  map_smul' c h := Subtype.ext (funext fun i => LinearMap.ext fun x =>
    map_smul (f.app i) c (h.val i x))

theorem homs_ext {g h : Homs V W} (e : ∀ i x, g.val i x = h.val i x) : g = h :=
  Subtype.ext (funext fun i => LinearMap.ext (e i))

theorem homs_eq {g h : Homs V W} (e : g = h) (i : Q) (x : V.V i) : g.val i x = h.val i x :=
  e ▸ rfl

theorem pre_injective (f : X ⟶ Y) (s : ∀ i, Function.Surjective (f.app i)) :
    Function.Injective (pre f Z) := by
  intro g h e
  refine homs_ext fun i y => ?_
  obtain ⟨x, rfl⟩ := s i y
  exact homs_eq e i x

theorem post_injective (f : X ⟶ Y) (s : ∀ i, Function.Injective (f.app i)) :
    Function.Injective (after Z f) :=
  fun _ _ e => homs_ext fun i x => s i (homs_eq e i x)

section Finite
variable [Finite Q]

theorem homs_finite (hV : VertexFinite V) (hW : VertexFinite W) :
    Module.Finite K (Homs V W) := by
  have fV : ∀ i, Module.Finite K (V.V i) := hV
  have fW : ∀ i, Module.Finite K (W.V i) := hW
  infer_instance

theorem homDim_iso_le (hV : VertexFinite V) (d : V ≅ W) : homDim W W ≤ homDim V V := by
  have := homs_finite hV hV
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (after V d.inv).comp (pre d.hom W)) ?_
  exact (post_injective _ fun i => Function.LeftInverse.injective (g := d.hom.app i)
      (OppRep.Hom.at_eq d.inv_hom_id i)).comp
    (pre_injective _ fun i => Function.RightInverse.surjective (g := d.inv.app i)
      (OppRep.Hom.at_eq d.inv_hom_id i))

omit [Finite Q] in
theorem direct_finite (hA : VertexFinite A) (hB : VertexFinite B) :
    VertexFinite (OppRep.direct A B) := fun i => by
  have := hA i
  have := hB i
  exact (inferInstance : Module.Finite K (A.V i × B.V i))

theorem homDim_direct (hA : VertexFinite A) (hB : VertexFinite B) :
    homDim A A + homDim A B + (homDim B A + homDim B B) ≤
      homDim (OppRep.direct A B) (OppRep.direct A B) := by
  have hD := direct_finite hA hB
  have := homs_finite hA hA
  have := homs_finite hA hB
  have := homs_finite hB hA
  have := homs_finite hB hB
  have := homs_finite hA hD
  have := homs_finite hB hD
  have := homs_finite hD hD
  have right (Z : OppRep K Q) (hZ : VertexFinite Z) :
      homDim Z A + homDim Z B ≤ homDim Z (OppRep.direct A B) := by
    have := homs_finite hZ hA
    have := homs_finite hZ hB
    have := homs_finite hZ hD
    rw [homDim, homDim, ← Module.finrank_prod]
    refine LinearMap.finrank_le_finrank_of_injective (f :=
      (after Z (OppRep.bicone A B).inl).coprod (after Z (OppRep.bicone A B).inr)) ?_
    refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨g, h⟩ e
    have k (i) (x : Z.V i) : (g.val i x + 0, 0 + h.val i x) = (0 : A.V i × B.V i) :=
      homs_eq e i x
    refine Prod.ext (homs_ext fun i x => ?_) (homs_ext fun i x => ?_)
    · exact (add_zero _).symm.trans (congrArg Prod.fst (k i x))
    · exact (zero_add _).symm.trans (congrArg Prod.snd (k i x))
  refine (Nat.add_le_add (right A hA) (right B hB)).trans ?_
  rw [homDim, homDim, ← Module.finrank_prod]
  refine LinearMap.finrank_le_finrank_of_injective (f :=
    (pre (OppRep.bicone A B).fst _).coprod (pre (OppRep.bicone A B).snd _)) ?_
  refine (injective_iff_map_eq_zero _).mpr ?_
  rintro ⟨g, h⟩ e
  have k (i) (x : A.V i) (y : B.V i) : g.val i x + h.val i y = 0 := homs_eq e i (x, y)
  refine Prod.ext (homs_ext fun i x => ?_) (homs_ext fun i y => ?_)
  · have := k i x 0
    rwa [map_zero, add_zero] at this
  · have := k i 0 y
    rwa [map_zero, zero_add] at this

omit [Quiver.{0} Q] [Finite Q] in
theorem rank_le {L M N : Type} [AddCommGroup L] [Module K L] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [Module.Finite K L] [Module.Finite K M] [Module.Finite K N]
    (g : L →ₗ[K] M) (f : M →ₗ[K] N) (e : LinearMap.ker f ≤ LinearMap.range g) :
    Module.finrank K M ≤ Module.finrank K L + Module.finrank K N ∧
      (¬ Function.Surjective f → Module.finrank K M < Module.finrank K L + Module.finrank K N) := by
  have a := f.finrank_range_add_finrank_ker
  have b := (Submodule.finrank_mono e).trans g.finrank_range_le
  have c := (LinearMap.range f).finrank_le
  refine ⟨by omega, fun s => ?_⟩
  have d := Submodule.finrank_lt (s := LinearMap.range f)
    (fun t => s (LinearMap.range_eq_top.mp t))
  omega

omit [Finite Q] in
theorem twist_finite (hV : VertexFinite V) (hW : VertexFinite W) (c : Cocycle V W) :
    VertexFinite (twist c) := direct_finite hW hV

theorem homDim_into (hX : VertexFinite X) (hV : VertexFinite V) (hW : VertexFinite W)
    (c : Cocycle V W) : homDim X (twist c) ≤ homDim X W + homDim X V := by
  have := homs_finite hX hV
  have := homs_finite hX hW
  have := homs_finite hX (twist_finite hV hW c)
  refine (rank_le (after X (twistIn c)) (after X (twistOut c)) ?_).1
  intro f z
  have z (i) (x : X.V i) : (f.val i x).2 = 0 := homs_eq z i x
  refine ⟨⟨fun i => (LinearMap.fst K _ _).comp (f.val i), (coboundary_eq_zero _).mpr ?_⟩,
    homs_ext fun i x => Prod.ext rfl (z i x).symm⟩
  intro i j a x
  have k : (f.val i (X.arrow a x)).1 =
      W.arrow a (f.val j x).1 + c ⟨i, j, a⟩ (f.val j x).2 :=
    congrArg Prod.fst ((coboundary_eq_zero f.val).mp f.property a x)
  rw [z j x, map_zero, add_zero] at k
  exact k

theorem homDim_out (hY : VertexFinite Y) (hV : VertexFinite V) (hW : VertexFinite W)
    (c : Cocycle V W) : homDim (twist c) Y ≤ homDim V Y + homDim W Y ∧
      (¬ Function.Surjective (pre (twistIn c) Y) →
        homDim (twist c) Y < homDim V Y + homDim W Y) := by
  have := homs_finite hV hY
  have := homs_finite hW hY
  have := homs_finite (twist_finite hV hW c) hY
  refine rank_le (pre (twistOut c) Y) (pre (twistIn c) Y) ?_
  intro f z
  have z (i) (x : W.V i) : f.val i (x, 0) = 0 := homs_eq z i x
  have only (i) (x : W.V i) (y : V.V i) : f.val i (0, y) = f.val i (x, y) := by
    have s : ((x, y) : W.V i × V.V i) = (x, 0) + (0, y) :=
      Prod.ext (add_zero x).symm (zero_add y).symm
    exact ((congrArg (f.val i) s).trans ((map_add (f.val i) _ _).trans
      ((congrArg (· + _) (z i x)).trans (zero_add _)))).symm
  refine ⟨⟨fun i => (f.val i).comp (LinearMap.inr K _ _), (coboundary_eq_zero _).mpr ?_⟩,
    homs_ext fun i x => only i x.1 x.2⟩
  intro i j a y
  exact (only i _ _).trans ((coboundary_eq_zero f.val).mp f.property a (0, y))

/-- A nonsplit extension has fewer endomorphisms than the direct sum. -/
theorem homDim_twist (hV : VertexFinite V) (hW : VertexFinite W) (c : Cocycle V W)
    (n : c ∉ LinearMap.range (coboundary V W)) :
    homDim (twist c) (twist c) < homDim (OppRep.direct W V) (OppRep.direct W V) := by
  have strict := (homDim_out hW hV hW c).2 (by
    intro s
    obtain ⟨r, hr⟩ := s
      (⟨fun _ => LinearMap.id, (coboundary_eq_zero _).mpr fun _ _ => rfl⟩ : Homs W W)
    have r1 (i) (x : W.V i) : r.val i (x, 0) = x := homs_eq hr i x
    apply n
    refine ⟨fun i => (r.val i).comp (LinearMap.inr K _ _), funext fun ⟨i, j, a⟩ =>
      LinearMap.ext fun y => ?_⟩
    have k : r.val i (W.arrow a 0 + c ⟨i, j, a⟩ y, V.arrow a y) = W.arrow a (r.val j (0, y)) :=
      (coboundary_eq_zero r.val).mp r.property a (0, y)
    have s : ((W.arrow a 0 + c ⟨i, j, a⟩ y, V.arrow a y) : W.V i × V.V i) =
        (c ⟨i, j, a⟩ y, 0) + (0, V.arrow a y) :=
      Prod.ext (by simp) (by simp)
    have t := (congrArg (r.val i) s).symm.trans k
    have t := (map_add (r.val i) _ _).symm.trans t
    rw [r1] at t
    exact sub_eq_of_eq_add t.symm)
  have a := homDim_into (twist_finite hV hW c) hV hW c
  have b := (homDim_out hV hV hW c).1
  have d := homDim_direct hW hV
  omega

/-- The dimension vector. -/
def dimVec (V : OppRep K Q) (i : Q) : ℕ := Module.finrank K (V.V i)

/-- No diagram with the same dimensions has fewer endomorphisms. -/
def Minimal (V : OppRep K Q) : Prop :=
  ∀ W : OppRep K Q, VertexFinite W → dimVec W = dimVec V → homDim V V ≤ homDim W W

omit [Finite Q] in
theorem dimVec_direct (hA : VertexFinite A) (hB : VertexFinite B) :
    dimVec (OppRep.direct A B) = dimVec A + dimVec B := funext fun i => by
  have := hA i
  have := hB i
  exact Module.finrank_prod

/-- An isomorphism is linear at each vertex. -/
def isoAt (d : V ≅ W) (i : Q) : V.V i ≃ₗ[K] W.V i :=
  LinearEquiv.ofLinearMap (d.hom.app i) (d.inv.app i)
    (LinearMap.ext (OppRep.Hom.at_eq d.inv_hom_id i))
    (LinearMap.ext (OppRep.Hom.at_eq d.hom_inv_id i))

omit [Finite Q] in
theorem finite_iso (hV : VertexFinite V) (d : V ≅ W) : VertexFinite W := fun i => by
  have := hV i
  exact Module.Finite.equiv (isoAt d i)

omit [Finite Q] in
theorem dimVec_iso (d : V ≅ W) : dimVec V = dimVec W := funext fun i => (isoAt d i).finrank_eq

omit [Finite Q] in
theorem finite_left (hD : VertexFinite (OppRep.direct A B)) : VertexFinite A := fun i => by
  have : Module.Finite K (A.V i × B.V i) := hD i
  exact Module.Finite.of_surjective (LinearMap.fst K (A.V i) (B.V i)) LinearMap.fst_surjective

omit [Finite Q] in
theorem finite_right (hD : VertexFinite (OppRep.direct A B)) : VertexFinite B := fun i => by
  have : Module.Finite K (A.V i × B.V i) := hD i
  exact Module.Finite.of_surjective (LinearMap.snd K (A.V i) (B.V i)) LinearMap.snd_surjective

theorem Minimal.noExt (m : Minimal V) (hV : VertexFinite V) (d : V ≅ A ⊞ B) : NoExt B A := by
  have d := d ≪≫ (OppRep.directIso A B).symm
  have hD := finite_iso hV d
  have hA := finite_left hD
  have hB := finite_right hD
  intro c
  by_contra n
  have lt := homDim_twist hB hA c n
  have le := m (twist c) (twist_finite hB hA c)
    ((dimVec_direct hA hB).trans ((dimVec_direct hA hB).symm.trans (dimVec_iso d).symm))
  exact absurd (homDim_iso_le hV d) (by omega)

omit [Finite Q] in
theorem rigid_zero (z : IsZero A) : Rigid A := noExt_iff.mpr fun _ => ⟨0, fun _ _ =>
  ((OppRep.zero_iff A).mp z _ _).trans ((OppRep.zero_iff A).mp z _ _).symm⟩

section Size
variable [Fintype Q]

omit [Finite Q] in
theorem size_pos (hV : VertexFinite V) (n : ¬ IsZero V) : 0 < size V := by
  rw [OppRep.zero_iff] at n
  push Not at n
  obtain ⟨i, x, hx⟩ := n
  have := hV i
  have : Nontrivial (V.V i) := ⟨x, 0, hx⟩
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ i, Module.finrank_pos⟩

omit [Finite Q] in
/-- A nonzero decomposable diagram is a sum of two smaller ones. -/
theorem smaller (hA : VertexFinite A) (n : ¬ IsZero A) (h : ¬ Indecomposable A) :
    ∃ Y Z : OppRep K Q, Nonempty (A ≅ Y ⊞ Z) ∧ VertexFinite Y ∧ VertexFinite Z ∧
      ¬ IsZero Y ∧ size Y < size A ∧ size Z < size A := by
  have h : ¬ (¬ IsZero A ∧ ∀ Y Z : OppRep K Q, (A ≅ Y ⊞ Z) → IsZero Y ∨ IsZero Z) := h
  push Not at h
  obtain ⟨Y, Z, d, y, z⟩ := h n
  have hD := finite_iso hA (d ≪≫ (OppRep.directIso Y Z).symm)
  have hY := finite_left hD
  have hZ := finite_right hD
  have t : size A = size Y + size Z := by
    change ∑ i, dimVec A i = _
    rw [dimVec_iso (d ≪≫ (OppRep.directIso Y Z).symm), dimVec_direct hY hZ]
    exact Finset.sum_add_distrib
  have := size_pos hY y
  have := size_pos hZ z
  exact ⟨Y, Z, ⟨d⟩, hY, hZ, y, by omega, by omega⟩

theorem Minimal.summand (m : Minimal V) (hV : VertexFinite V)
    (h : ∀ A : OppRep K Q, VertexFinite A → Indecomposable A → Rigid A)
    (A B : OppRep K Q) (hA : VertexFinite A) (d : V ≅ A ⊞ B) : Rigid A := by
  by_cases z : IsZero A
  · exact rigid_zero z
  by_cases i : Indecomposable A
  · exact h A hA i
  obtain ⟨Y, Z, ⟨e⟩, hY, hZ, _, lY, lZ⟩ := smaller hA z i
  have first : V ≅ Y ⊞ (Z ⊞ B) :=
    d ≪≫ biprod.mapIso e (Iso.refl B) ≪≫ biprod.associator Y Z B
  have second : V ≅ Z ⊞ (Y ⊞ B) :=
    d ≪≫ biprod.mapIso (e ≪≫ biprod.braiding Y Z) (Iso.refl B) ≪≫ biprod.associator Z Y B
  have rY := Minimal.summand m hV h Y _ hY first
  have rZ := Minimal.summand m hV h Z _ hZ second
  have zy := (noExt_biprod_left.mp (m.noExt hV first)).1
  have yz := (noExt_biprod_left.mp (m.noExt hV second)).1
  exact (rigid_iso e).mpr (noExt_biprod_left.mpr
    ⟨noExt_biprod_right.mpr ⟨rY, yz⟩, noExt_biprod_right.mpr ⟨zy, rZ⟩⟩)
termination_by size A

end Size

omit [Finite Q] in
theorem exists_minimal (K : Type) [Field K] (d : Q → ℕ) :
    ∃ V : OppRep K Q, VertexFinite V ∧ dimVec V = d ∧ Minimal V := by
  let P (n : ℕ) := ∃ V : OppRep K Q, VertexFinite V ∧ dimVec V = d ∧ homDim V V = n
  have ex : ∃ n, P n := by
    let V : OppRep K Q := { V := fun i => Fin (d i) → K, arrow := fun _ => 0 }
    exact ⟨_, V, fun i => (inferInstance : Module.Finite K (Fin (d i) → K)),
      funext fun i => Module.finrank_fin_fun K, rfl⟩
  classical
  obtain ⟨V, hV, e, n⟩ := Nat.find_spec ex
  refine ⟨V, hV, e, fun W hW k => ?_⟩
  rw [n]
  exact Nat.find_min' ex ⟨W, hW, k.trans e, rfl⟩

/-- If every indecomposable diagram is rigid, every dimension vector has a rigid diagram. -/
theorem exists_rigid (h : ∀ A : OppRep K Q, VertexFinite A → Indecomposable A → Rigid A)
    (d : Q → ℕ) : ∃ V : OppRep K Q, VertexFinite V ∧ dimVec V = d ∧ Rigid V := by
  have := Fintype.ofFinite Q
  obtain ⟨V, hV, e, m⟩ := exists_minimal K d
  let O : OppRep K Q := { V := fun _ => PUnit, arrow := fun _ => 0 }
  have zO : IsZero O := (OppRep.zero_iff O).mpr fun _ _ => rfl
  have split : V ≅ V ⊞ O := by
    refine ⟨biprod.inl, biprod.fst, biprod.inl_fst, ?_⟩
    apply biprod.hom_ext
    · simp
    · exact zO.eq_of_tgt _ _
  exact ⟨V, hV, e, m.summand hV h V O hV split⟩

/-- A rigid diagram of lines bounds the number of edges. -/
theorem arrows_finite (h : ∀ A : OppRep K Q, VertexFinite A → Indecomposable A → Rigid A) :
    Finite (Arrows Q) := by
  obtain ⟨V, hV, one, r⟩ := exists_rigid h (fun _ => 1)
  have fV : ∀ i, Module.Finite K (V.V i) := hV
  have : Module.Finite K (Cocycle V V) := Module.Finite.of_surjective _ r
  have line (i : Q) : Nonempty (V.V i ≃ₗ[K] K) :=
    FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      ((congrFun one i).trans (Module.finrank_self K).symm)
  let c (e : Arrows Q) : V.V e.2.1 →ₗ[K] V.V e.1 :=
    ((line e.1).some.symm.toLinearMap).comp (line e.2.1).some.toLinearMap
  let s : (Arrows Q →₀ K) →ₗ[K] Cocycle V V :=
    { toFun := fun g e => g e • c e
      map_add' := fun f g => funext fun e => add_smul (f e) (g e) (c e)
      map_smul' := fun a g => funext fun e => mul_smul a (g e) (c e) }
  have inj : Function.Injective s := by
    intro f g k
    ext e
    obtain ⟨x, hx⟩ := (line e.2.1).some.surjective 1
    have k := congrArg (line e.1).some (LinearMap.congr_fun (congrFun k e) x)
    simpa [s, c, hx] using k
  exact (Module.finite_finsupp_self_iff.mp (Module.Finite.of_injective s inj)).resolve_left
    (not_subsingleton K)

theorem homDim_pos (hV : VertexFinite V) (n : ¬ IsZero V) : 0 < homDim V V := by
  have := homs_finite hV hV
  refine Module.finrank_pos_iff_exists_ne_zero.mpr
    ⟨⟨fun _ => LinearMap.id, (coboundary_eq_zero _).mpr fun _ _ => rfl⟩, fun z => ?_⟩
  exact n ((OppRep.zero_iff V).mpr fun i x => homs_eq z i x)

end Finite

/-- The number of edges from the second vertex to the first. -/
def edges (Q : Type) [Quiver.{0} Q] (i j : Q) : ℕ := Nat.card (j ⟶ i)

section Euler
variable [Fintype Q] [∀ i j : Q, Finite (i ⟶ j)]

theorem euler_dim (hV : VertexFinite V) (hW : VertexFinite W) :
    Tits.euler (edges Q) (Tits.cast (dimVec V)) (Tits.cast (dimVec W)) =
      (homDim V W : ℤ) - Module.finrank K (Ext V W) := by
  have (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  have h := euler_form hV hW
  have s : ∑ e : Arrows Q, Module.finrank K (V.V e.2.1) * Module.finrank K (W.V e.1) =
      ∑ j, ∑ i, edges Q j i * (dimVec V j * dimVec W i) := by
    rw [Finset.sum_comm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (Finset.sum_const (dimVec V j * dimVec W i)).trans ?_
    rw [smul_eq_mul, Finset.card_univ, edges, Nat.card_eq_fintype_card]
  rw [s] at h
  have h : (homDim V W : ℤ) + ∑ j, ∑ i, (edges Q j i : ℤ) * (dimVec V j * dimVec W i) =
      Module.finrank K (Ext V W) + ∑ i, (dimVec V i : ℤ) * dimVec W i := by
    exact_mod_cast h
  simp only [Tits.euler, Tits.cast]
  linarith

theorem euler_noExt (hV : VertexFinite V) (hW : VertexFinite W) (n : NoExt V W) :
    Tits.euler (edges Q) (Tits.cast (dimVec V)) (Tits.cast (dimVec W)) = homDim V W := by
  have (i j : Q) : Fintype (i ⟶ j) := Fintype.ofFinite _
  rw [euler_dim hV hW, (noExt_iff_finrank hV hW).mp n]
  simp

/-- If every indecomposable diagram is rigid, the Tits form is positive. -/
theorem tits_positive
    (h : ∀ A : OppRep K Q, VertexFinite A → Indecomposable A → Rigid A)
    (d : Q → ℕ) (n : d ≠ 0) : 0 < Tits.tits (edges Q) (Tits.cast d) := by
  obtain ⟨V, hV, rfl, r⟩ := exists_rigid h d
  rw [Tits.tits, euler_noExt hV hV r]
  refine Int.natCast_pos.mpr (homDim_pos hV fun z => n (funext fun i => ?_))
  have : Subsingleton (V.V i) := ⟨fun x y =>
    ((OppRep.zero_iff V).mp z i x).trans ((OppRep.zero_iff V).mp z i y).symm⟩
  exact Module.finrank_zero_of_subsingleton

end Euler

#print axioms homDim_twist
#print axioms tits_positive
end
end ToposProof.Representations
