import representation.Standard
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! First extensions of quiver diagrams, computed by a two-term complex.

A family of linear maps `h i : V i → W i` has a defect on each edge, and the
defect vanishes exactly when `h` is a morphism. The families of edge maps modulo
defects classify the extensions of `V` by `W`. The complex stops after one step,
so vanishing passes to subobjects of `V` and quotients of `W`, and the difference
of the dimensions of its kernel and cokernel depends on dimensions alone. -/
namespace ToposProof.Representations
open CategoryTheory CategoryTheory.Limits
open Parallel (VertexFinite)
noncomputable section
variable {K Q : Type} [Field K] [Quiver.{0} Q]

/-- The edges of a quiver, with their ends. -/
abbrev Arrows (Q : Type) [Quiver.{0} Q] := Σ i j : Q, i ⟶ j

abbrev Cochain (V W : OppRep K Q) := ∀ i, V.V i →ₗ[K] W.V i
abbrev Cocycle (V W : OppRep K Q) := ∀ e : Arrows Q, V.V e.2.1 →ₗ[K] W.V e.1

/-- The defect of naturality of a family of linear maps. -/
def coboundary (V W : OppRep K Q) : Cochain V W →ₗ[K] Cocycle V W where
  toFun h e := (W.arrow e.2.2).comp (h e.2.1) - (h e.1).comp (V.arrow e.2.2)
  map_add' g h := by
    funext e
    ext x
    simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    abel
  map_smul' c h := by
    funext e
    ext x
    simp [smul_sub]

variable {V W V' W' A B : OppRep K Q}

theorem coboundary_apply (h : Cochain V W) {i j : Q} (a : i ⟶ j) (x : V.V j) :
    coboundary V W h ⟨i, j, a⟩ x = W.arrow a (h j x) - h i (V.arrow a x) := rfl

theorem coboundary_eq_zero (h : Cochain V W) : coboundary V W h = 0 ↔
    ∀ {i j : Q} (a : i ⟶ j) (x : V.V j), h i (V.arrow a x) = W.arrow a (h j x) := by
  constructor
  · intro e i j a x
    exact (sub_eq_zero.mp (LinearMap.congr_fun (congrFun e ⟨i, j, a⟩) x)).symm
  · intro e
    funext ⟨i, j, a⟩
    exact LinearMap.ext fun x => sub_eq_zero.mpr (e a x).symm

/-- The kernel of the coboundary consists of the morphisms. -/
def kernelHom (V W : OppRep K Q) : LinearMap.ker (coboundary V W) ≃ (V ⟶ W) where
  toFun h := ⟨h.val, (coboundary_eq_zero h.val).mp h.property⟩
  invFun f := ⟨f.app, (coboundary_eq_zero f.app).mpr f.commute⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Cocycles modulo coboundaries. -/
abbrev Ext (V W : OppRep K Q) := Cocycle V W ⧸ LinearMap.range (coboundary V W)

/-- Every cocycle is a coboundary. -/
def NoExt (V W : OppRep K Q) : Prop := Function.Surjective (coboundary V W)

/-- A diagram without self-extensions. -/
def Rigid (V : OppRep K Q) : Prop := NoExt V V

theorem noExt_iff : NoExt V W ↔ ∀ c : Cocycle V W, ∃ h : Cochain V W,
    ∀ {i j : Q} (a : i ⟶ j) (x : V.V j),
      W.arrow a (h j x) - h i (V.arrow a x) = c ⟨i, j, a⟩ x := by
  constructor
  · intro n c
    obtain ⟨h, e⟩ := n c
    exact ⟨h, fun a x => LinearMap.congr_fun (congrFun e ⟨_, _, a⟩) x⟩
  · intro n c
    obtain ⟨h, e⟩ := n c
    exact ⟨h, funext fun ⟨_, _, a⟩ => LinearMap.ext fun x => e a x⟩

theorem noExt_iff_subsingleton : NoExt V W ↔ Subsingleton (Ext V W) := by
  rw [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
  rfl

-- A cocycle on a subobject extends vertex by vertex.
theorem NoExt.of_mono (n : NoExt V W) (f : V' ⟶ V) (inj : ∀ i, Function.Injective (f.app i)) :
    NoExt V' W := by
  rw [noExt_iff] at n ⊢
  intro c
  choose l hl using fun i => (f.app i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inj i))
  obtain ⟨h, e⟩ := n fun e => (c e).comp (l e.2.1)
  refine ⟨fun i => (h i).comp (f.app i), fun {i j} a x => ?_⟩
  have k := e a (f.app j x)
  rw [← f.commute] at k
  exact k.trans (congrArg (c ⟨i, j, a⟩) (LinearMap.congr_fun (hl j) x))

-- A cocycle with values in a quotient lifts vertex by vertex.
theorem NoExt.of_epi (n : NoExt V W) (g : W ⟶ W') (sur : ∀ i, Function.Surjective (g.app i)) :
    NoExt V W' := by
  rw [noExt_iff] at n ⊢
  intro c
  choose s hs using fun i => (g.app i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (sur i))
  obtain ⟨h, e⟩ := n fun e => (s e.1).comp (c e)
  refine ⟨fun i => (g.app i).comp (h i), fun {i j} a x => ?_⟩
  have k := congrArg (g.app i) (e a x)
  rw [map_sub, g.commute] at k
  exact k.trans (LinearMap.congr_fun (hs i) (c ⟨i, j, a⟩ x))

theorem NoExt.retract_left (n : NoExt V W) (i : V' ⟶ V) (r : V ⟶ V') (e : i ≫ r = 𝟙 V') :
    NoExt V' W :=
  n.of_mono i fun k => Function.LeftInverse.injective (g := r.app k) (OppRep.Hom.at_eq e k)

theorem NoExt.retract_right (n : NoExt V W) (i : W' ⟶ W) (r : W ⟶ W') (e : i ≫ r = 𝟙 W') :
    NoExt V W' :=
  n.of_epi r fun k => Function.RightInverse.surjective (g := i.app k) (OppRep.Hom.at_eq e k)

theorem noExt_iso (d : V ≅ V') (t : W ≅ W') : NoExt V W ↔ NoExt V' W' :=
  ⟨fun n => (n.retract_left d.inv d.hom d.inv_hom_id).retract_right t.inv t.hom t.inv_hom_id,
    fun n => (n.retract_left d.hom d.inv d.hom_inv_id).retract_right t.hom t.inv t.hom_inv_id⟩

theorem rigid_iso (d : V ≅ V') : Rigid V ↔ Rigid V' := noExt_iso d d

theorem noExt_direct_left : NoExt (OppRep.direct A B) W ↔ NoExt A W ∧ NoExt B W := by
  constructor
  · intro n
    exact ⟨n.of_mono (OppRep.bicone A B).inl fun _ => LinearMap.inl_injective,
      n.of_mono (OppRep.bicone A B).inr fun _ => LinearMap.inr_injective⟩
  · simp only [noExt_iff]
    rintro ⟨m, n⟩ c
    obtain ⟨g, hg⟩ := m fun e => (c e).comp (LinearMap.inl K _ _)
    obtain ⟨h, hh⟩ := n fun e => (c e).comp (LinearMap.inr K _ _)
    refine ⟨fun i => (g i).coprod (h i), fun {i j} a x => ?_⟩
    have sum : ((x.1, 0) : A.V j × B.V j) + (0, x.2) = x :=
      Prod.ext (add_zero _) (zero_add _)
    refine Eq.trans ?_ ((congrArg₂ (· + ·) (hg a x.1) (hh a x.2)).trans
      ((map_add (c ⟨i, j, a⟩) _ _).symm.trans (congrArg (c ⟨i, j, a⟩) sum)))
    change W.arrow a (g j x.1 + h j x.2) - (g i (A.arrow a x.1) + h i (B.arrow a x.2)) = _
    rw [map_add]
    abel

theorem noExt_direct_right : NoExt V (OppRep.direct A B) ↔ NoExt V A ∧ NoExt V B := by
  constructor
  · intro n
    exact ⟨n.of_epi (OppRep.bicone A B).fst fun _ => LinearMap.fst_surjective,
      n.of_epi (OppRep.bicone A B).snd fun _ => LinearMap.snd_surjective⟩
  · simp only [noExt_iff]
    rintro ⟨m, n⟩ c
    obtain ⟨g, hg⟩ := m fun e => (LinearMap.fst K _ _).comp (c e)
    obtain ⟨h, hh⟩ := n fun e => (LinearMap.snd K _ _).comp (c e)
    exact ⟨fun i => (g i).prod (h i), fun a x => Prod.ext (hg a x) (hh a x)⟩

theorem noExt_biprod_left : NoExt (A ⊞ B) W ↔ NoExt A W ∧ NoExt B W :=
  (noExt_iso (OppRep.directIso A B) (Iso.refl W)).symm.trans noExt_direct_left

theorem noExt_biprod_right : NoExt V (A ⊞ B) ↔ NoExt V A ∧ NoExt V B :=
  (noExt_iso (Iso.refl V) (OppRep.directIso A B)).symm.trans noExt_direct_right

/-- Exactness at every vertex of `0 → W → E → V → 0`. -/
structure ShortExact {W E V : OppRep K Q} (ι : W ⟶ E) (p : E ⟶ V) : Prop where
  injective : ∀ i, Function.Injective (ι.app i)
  surjective : ∀ i, Function.Surjective (p.app i)
  exact : ∀ i, LinearMap.range (ι.app i) = LinearMap.ker (p.app i)

/-- The extension of `V` by `W` with a prescribed cocycle. -/
def Cocycle.twist (c : Cocycle V W) : OppRep K Q where
  V i := W.V i × V.V i
  arrow {i j} a := ((W.arrow a).coprod (c ⟨i, j, a⟩)).prod ((V.arrow a).comp (LinearMap.snd K _ _))

export Cocycle (twist)

def twistIn (c : Cocycle V W) : W ⟶ twist c :=
  ⟨fun _ => LinearMap.inl K _ _, fun {i j} a x => Prod.ext
    (((congrArg (W.arrow a x + ·) (map_zero (c ⟨i, j, a⟩))).trans (add_zero _)).symm)
    (map_zero (V.arrow a)).symm⟩

def twistOut (c : Cocycle V W) : twist c ⟶ V :=
  ⟨fun _ => LinearMap.snd K _ _, fun _ _ => rfl⟩

theorem twist_exact (c : Cocycle V W) : ShortExact (twistIn c) (twistOut c) where
  injective _ := LinearMap.inl_injective
  surjective _ := LinearMap.snd_surjective
  exact _ := LinearMap.range_inl K _ _

theorem twist_splits (c : Cocycle V W) :
    (∃ s : V ⟶ twist c, s ≫ twistOut c = 𝟙 V) ↔ c ∈ LinearMap.range (coboundary V W) := by
  constructor
  · rintro ⟨s, e⟩
    refine ⟨fun i => -((LinearMap.fst K _ _).comp (s.app i)), funext fun ⟨i, j, a⟩ =>
      LinearMap.ext fun x => ?_⟩
    have k : (s.app i (V.arrow a x)).1 = W.arrow a (s.app j x).1 + c ⟨i, j, a⟩ (s.app j x).2 :=
      congrArg Prod.fst (s.commute a x)
    have two : (s.app j x).2 = x := OppRep.Hom.at_eq e j x
    rw [two] at k
    change W.arrow a (-(s.app j x).1) - -(s.app i (V.arrow a x)).1 = _
    rw [k, map_neg]
    abel
  · rintro ⟨h, rfl⟩
    refine ⟨⟨fun i => (-(h i)).prod LinearMap.id, fun {i j} a x => Prod.ext ?_ rfl⟩, rfl⟩
    change -(h i (V.arrow a x)) =
      W.arrow a (-(h j x)) + (W.arrow a (h j x) - h i (V.arrow a x))
    rw [map_neg]
    abel

theorem NoExt.section (n : NoExt V W) {E : OppRep K Q} {ι : W ⟶ E} {p : E ⟶ V}
    (x : ShortExact ι p) : ∃ s : V ⟶ E, s ≫ p = 𝟙 V := by
  choose l hl using fun i => (ι.app i).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (x.injective i))
  choose t ht using fun i => (p.app i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (x.surjective i))
  have pt (i) (v : V.V i) : p.app i (t i v) = v := LinearMap.congr_fun (ht i) v
  have pι (i) (w : W.V i) : p.app i (ι.app i w) = 0 := by
    have m : ι.app i w ∈ LinearMap.range (ι.app i) := ⟨w, rfl⟩
    rwa [x.exact] at m
  have back (i) (y : E.V i) (z : p.app i y = 0) : ι.app i (l i y) = y := by
    have m : y ∈ LinearMap.ker (p.app i) := z
    rw [← x.exact] at m
    obtain ⟨w, rfl⟩ := m
    exact congrArg (ι.app i) (LinearMap.congr_fun (hl i) w)
  obtain ⟨h, e⟩ := noExt_iff.mp n fun e =>
    (l e.1).comp ((E.arrow e.2.2).comp (t e.2.1) - (t e.1).comp (V.arrow e.2.2))
  refine ⟨⟨fun i => t i - (ι.app i).comp (h i), fun {i j} a v => ?_⟩,
    OppRep.Hom.ext fun i v => ?_⟩
  · have k := congrArg (ι.app i) (e a v)
    have b := back i (E.arrow a (t j v) - t i (V.arrow a v)) (by
      rw [map_sub, p.commute, pt, pt, sub_self])
    have k' := k.trans b
    rw [map_sub, ι.commute] at k'
    change t i (V.arrow a v) - ι.app i (h i (V.arrow a v)) =
      E.arrow a (t j v - ι.app j (h j v))
    rw [map_sub, sub_eq_sub_iff_add_eq_add]
    have k'' := sub_eq_sub_iff_add_eq_add.mp k'
    rw [add_comm, ← k'', add_comm]
  · change p.app i (t i v - ι.app i (h i v)) = v
    rw [map_sub, pt, pι, sub_zero]

/-- The coboundary is onto exactly when every vertexwise short exact sequence
`0 → W → E → V → 0` has a global section. -/
theorem noExt_iff_splits : NoExt V W ↔
    ∀ (E : OppRep K Q) (ι : W ⟶ E) (p : E ⟶ V), ShortExact ι p → ∃ s : V ⟶ E, s ≫ p = 𝟙 V :=
  ⟨fun n _ _ _ x => n.section x,
    fun h c => (twist_splits c).mp (h _ _ _ (twist_exact c))⟩

section Euler
variable [Fintype Q] [Fintype (Arrows Q)]

/-- The Euler form: `dim Hom(V,W) - dim Ext(V,W)` depends only on dimensions. -/
theorem euler_form (hV : VertexFinite V) (hW : VertexFinite W) :
    Module.finrank K (LinearMap.ker (coboundary V W)) +
        ∑ e : Arrows Q, Module.finrank K (V.V e.2.1) * Module.finrank K (W.V e.1) =
      Module.finrank K (Ext V W) +
        ∑ i : Q, Module.finrank K (V.V i) * Module.finrank K (W.V i) := by
  have fV : ∀ i, Module.Finite K (V.V i) := hV
  have fW : ∀ i, Module.Finite K (W.V i) := hW
  have h := (coboundary V W).finrank_range_add_finrank_ker
  have k : Module.finrank K (Ext V W) + _ = _ :=
    (LinearMap.range (coboundary V W)).finrank_quotient_add_finrank
  simp only [Module.finrank_pi_fintype, Module.finrank_linearMap] at h k
  omega

omit [Fintype Q] in
theorem noExt_iff_finrank (hV : VertexFinite V) (hW : VertexFinite W) :
    NoExt V W ↔ Module.finrank K (Ext V W) = 0 := by
  have fV : ∀ i, Module.Finite K (V.V i) := hV
  have fW : ∀ i, Module.Finite K (W.V i) := hW
  rw [noExt_iff_subsingleton, Module.finrank_zero_iff]

end Euler

#print axioms noExt_iff_splits
#print axioms euler_form
end
end ToposProof.Representations
