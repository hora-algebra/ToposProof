import comparison.Derivative
import gravity.Local
import GR.SheafConnection
import GR.ScalarDescent

/-! The existential clause over an ordinary chart. An arbitrary sheaf-valued
witness may be chosen on an open neighbourhood of each ordinary point. -/
namespace ToposProof.Gravity.Chart
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Four Base Model
noncomputable section
variable {U V W : Domain K} {Y : Sheaf}

def genericSection (U : Domain K) : (Region U).space.obj (basic U).alg :=
  (sample (openSpace U)).app (genericPoint U)

theorem generic_ext {f g : Hom (Region U) Y}
    (e : f.app (genericSection U) = g.app (genericSection U)) : f = g := by
  apply formal_ext Y.sheaf
  intro T z
  obtain ⟨x,rfl⟩ := (exactTest (openSpace U) T).surjective z
  change f.app ((sample (openSpace U)).app x) = g.app ((sample (openSpace U)).app x)
  rw [← reindex_generic x, ← (sample _).natural, ← f.natural, ← g.natural]
  exact congrArg (Y.space.map _) e

theorem generic_onto (y : Y.space.obj (basic U).alg) :
    ∃ f : Hom (Region U) Y, f.app (genericSection U) = y := by
  let g := (sections U Y.space).symm y
  let h := sampledMap g
  refine ⟨(sampleIso Y.sheaf).inv.comp h, ?_⟩
  have e : h.app (genericSection U) = (sample Y.space).app y := by
    apply (exactTest Y.space (basic U)).symm.injective
    exact ((sections U Y.space).apply_symm_apply y).trans
      ((exactTest Y.space (basic U)).symm_apply_apply y).symm
  change ((sampleIso Y.sheaf).component _).symm (h.app (genericSection U)) = y
  rw [e]
  exact ((sampleIso Y.sheaf).component _).symm_apply_apply y

def restrict (sub : V.carrier ⊆ U.carrier) : Hom (Region V) (Region U) :=
  sampledMap (includeOpen sub)

theorem restrict_comp (i : V.carrier ⊆ U.carrier) (k : W.carrier ⊆ V.carrier) :
    (restrict i).comp (restrict k) = restrict (U := U) (V := W) (k.trans i) := rfl

theorem generic_map (i : V.carrier ⊆ U.carrier) :
    (Region U).space.map ((basic U).res i) (genericSection U) =
      (restrict i).app (genericSection V) := by
  unfold genericSection restrict
  refine ((sample (openSpace U)).natural ((basic U).res i) (genericPoint U)).trans ?_
  have e : (openSpace U).map ((basic U).res i) (genericPoint U) =
      (includeOpen i).app (genericPoint V) := by
    apply Subtype.ext
    funext k
    exact sub_coord i k
  refine (congrArg (sample (openSpace U)).app e).trans ?_
  apply Sample.ext
  intro T φ
  exact (includeOpen i).natural φ (genericPoint V)

theorem holds_generic (p : E.Pred (Region U)) :
    Holds p ↔ Forces p (genericSection U) := by
  rw [forces_top]
  exact ⟨fun h => congrArg (fun f : E.Pred (Region U) => f.app (genericSection U)) h,
    fun h => generic_ext (Y := E.Ω) (f := p) (g := E.trueAt _) h⟩

theorem local_witness (q : E.Pred (pairSheaf (Region U) Y)) :
    Holds (existsP (E := E) (X := Region U) (A := Y) q) ↔
      ∀ x : Point U, ∃ (V : Domain K) (i : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
        ∃ f : Hom (Region V) Y, Holds (E.comp (E.pair (restrict i) f) q) := by
  rw [holds_generic, forces_exists, covering_iff (basic U)]
  constructor
  · intro h x
    obtain ⟨V,i,hx,y,hy⟩ := h x
    obtain ⟨f,rfl⟩ := generic_onto (Y := Y) (U := V) y
    refine ⟨V,i,hx,f, (holds_generic _).mpr ?_⟩
    change Forces q ((Region U).space.map ((basic U).res i) (genericSection U),
      f.app (genericSection V)) at hy
    rw [generic_map] at hy
    exact hy
  · intro h x
    obtain ⟨V,i,hx,f,hf⟩ := h x
    refine ⟨V,i,hx,f.app (genericSection V), ?_⟩
    change Forces q ((Region U).space.map ((basic U).res i) (genericSection U),
      f.app (genericSection V))
    rw [generic_map]
    exact (holds_generic _).mp hf

theorem local_holds (p : E.Pred (Region U)) :
    Holds p ↔ ∀ x : Point U, ∃ (V : Domain K) (i : V.carrier ⊆ U.carrier),
      x.val ∈ V.carrier ∧ Holds (E.comp (restrict i) p) := by
  constructor
  · exact fun h x => ⟨U, Set.Subset.rfl, x.property, pull h _⟩
  · intro h
    apply (holds_generic _).mpr
    apply closed p
    apply (covering_iff (basic U) _).mpr
    intro x
    obtain ⟨V,i,hx,hp⟩ := h x
    refine ⟨V,i,hx, ?_⟩
    change Forces p ((Region U).space.map ((basic U).res i) (genericSection U))
    rw [generic_map]
    exact (holds_generic _).mp hp

theorem local_exists {a : Ty} {g : Ctx} {p : Form (a :: g)}
    {ρ : (Koszul.model I).Env g (Region U)} :
    Holds (eval (.bind .ex p) ρ) ↔
      ∀ x : Point U, ∃ (V : Domain K) (i : V.carrier ⊆ U.carrier), x.val ∈ V.carrier ∧
        ∃ f : Hom (Region V) ((Koszul.model I).obj a),
          Holds (eval p ((ρ.pull (restrict i)).cons f)) := by
  change Holds (existsP (E := E) (X := Region U) (A := (Koszul.model I).obj a)
    (eval p (ρ.up a))) ↔ _
  rw [local_witness]
  refine forall_congr' fun _ => exists_congr fun _ => exists_congr fun i =>
    and_congr Iff.rfl (exists_congr fun f => ?_)
  exact iff_of_eq (congrArg Holds (eval_pair p ρ (restrict i) f))

#print axioms local_witness
#print axioms local_holds
#print axioms local_exists
end
end ToposProof.Gravity.Chart
