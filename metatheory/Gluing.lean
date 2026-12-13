import metatheory.Families
import metatheory.Description

/-! Effective descent of solution arrows. Matching is required on the
overlap, expressed using pairs of arrows with the same composite. -/
namespace ToposProof.Family
open Base
universe u v
variable {E : Base.{u,v}} {D F U V W : E.Obj}

def Matching (s : E.Hom V U) (f : E.Hom V F) : Prop :=
  ∀ {T} (a b : E.Hom T V), a ≫ₜ s = b ≫ₜ s → a ≫ₜ f = b ≫ₜ f

theorem pull_matches (s : E.Hom V U) (f : E.Hom U F) : Matching s (s ≫ₜ f) := by
  intro T a b h
  rw [← assoc, h, assoc]

variable [Topos E] (s : E.Hom V U) (f : E.Hom V F)

def graph : E.Pred (E.prod U F) :=
  existsP (equal (E.fst (E.prod U F) V) (E.snd (E.prod U F) V ≫ₜ E.pair s f))

theorem graph_iff (x : E.Hom W U) (y : E.Hom W F) :
    Holds (E.pair x y ≫ₜ graph s f) ↔
      ∃ (T : E.Obj) (e : E.Hom T W) (_ : Epi e) (a : E.Hom T V),
        e ≫ₜ x = a ≫ₜ s ∧ e ≫ₜ y = a ≫ₜ f := by
  rw [graph, exists_pull, hold_exists]
  unfold Locally
  refine exists_congr fun T => exists_congr fun e => exists_congr fun _ =>
    exists_congr fun a => ?_
  rw [← assoc, pair_lift, equal_at, pair_fst, ← assoc, pair_snd, comp_pair, comp_pair]
  constructor
  · intro h
    constructor
    · simpa only [pair_fst] using congrArg (fun z => z ≫ₜ E.fst U F) h
    · simpa only [pair_snd] using congrArg (fun z => z ≫ₜ E.snd U F) h
  · rintro ⟨h,k⟩
    rw [h,k]

theorem graph_contains : Holds (E.pair s f ≫ₜ graph s f) :=
  (graph_iff s f s f).mpr
    ⟨V,E.ident V,fun _ _ h => by simpa only [id_comp] using h,
      E.ident V,rfl,rfl⟩

theorem graph_unique (h : Matching s f)
    (x : E.Hom W U) (y z : E.Hom W F)
    (hy : Holds (E.pair x y ≫ₜ graph s f)) (hz : Holds (E.pair x z ≫ₜ graph s f)) : y = z := by
  obtain ⟨T,e,epi,a,r,t⟩ := (graph_iff s f x y).mp hy
  have h' := Base.pull hz e
  rw [← assoc, comp_pair] at h'
  obtain ⟨T',e',epi',b,r',t'⟩ := (graph_iff s f _ _).mp h'
  apply epi
  apply epi'
  rw [t,t',← assoc]
  exact h _ _ (by rw [assoc, ← r, r'])

theorem glue (epi : Epi s) (h : Matching s f) : ∃ y : E.Hom U F, s ≫ₜ y = f := by
  have total : Holds (existsP (graph s f)) :=
    (hold_exists _).mpr ⟨V,s,epi,f,graph_contains s f⟩
  obtain ⟨y,hy⟩ := describe (graph s f) total (graph_unique s f h)
  have k := Base.pull hy s
  rw [← assoc, comp_pair, comp_id] at k
  exact ⟨y, graph_unique s f h s _ _ k (graph_contains s f)⟩

theorem glue_solution (p : E.Pred (E.prod D F)) (d : E.Hom U D)
    (epi : Epi s) (h : Matching s f) (valid : Valid p (s ≫ₜ d) f) :
    ∃ z : E.Hom U (object p), z ≫ₜ data p = d ∧ s ≫ₜ z ≫ₜ fields p = f ∧
      ∀ w : E.Hom U (object p), w ≫ₜ data p = d → s ≫ₜ w ≫ₜ fields p = f → w = z := by
  obtain ⟨y,hy⟩ := glue s f epi h
  have law := (descent p s epi d y).mp (hy.symm ▸ valid)
  obtain ⟨z,r,t,uniq⟩ := (universal p d y).mp law
  exact ⟨z,r,by rw [t,hy],fun w a b => uniq w a (epi _ _ (b.trans hy.symm))⟩

#print axioms graph_unique
#print axioms glue
#print axioms glue_solution
end ToposProof.Family
