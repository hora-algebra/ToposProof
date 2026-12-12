import GR.BlockUniversal

/-!
# Formal open sets

Thicken an arbitrary smooth real open by any finite sequence of
first-order blocks. All smooth stage arrows between the resulting
objects are admitted. Ordinary opens, iterated duals and the simultaneous
first-order fans all belong to this site.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
variable {I : Type} [Fintype I] {U V W : Domain I} {A B C : Stage}

abbrev Shape := List Block

def prolong : Shape → Stage → Stage
  | [],A => A
  | E :: s,A => E.extend (prolong s A)

def prolongMap : (s : Shape) → Arrow A B → Arrow (prolong s A) (prolong s B)
  | [],φ => φ
  | E :: s,φ => E.map (prolongMap s φ)

theorem prolong_id (s : Shape) (A : Stage) :
    prolongMap s (Arrow.id A) = Arrow.id (prolong s A) := by
  induction s with
  | nil => rfl
  | cons E s ih => rw [prolongMap,ih,Block.map_id]; rfl

theorem prolong_comp (s : Shape) (φ : Arrow A B) (ψ : Arrow B C) :
    prolongMap s (ψ.comp φ) = (prolongMap s ψ).comp (prolongMap s φ) := by
  induction s with
  | nil => rfl
  | cons E s ih => simp only [prolongMap,ih,Block.map_comp]; rfl

def embed (A : Stage) : (s : Shape) → Arrow A (prolong s A)
  | [] => Arrow.id A
  | E :: s => (E.includeConst _).comp (embed A s)

def project (A : Stage) : (s : Shape) → Arrow (prolong s A) A
  | [] => Arrow.id A
  | E :: s => (project A s).comp (E.base _)

theorem retract (A : Stage) (s : Shape) (x : A.ring) :
    (project A s).hom ((embed A s).hom x) = x := by
  induction s with
  | nil => rfl
  | cons E s ih =>
    change (project A s).hom ((E.base _).hom ((E.includeConst _).hom ((embed A s).hom x))) = _
    rw [E.base_const,ih]

theorem embed_map (s : Shape) (φ : Arrow A B) (x : A.ring) :
    (prolongMap s φ).hom ((embed A s).hom x) = (embed B s).hom (φ.hom x) := by
  induction s with
  | nil => rfl
  | cons E s ih =>
    change (E.map (prolongMap s φ)).hom ((E.includeConst _).hom ((embed A s).hom x)) = _
    rw [E.map_const,ih]
    rfl

theorem project_map (s : Shape) (φ : Arrow A B) (x : (prolong s A).ring) :
    (project B s).hom ((prolongMap s φ).hom x) = φ.hom ((project A s).hom x) := by
  induction s with
  | nil => rfl
  | cons E s ih =>
    change (project B s).hom ((E.base _).hom ((E.map (prolongMap s φ)).hom x)) = _
    erw [E.base_map,ih]
    rfl

theorem reduction (s : Shape) (p : (prolong s A).ring →+* ℝ)
    (hp : p ∈ (prolong s A).faces) : ∃ q ∈ A.faces, p = q.comp (project A s).hom := by
  induction s with
  | nil => exact ⟨p,hp,rfl⟩
  | cons E s ih =>
    obtain ⟨q,hq,rfl⟩ := E.reductions (prolong s A) p hp
    obtain ⟨r,hr,rfl⟩ := ih q hq
    exact ⟨r,hr,rfl⟩

def subArrow (h : V.carrier ⊆ U.carrier) : Arrow (chartStage U) (chartStage V) :=
  classify (U:=U) (x:=coord V) (by
    intro p hp
    obtain ⟨x,rfl⟩ := hp
    exact h x.property)

theorem sub_apply (h : V.carrier ⊆ U.carrier) (f : Fn U) :
    (subArrow h).hom f = restr h f := by
  apply GR.Smooth.ext
  intro x
  exact ((chartStage V).reduce (x:=coord V) (U:=U)
    (by intro p hp; obtain ⟨z,rfl⟩ := hp; exact h z.property) (eval x) ⟨x,rfl⟩ f).trans
    (restr_apply h f x).symm

theorem sub_coord (h : V.carrier ⊆ U.carrier) (i : I) :
    (subArrow h).hom (coord U i) = coord V i := by
  rw [sub_apply]
  exact GR.Smooth.ext fun x => restr_apply h _ x

theorem sub_id (U : Domain I) : subArrow (U:=U) (V:=U) Set.Subset.rfl = Arrow.id (chartStage U) :=
  (represent U _).injective (Subtype.ext (funext (sub_coord _)))

theorem sub_comp (h : V.carrier ⊆ U.carrier) (k : W.carrier ⊆ V.carrier) :
    (subArrow k).comp (subArrow h) = subArrow (k.trans h) := by
  apply (represent U _).injective
  apply Subtype.ext
  funext i
  change (subArrow k).hom ((subArrow h).hom (coord U i)) = (subArrow (k.trans h)).hom (coord U i)
  rw [sub_coord,sub_coord,sub_coord]

abbrev stage (s : Shape) (U : Domain I) := prolong s (chartStage U)

def cut (s : Shape) (h : V.carrier ⊆ U.carrier) : Arrow (stage s U) (stage s V) :=
  prolongMap s (subArrow h)

theorem cut_id (s : Shape) (U : Domain I) : cut (U:=U) (V:=U) s Set.Subset.rfl = Arrow.id _ :=
  (congrArg (prolongMap s) (sub_id U)).trans (prolong_id _ _)

theorem cut_comp (s : Shape) (h : V.carrier ⊆ U.carrier) (k : W.carrier ⊆ V.carrier) :
    (cut s k).comp (cut s h) = cut s (k.trans h) :=
  (prolong_comp s _ _).symm.trans (congrArg (prolongMap s) (sub_comp h k))

def value (s : Shape) (x : Point U) : (stage s U).ring →+* ℝ :=
  (eval x).comp (project (chartStage U) s).hom

theorem value_face (s : Shape) (x : Point U) : value s x ∈ (stage s U).faces :=
  (project (chartStage U) s).faces (eval x) ⟨x,rfl⟩

theorem faces (s : Shape) (U : Domain I) (p : (stage s U).ring →+* ℝ)
    (hp : p ∈ (stage s U).faces) : ∃ x : Point U, p = value s x := by
  obtain ⟨q,hq,rfl⟩ := reduction (A:=chartStage U) s p hp
  obtain ⟨x,rfl⟩ := hq
  exact ⟨x,rfl⟩

theorem cut_value (s : Shape) (h : V.carrier ⊆ U.carrier) (x : Point V) (a : (stage s U).ring) :
    value s x ((cut s h).hom a) = value s (U:=U) ⟨x.val,h x.property⟩ a := by
  change eval x ((project _ s).hom ((prolongMap s (subArrow h)).hom a)) = _
  rw [project_map,sub_apply,restr_apply]
  rfl

end GR.Synthetic.Formal
