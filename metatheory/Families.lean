import metatheory.Semantics

/-! Comprehension with prescribed data. An open formula in two variables
(data, fields) presents an object over the data. Its generalized elements
over a given map are the fields satisfying the formula in that context.
Everything below is constructive, including the unique factorization. -/
namespace ToposProof.Family
open Base Model
universe u v
variable {E : Base.{u,v}} {D F U V W : E.Obj}

section
variable (p : E.Pred (E.prod D F))

abbrev object := support p

def data : E.Hom (object p) D := subobject p ≫ₜ E.fst D F

def fields : E.Hom (object p) F := subobject p ≫ₜ E.snd D F

def Valid (d : E.Hom U D) (f : E.Hom U F) := Holds (E.pair d f ≫ₜ p)

theorem valid_iff (d : E.Hom U D) (f : E.Hom U F) :
    Valid p d f ↔ ∃ z : E.Hom U (object p), z ≫ₜ data p = d ∧ z ≫ₜ fields p = f := by
  rw [Valid, sub_spec p]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨z, ?_, ?_⟩
    · rw [data, ← assoc, h, pair_fst]
    · rw [fields, ← assoc, h, pair_snd]
  · rintro ⟨z, rfl, rfl⟩
    exact ⟨z, by rw [data, fields, ← assoc, ← assoc, pair_eta]⟩

theorem ext {z w : E.Hom U (object p)} (d : z ≫ₜ data p = w ≫ₜ data p)
    (f : z ≫ₜ fields p = w ≫ₜ fields p) : z = w := by
  apply sub_mono p
  apply prod_ext
  · rw [assoc, assoc]
    exact d
  · rw [assoc, assoc]
    exact f

theorem universal (d : E.Hom U D) (f : E.Hom U F) :
    Valid p d f ↔ ∃ z : E.Hom U (object p), z ≫ₜ data p = d ∧ z ≫ₜ fields p = f ∧
      ∀ w : E.Hom U (object p), w ≫ₜ data p = d → w ≫ₜ fields p = f → w = z := by
  rw [valid_iff]
  exact ⟨fun ⟨z,a,b⟩ => ⟨z,a,b,fun _ h k => ext p (h.trans a.symm) (k.trans b.symm)⟩,
    fun ⟨z,a,b,_⟩ => ⟨z,a,b⟩⟩

theorem generic : Valid p (data p) (fields p) :=
  (valid_iff p _ _).mpr ⟨E.ident _, E.id_comp _, E.id_comp _⟩

theorem restrict (s : E.Hom V U) {d : E.Hom U D} {f : E.Hom U F}
    (h : Valid p d f) : Valid p (s ≫ₜ d) (s ≫ₜ f) := by
  have k := Base.pull h s
  rwa [← assoc, comp_pair] at k

theorem descent (s : E.Hom V U) (e : Epi s) (d : E.Hom U D) (f : E.Hom U F) :
    Valid p (s ≫ₜ d) (s ≫ₜ f) ↔ Valid p d f := by
  refine ⟨fun h => e _ _ ?_, restrict p s⟩
  rw [← assoc, comp_pair, comp_true]
  exact h

def Over (d : E.Hom U D) := {z : E.Hom U (object p) // z ≫ₜ data p = d}

def Solutions (d : E.Hom U D) := {f : E.Hom U F // Valid p d f}

variable {d : E.Hom U D}

def read (z : Over p d) : Solutions p d :=
  ⟨z.val ≫ₜ fields p, (valid_iff p _ _).mpr ⟨z.val, z.property, rfl⟩⟩

theorem read_unique (f : Solutions p d) :
    ∃ z : Over p d, read p z = f ∧ ∀ w : Over p d, read p w = f → w = z := by
  obtain ⟨z,a,b,h⟩ := (universal p _ _).mp f.property
  exact ⟨⟨z,a⟩, Subtype.ext b, fun w hw =>
    Subtype.ext (h w.val w.property (congrArg Subtype.val hw))⟩

def change (s : E.Hom V U) (z : Over p d) : Over p (s ≫ₜ d) :=
  ⟨s ≫ₜ z.val, by rw [assoc, z.property]⟩

def reparametrize (s : E.Hom V U) (f : Solutions p d) : Solutions p (s ≫ₜ d) :=
  ⟨s ≫ₜ f.val, restrict p s f.property⟩

theorem natural (s : E.Hom V U) (z : Over p d) :
    read p (change p s z) = reparametrize p s (read p z) :=
  Subtype.ext (E.assoc _ _ _)

theorem change_id (z : Over p d) : (change p (E.ident _) z).val = z.val :=
  E.id_comp _

theorem change_comp (s : E.Hom V U) (t : E.Hom W V) (z : Over p d) :
    (change p (t ≫ₜ s) z).val = (change p t (change p s z)).val :=
  E.assoc _ _ _
end

section
variable [Topos E] {M : Model E} {a b : Ty} {g : Ctx}
  (ρ : M.Env g E.one) (p : Tm (b :: a :: g) .prop)

def assign (d : E.Hom U (M.obj a)) (f : E.Hom U (M.obj b)) : M.Env (b :: a :: g) U :=
  ((ρ.pull (E.bang U)).cons d).cons f

omit [Topos E] in
theorem assign_pull (d : E.Hom U (M.obj a)) (f : E.Hom U (M.obj b)) (s : E.Hom V U) :
    (assign ρ d f).pull s = assign ρ (s ≫ₜ d) (s ≫ₜ f) := by
  apply Env.ext
  intro t i
  cases i with
  | z => rfl
  | s i =>
    cases i with
    | z => rfl
    | s i =>
      change s ≫ₜ E.bang U ≫ₜ ρ.get i = E.bang V ≫ₜ ρ.get i
      rw [← assoc, comp_bang]

def interpret : E.Pred (E.prod (M.obj a) (M.obj b)) :=
  eval p (assign ρ (E.fst _ _) (E.snd _ _))

theorem application (d : E.Hom U (M.obj a)) (f : E.Hom U (M.obj b)) :
    E.pair d f ≫ₜ interpret ρ p = eval p (assign ρ d f) := by
  rw [interpret, reindex, assign_pull, pair_fst, pair_snd]

theorem represents (d : E.Hom U (M.obj a)) (f : E.Hom U (M.obj b)) :
    Holds (eval p (assign ρ d f)) ↔
      ∃ z : E.Hom U (object (interpret ρ p)),
        z ≫ₜ data (interpret ρ p) = d ∧ z ≫ₜ fields (interpret ρ p) = f ∧
        ∀ w : E.Hom U (object (interpret ρ p)),
          w ≫ₜ data (interpret ρ p) = d → w ≫ₜ fields (interpret ρ p) = f → w = z := by
  rw [← application]
  exact universal _ _ _

theorem substitute (d : E.Hom U (M.obj a)) (f : E.Hom U (M.obj b)) (s : E.Hom V U) :
    s ≫ₜ eval p (assign ρ d f) = eval p (assign ρ (s ≫ₜ d) (s ≫ₜ f)) := by
  rw [reindex, assign_pull]
end

#print axioms universal
#print axioms read_unique
#print axioms natural
#print axioms descent
#print axioms represents
#print axioms substitute
end ToposProof.Family
