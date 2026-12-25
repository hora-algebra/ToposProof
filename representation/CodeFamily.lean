import representation.Pointwise
import representation.Slices
import representation.FiniteSyntax

/-! Finiteness of the collection of classes over a small family of codes.
A code at stage `i` decodes to a vector space in the topos over `i`, that is
to a vector presheaf on the slice. Restriction of codes agrees with
restriction of the decoded spaces up to isomorphism. -/
namespace ToposProof.Representations
open CategoryTheory Presheaf Base Model
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} {i j : C.Obj}

/-- A linear endomorphism that is idempotent is zero or the identity. -/
def Linear.TrivialIdempotents (A : Linear K C) : Prop :=
  ∀ e : A ⟶ A, e ≫ e = e → (∀ i x, e.app i x = 0) ∨ (∀ i x, e.app i x = x)

/-- The meaning of the formula `primitive` on a slice: idempotents are
tested after restriction along every arrow into the stage. -/
def Primitive (A : Linear K (slice C i)) : Prop :=
  ∀ j (u : C.Hom j i), (A.pull (post u)).TrivialIdempotents

theorem pull_post {j k : C.Obj} (A : Linear K (slice C i)) (u : C.Hom j i) (v : C.Hom k j) :
    Nonempty ((A.pull (post u)).pull (post v) ≅ A.pull (post (C.comp v u))) := by
  let t : Linear.SiteIso ((post v).then (post u)) (post (C.comp v u)) := {
    go := fun _ => ⟨C.id _, (C.id_comp _).trans (C.assoc _ _ _).symm⟩
    back := fun _ => ⟨C.id _, (C.id_comp _).trans (C.assoc _ _ _)⟩
    go_back := fun _ => Subtype.ext (C.id_comp _)
    back_go := fun _ => Subtype.ext (C.id_comp _)
    natural := fun _ => Subtype.ext ((C.comp_id _).trans (C.id_comp _).symm) }
  exact ⟨Linear.pullIso t A⟩

theorem Linear.TrivialIdempotents.of_iso {A B : Linear K C} (d : A ≅ B)
    (h : A.TrivialIdempotents) : B.TrivialIdempotents := by
  intro e he
  have idem : (d.hom ≫ e ≫ d.inv) ≫ (d.hom ≫ e ≫ d.inv) = d.hom ≫ e ≫ d.inv := by
    simp only [Category.assoc, d.inv_hom_id_assoc]
    rw [← Category.assoc e e, he]
  have back : d.inv ≫ (d.hom ≫ e ≫ d.inv) ≫ d.hom = e := by simp
  refine (h _ idem).imp (fun z i x => ?_) (fun o i x => ?_)
  · rw [← back]
    change d.hom.app i ((d.hom ≫ e ≫ d.inv).app i (d.inv.app i x)) = 0
    rw [z, map_zero]
  · rw [← back]
    change d.hom.app i ((d.hom ≫ e ≫ d.inv).app i (d.inv.app i x)) = x
    rw [o]
    exact congrArg (fun f : B ⟶ B => f.app i x) d.inv_hom_id

theorem Primitive.pull {A : Linear K (slice C i)} (h : Primitive A) (u : C.Hom j i) :
    Primitive (A.pull (post u)) := by
  intro k v
  obtain ⟨d⟩ := pull_post A u v
  exact (h k (C.comp v u)).of_iso d.symm

theorem Primitive.of_iso {A B : Linear K (slice C i)} (d : A ≅ B) (h : Primitive A) :
    Primitive B :=
  fun j u => (h j u).of_iso ((Linear.pullFunctor (post u)).mapIso d)

/-- A presheaf of codes together with the spaces they name. -/
structure CodeFamily (K : Type) [Field K] (C : Small.{0}) where
  codes : Presheaf C
  decode : ∀ {i}, codes.obj i → Linear K (slice C i)
  natural : ∀ {i j} (u : C.Hom j i) (c : codes.obj i),
    Nonempty (decode (codes.res u c) ≅ (decode c).pull (post u))

namespace CodeFamily
variable (F : CodeFamily K C)

/-- Every code names a space of finite dimension at every arrow into the stage. -/
def Finite : Prop := ∀ {i} (c : F.codes.obj i) x, Module.Finite K ((F.decode c).space.obj x)

/-- Every vertexwise finite-dimensional space over a stage has a code there. -/
def Complete : Prop := ∀ {i} (A : Linear K (slice C i)),
  (∀ x, Module.Finite K (A.space.obj x)) → ∃ c, Nonempty (F.decode c ≅ A)

/-- The truth value of the assertion that two codes name isomorphic spaces. -/
def sameClass : Map (prod F.codes F.codes) (truthValues C) where
  app p := {
    mem := fun u => Nonempty ((F.decode p.1).pull (post u) ≅ (F.decode p.2).pull (post u))
    down := by
      rintro j k u v ⟨d⟩
      obtain ⟨a⟩ := pull_post (F.decode p.1) u v
      obtain ⟨b⟩ := pull_post (F.decode p.2) u v
      exact ⟨a.symm ≪≫ (Linear.pullFunctor (post v)).mapIso d ≪≫ b⟩ }
  natural u p := by
    apply Sieve.ext
    intro k v
    obtain ⟨a⟩ := F.natural u p.1
    obtain ⟨b⟩ := F.natural u p.2
    obtain ⟨a'⟩ := pull_post (F.decode p.1) u v
    obtain ⟨b'⟩ := pull_post (F.decode p.2) u v
    let a'' := (Linear.pullFunctor (post v)).mapIso a ≪≫ a'
    let b'' := (Linear.pullFunctor (post v)).mapIso b ≪≫ b'
    exact ⟨fun ⟨d⟩ => ⟨a''.symm ≪≫ d ≪≫ b''⟩, fun ⟨d⟩ => ⟨a'' ≪≫ d ≪≫ b''.symm⟩⟩

/-- The truth value of the assertion that a code names a primitive space. -/
def primitiveCode : Map F.codes (truthValues C) where
  app c := {
    mem := fun u => Primitive ((F.decode c).pull (post u))
    down := by
      intro j k u v h
      obtain ⟨a⟩ := pull_post (F.decode c) u v
      exact (h.pull v).of_iso a }
  natural u c := by
    apply Sieve.ext
    intro k v
    obtain ⟨a⟩ := F.natural u c
    obtain ⟨a'⟩ := pull_post (F.decode c) u v
    let d := (Linear.pullFunctor (post v)).mapIso a ≪≫ a'
    exact ⟨fun h => h.of_iso d, fun h => h.of_iso d.symm⟩

abbrev model : Model (category C) := ⟨fun _ => F.codes⟩

def env : F.model.Env FiniteSyntax.codeCtx (category C).one :=
  (F.model.taut []).cons (a := .arr FiniteSyntax.U .prop) (named F.primitiveCode)
  |>.cons (a := FiniteSyntax.op FiniteSyntax.U FiniteSyntax.U .prop) (named₂ F.sameClass)

/-- Internally there are at most `n` classes of primitive codes. -/
def AtMost (n : ℕ) : Prop := Holds (eval (FiniteSyntax.finiteType n) F.env)

end CodeFamily

/-- What the finiteness formula says at a stage `i`: some list of `n` spaces
over `i` whose restrictions to `j` meet every class of primitive
finite-dimensional spaces over `j`, for each arrow from `j` to `i`. -/
def Covers (n : ℕ) (i : C.Obj) (c : Fin n → Linear K (slice C i)) : Prop :=
  ∀ j (u : C.Hom j i) (A : Linear K (slice C j)), (∀ x, Module.Finite K (A.space.obj x)) →
    Primitive A → ∃ k, Nonempty (A ≅ (c k).pull (post u))

end
end ToposProof.Representations
