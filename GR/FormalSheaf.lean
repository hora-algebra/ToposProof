import GR.FormalEqualizer

/-!
# Sheaves for the formal-open topology

A sample is a natural family of values in all formal contexts over
an arbitrary stage. It adds no new values on the formal contexts
themselves. The sheaf condition below quantifies over all covering
cosieves, not just inclusions of smaller opens.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
universe u v
variable {A B C : Stage} {X : Space.{u}} {Y : Space.{v}}

structure FamilyOn (X : Space.{u}) {A : Stage} (S : Truth A) where
  val {B : Stage} (φ : Arrow A B) : S.holds φ → X.obj B
  natural {B C : Stage} (φ : Arrow A B) (h : S.holds φ) (ψ : Arrow B C) :
    X.map ψ (val φ h) = val (ψ.comp φ) (S.stable φ ψ h)

def IsSheaf (X : Space.{u}) : Prop :=
  ∀ {A : Stage} (S : Truth A), Covers S → ∀ F : FamilyOn X S,
    ∃! x : X.obj A, ∀ {B : Stage} (φ : Arrow A B) (h : S.holds φ), X.map φ x = F.val φ h

theorem IsSheaf.separated (h : IsSheaf X) {S : Truth A} (c : Covers S)
    {x y : X.obj A} (e : ∀ {B : Stage} (φ : Arrow A B), S.holds φ → X.map φ x = X.map φ y) :
    x = y :=
  (h S c ⟨fun φ _ => X.map φ y,fun φ _ ψ => (X.composition φ ψ y).symm⟩).unique
    (fun φ a => e φ a) (fun _ _ => rfl)

structure Sample (X : Space.{u}) (A : Stage) where
  val (T : Test) : Arrow A T.alg → X.obj T.alg
  natural (T W : Test) (φ : Arrow A T.alg) (ψ : Arrow T.alg W.alg) :
    X.map ψ (val T φ) = val W (ψ.comp φ)

namespace Sample

@[ext] theorem ext {x y : Sample X A} (h : ∀ T φ, x.val T φ = y.val T φ) : x = y := by
  cases x
  cases y
  congr
  exact funext fun T => funext (h T)

def change (φ : Arrow A B) (x : Sample X A) : Sample X B where
  val T ψ := x.val T (ψ.comp φ)
  natural T W _ η := x.natural T W _ η

end Sample

abbrev sampled (X : Space.{u}) : Space where
  obj := Sample X
  map := Sample.change
  identity _ := rfl
  composition _ _ _ := rfl

def sample (X : Space.{u}) : Morph X (sampled X) where
  app x := ⟨fun _ φ => X.map φ x,fun _ _ φ ψ => (X.composition φ ψ x).symm⟩
  natural φ x := Sample.ext fun _ ψ => X.composition φ ψ x

def exactTest (X : Space.{u}) (T : Test) : X.obj T.alg ≃ (sampled X).obj T.alg where
  toFun := (sample X).app
  invFun x := x.val T (Arrow.id _)
  left_inv := X.identity
  right_inv x := Sample.ext fun W φ => x.natural T W _ φ

def sampledMap (f : Morph X Y) : Morph (sampled X) (sampled Y) where
  app x := {
    val T φ := f.app (x.val T φ)
    natural T W φ ψ := (f.natural ψ _).trans (congrArg f.app (x.natural T W φ ψ)) }
  natural _ _ := rfl

def Gluing (X : Space.{u}) : Prop :=
  ∀ (T : Test) (V : Point T.dom → Domain T.dim)
    (k : ∀ x, (V x).carrier ⊆ T.dom.carrier)
    (_ : ∀ x : Point T.dom, x.val ∈ (V x).carrier)
    (z : ∀ x, X.obj (T.sub (V x)).alg),
    (∀ x y : Point T.dom,
      X.map ((T.sub (V x)).res (V:=meet (V x) (V y)) (fun _ h => h.1)) (z x) =
      X.map ((T.sub (V y)).res (V:=meet (V x) (V y)) (fun _ h => h.2)) (z y)) →
    ∃! t : X.obj T.alg, ∀ x, X.map (T.res (k x)) t = z x

theorem gluing_line : Gluing Line := by
  intro T V k m z eq
  let F : Cover T.dom (Point T.dom) := ⟨V,k,fun x => ⟨x,m x⟩⟩
  have h := effective T.shape F
  obtain ⟨a,ha⟩ := h.glue z eq
  exact ⟨a,ha,fun b hb => h.sep b a (fun x => (hb x).trans (ha x).symm)⟩

theorem Gluing.local_eq (h : Gluing X) (T : Test) {x y : X.obj T.alg}
    (e : ∀ z : Point T.dom, ∃ (V : Domain T.dim) (k : V.carrier ⊆ T.dom.carrier),
      z.val ∈ V.carrier ∧ X.map (T.res k) x = X.map (T.res k) y) : x = y := by
  choose V k m eq using e
  have c (z w : Point T.dom) :
      X.map ((T.sub (V z)).res (V:=meet (V z) (V w)) (fun _ h => h.1)) (X.map (T.res (k z)) y) =
      X.map ((T.sub (V w)).res (V:=meet (V z) (V w)) (fun _ h => h.2)) (X.map (T.res (k w)) y) := by
    erw [← X.composition,← X.composition,Test.res_comp,Test.res_comp]
  exact (h T V k m _ c).unique eq (fun _ => rfl)

end GR.Synthetic.Formal
