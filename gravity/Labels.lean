import gravity.Koszul
import gravity.Local
import GR.Sheafification

/-! Constant labels and sections of powers in the smooth topos.
A section of the label sheaf is only locally represented by a single label.
Evaluation at all constant labels still determines an entire internal family. -/
namespace ToposProof.Gravity.Labels
open GR.Synthetic GR.Synthetic.Formal
noncomputable section

variable {K : Type} {A B : Stage} {Y : Sheaf}

def raw (K : Type) : Space.{1} where
  obj _ := ULift.{1} K
  map _ x := x
  identity _ := rfl
  composition _ _ _ := rfl

abbrev index (K : Type) : Sheaf := ⟨complete (raw K), complete_sheaf _⟩

def label (A : Stage) (i : K) : (index K).space.obj A :=
  (unitMap (raw K)).app (ULift.up i)

theorem label_map (φ : Arrow A B) (i : K) :
    (index K).space.map φ (label A i) = label B i :=
  (unitMap (raw K)).natural φ (ULift.up i)

def named (i : K) : Hom terminal (index K) :=
  ⟨fun _ => label _ i, fun φ _ => label_map φ i⟩

theorem locally_constant (x : (index K).space.obj A) :
    Covers (liftable (unitMap (raw K)) x) :=
  (unit_local (raw K)).onto x

abbrev Power (K : Type) (Y : Sheaf) := functions (index K) Y

def coords (u : (Power K Y).space.obj A) (i : K) : Y.space.obj A :=
  u.app (Arrow.id A) (label A i)

theorem coords_map (φ : Arrow A B) (u : (Power K Y).space.obj A) (i : K) :
    coords ((Power K Y).space.map φ u) i = Y.space.map φ (coords u i) := by
  change u.app φ (label B i) = Y.space.map φ (u.app (Arrow.id A) (label A i))
  rw [Family.natural, label_map]
  rfl

theorem coords_ext {u v : (Power K Y).space.obj A} (h : ∀ i, coords u i = coords v i) :
    u = v := by
  apply Family.ext
  intro B φ x
  apply IsSheaf.separated Y.sheaf (locally_constant x)
  rintro C ψ ⟨⟨i⟩, hi⟩
  change label C i = (index K).space.map ψ x at hi
  rw [Family.natural, Family.natural, ← hi]
  have step := congrArg (Y.space.map (ψ.comp φ)) (h i)
  rw [← coords_map, ← coords_map] at step
  exact step

def extract (v : K → Y.space.obj A) :
    Morph (raw K) (exponential (representable A) Y.space) where
  app i := {
    app _ a := Y.space.map a (v i.down)
    natural _ ψ a := (Y.space.composition a ψ _).symm }
  natural _ _ := rfl

def assemble (v : K → Y.space.obj A) : (Power K Y).space.obj A where
  app φ x := (extend (IsSheaf.exp Y.sheaf (representable A)) (extract v)).app x |>.app (Arrow.id _) φ
  natural {B C} φ ψ x := by
    let F := extend (IsSheaf.exp Y.sheaf (representable A)) (extract v)
    exact ((F.app x).natural (Arrow.id B) ψ φ).trans
      (congrArg (fun t : Family (representable A) Y.space C =>
        t.app (Arrow.id C) (ψ.comp φ)) (F.natural ψ x))

theorem coords_assemble (v : K → Y.space.obj A) (i : K) :
    coords (assemble v) i = v i := by
  let F := extend (IsSheaf.exp Y.sheaf (representable A)) (extract v)
  change (F.app ((unitMap (raw K)).app (A := A) ⟨i⟩)).app (Arrow.id A) (Arrow.id A) = _
  have h := extend_value (A := A) (IsSheaf.exp Y.sheaf (representable A)) (extract v) ⟨i⟩
  exact (congrArg (fun t : Family (representable A) Y.space A =>
    t.app (Arrow.id A) (Arrow.id A)) h).trans (Y.space.identity (v i))

def powerEquiv (K : Type) (Y : Sheaf) (A : Stage) :
    (Power K Y).space.obj A ≃ (K → Y.space.obj A) where
  toFun := coords
  invFun := assemble
  left_inv v := coords_ext (coords_assemble (coords v))
  right_inv v := funext (coords_assemble v)

theorem assemble_map (φ : Arrow A B) (v : K → Y.space.obj A) :
    (Power K Y).space.map φ (assemble v) = assemble (fun i => Y.space.map φ (v i)) := by
  apply coords_ext
  intro i
  rw [coords_map, coords_assemble, coords_assemble]

#print axioms powerEquiv
#print axioms assemble_map
end
end ToposProof.Gravity.Labels
