import GR.SheafPaths

/-!
# The Kock–Lawvere axiom proved for the sheaf of smooth scalars

On every stage, including nonformal stages, a map on the internal
infinitesimal is specified uniquely by its value and slope. Both
coefficients are compatible families on all formal probes.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}}

def sampledIso (i : Iso X Y) : Iso (sampled X) (sampled Y) where
  component _ := {
    toFun := (sampledMap i.hom).app
    invFun := (sampledMap i.inv).app
    left_inv x := Sample.ext fun T φ => (i.component T.alg).symm_apply_apply (x.val T φ)
    right_inv x := Sample.ext fun T φ => (i.component T.alg).apply_symm_apply (x.val T φ) }
  natural _ _ := rfl

def sampledProduct (X : Space.{u}) (Y : Space.{v}) :
    Iso (sampled (product X Y)) (product (sampled X) (sampled Y)) where
  component _ := {
    toFun x := (⟨fun T φ => (x.val T φ).1,fun T W φ ψ => congrArg Prod.fst (x.natural T W φ ψ)⟩,
      ⟨fun T φ => (x.val T φ).2,fun T W φ ψ => congrArg Prod.snd (x.natural T W φ ψ)⟩)
    invFun p := ⟨fun T φ => (p.1.val T φ,p.2.val T φ),
      fun T W φ ψ => Prod.ext (p.1.natural T W φ ψ) (p.2.natural T W φ ψ)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  natural _ _ := rfl

def KL : Iso (exponential Delta R) (product R R) :=
  ((paths Line).trans (sampledIso splitLine)).trans (sampledProduct Line Line)

theorem linear_formula (p : R.obj A × R.obj A) (φ : Arrow A B) (t : Delta.obj B) :
    ((KL.component A).symm p).app φ t = subst φ p.1 + forget.app t * subst φ p.2 :=
  Sample.ext fun _ _ => rfl

theorem kock_lawvere (F : Family Delta R A) :
    ∃! p : R.obj A × R.obj A, ∀ (B : Stage) (φ : Arrow A B) (t : Delta.obj B),
      F.app φ t = subst φ p.1 + forget.app t * subst φ p.2 := by
  refine ⟨KL.component A F,?_,?_⟩
  · intro B φ t
    have e := linear_formula (KL.component A F) φ t
    rw [Equiv.symm_apply_apply] at e
    exact e
  · intro p h
    apply (KL.component A).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Family.ext fun _ φ t => (linear_formula p φ t).trans (h _ φ t).symm

end GR.Synthetic.Formal
