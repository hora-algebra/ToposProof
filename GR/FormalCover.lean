import GR.FormalRestriction
import GR.InternalLogic

/-!
# Open coverage tested on finite formal contexts

A cosieve on an algebra A covers if each substitution from A into a
formal open belongs to the cosieve locally on its ordinary parameter
domain. On a formal open itself this is precisely local membership of
the identity. Coverings satisfy the three Grothendieck topology axioms.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
variable {I : Type} [Fintype I] {U : Domain I} {s : Shape} {A B C : Stage}

structure Test where
  dim : Type
  [finite : Fintype dim]
  dom : Domain dim
  shape : Shape

attribute [instance] Test.finite

namespace Test

abbrev alg (T : Test) := stage T.shape T.dom
abbrev sub (T : Test) (V : Domain T.dim) : Test := ⟨T.dim,V,T.shape⟩
abbrev res (T : Test) {V : Domain T.dim} (k : V.carrier ⊆ T.dom.carrier) :
    Arrow T.alg (T.sub V).alg := cut T.shape k

def tangent (T : Test) : Test := ⟨T.dim,T.dom,dual :: T.shape⟩
def axesAt (T : Test) (K : Type) [Fintype K] : Test := ⟨T.dim,T.dom,axes K :: T.shape⟩

theorem tangent_alg (T : Test) : T.tangent.alg = T.alg.tangent := rfl

theorem res_comp (T : Test) {V W : Domain T.dim} (k : V.carrier ⊆ T.dom.carrier)
    (l : W.carrier ⊆ V.carrier) :
    ((T.sub V).res l).comp (T.res k) = T.res (l.trans k) := cut_comp _ _ _

end Test

def Locally (T : Test) (S : Truth A) (φ : Arrow A T.alg) : Prop :=
  ∀ x : Point T.dom, ∃ (V : Domain T.dim) (h : V.carrier ⊆ T.dom.carrier),
    x.val ∈ V.carrier ∧ S.holds ((T.res h).comp φ)

def Covers (S : Truth A) : Prop :=
  ∀ (T : Test) (φ : Arrow A T.alg), Locally T S φ

theorem local_of_mem {T : Test} {S : Truth A} {φ : Arrow A T.alg}
    (h : S.holds φ) : Locally T S φ :=
  fun x => ⟨T.dom,Set.Subset.rfl,x.property,S.stable _ _ h⟩

theorem covering_iff (T : Test) (S : Truth T.alg) :
    Covers S ↔ Locally T S (Arrow.id T.alg) := by
  refine ⟨fun c => c T _,?_⟩
  intro h W φ x
  obtain ⟨V,k,hx,m⟩ := h ((reductionMap φ).atPt x)
  obtain ⟨L,j,hz,ψ,e⟩ := shrink φ k x hx
  exact ⟨L,j,hz,by erw [← e]; exact S.stable (T.res k) ψ m⟩

def maximal (A : Stage) : Truth A where
  holds _ := True
  stable _ _ _ := True.intro

theorem covers_max (A : Stage) : Covers (maximal A) :=
  fun _ _ => local_of_mem True.intro

theorem Covers.pull {S : Truth A} (h : Covers S) (φ : Arrow A B) :
    Covers (Truth.reindex φ S) := fun T ψ => h T (ψ.comp φ)

theorem Covers.trans {S R : Truth A} (h : Covers S)
    (k : ∀ {B : Stage} (φ : Arrow A B), S.holds φ → Covers (Truth.reindex φ R)) :
    Covers R := by
  intro T φ x
  obtain ⟨V,i,hx,m⟩ := h T φ x
  obtain ⟨W,j,hw,n⟩ :=
    k _ m (T.sub V) (Arrow.id _) ⟨x.val,hx⟩
  refine ⟨W,j.trans i,hw,?_⟩
  rw [← Test.res_comp T i j]
  exact n

theorem Covers.mono {S R : Truth A} (h : Covers S)
    (k : ∀ {B : Stage} (φ : Arrow A B), S.holds φ → R.holds φ) : Covers R := by
  intro T φ x
  obtain ⟨V,i,hx,m⟩ := h T φ x
  exact ⟨V,i,hx,k _ m⟩

theorem Covers.both {S R : Truth A} (h : Covers S) (k : Covers R) :
    Covers (A:=A) ⟨fun φ => S.holds φ ∧ R.holds φ,
      fun φ ψ a => ⟨S.stable φ ψ a.1,R.stable φ ψ a.2⟩⟩ :=
  h.trans fun φ hφ => (k.pull φ).mono fun ψ hψ => ⟨S.stable φ ψ hφ,hψ⟩

end GR.Synthetic.Formal
