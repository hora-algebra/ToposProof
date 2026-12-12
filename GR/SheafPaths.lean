import GR.SheafLine

/-!
# Paths after passing to the sheaf of formal samples

For any space X, all families of infinitesimal paths into its sampled
object are exactly samples of the original tangent object. In particular
no extra maps are introduced by allowing local formal tests.
-/
noncomputable section
namespace GR.Synthetic.Formal
open TrivSqZeroExt
open scoped DualNumber
universe u
variable {A B C : Stage} {X : Space.{u}}

theorem sample_at (x : Sample X A) (T : Test) (φ : Arrow A T.alg) :
    (sampled X).map φ x = (sample X).app (x.val T φ) :=
  Sample.ext fun W ψ => (x.natural T W φ ψ).symm

namespace Path
variable (F : Family Delta (sampled X) A)

def get (T : Test) (φ : Arrow A T.alg) (t : Inf T.alg) : X.obj T.alg :=
  (F.app φ ((sample D).app t)).val T (Arrow.id _)

theorem get_natural (T W : Test) (φ : Arrow A T.alg) (ψ : Arrow T.alg W.alg) (t : Inf T.alg) :
    X.map ψ (get F T φ t) = get F W (ψ.comp φ) (Inf.map ψ t) := by
  have e := F.natural φ ψ ((sample D).app t)
  rw [(sample D).natural] at e
  refine ((F.app φ ((sample D).app t)).natural T W (Arrow.id T.alg) ψ).trans ?_
  exact congrArg (fun b : Sample X W.alg => b.val W (Arrow.id _)) e

theorem get_full (φ : Arrow A B) (t : Delta.obj B) (T : Test) (ψ : Arrow B T.alg) :
    (F.app φ t).val T ψ = get F T (ψ.comp φ) (t.val T ψ) := by
  have e := F.natural φ ψ t
  rw [sample_at t T ψ] at e
  exact congrArg (fun b : Sample X T.alg => b.val T (Arrow.id _)) e

theorem mapped_inf (φ : Arrow A B) : Inf.map φ.tangent (genericInf A) = genericInf B := by
  apply Subtype.ext
  change φ.tangent.hom ε = (ε : B.ring[ε])
  rw [Arrow.tangent_apply]
  exact TrivSqZeroExt.ext (map_zero _) (map_one _)

def encode : Sample (T X) A where
  val P φ := get F P.tangent ((includeBase _).comp φ) (genericInf P.alg)
  natural P W φ ψ := by
    have h := get_natural F P.tangent W.tangent ((includeBase _).comp φ) ψ.tangent (genericInf P.alg)
    have b : ψ.tangent.comp ((includeBase P.alg).comp φ) = (includeBase W.alg).comp (ψ.comp φ) :=
      congrArg (fun k => k.comp φ) (Arrow.evaluate_base ((includeBase W.alg).comp ψ) (genericInf W.alg))
    erw [mapped_inf,b] at h
    exact h

theorem eval_natural (φ : Arrow A B) (t : Inf A) :
    φ.comp ((Arrow.id A).evaluate t) =
      ((Arrow.id B).evaluate (Inf.map φ t)).comp φ.tangent := by
  apply Arrow.ext
  intro z
  change φ.hom (z.fst + t.val * z.snd) =
    (φ.tangent.hom z).fst + φ.hom t.val * (φ.tangent.hom z).snd
  rw [map_add,map_mul,Arrow.tangent_apply]
  rfl

def decode (z : Sample (T X) A) : Family Delta (sampled X) A where
  app φ t := {
    val W ψ := X.map ((Arrow.id W.alg).evaluate (t.val W ψ)) (z.val W (ψ.comp φ))
    natural P W ψ η := by
      have e := t.natural P W ψ η
      change Inf.map η (t.val P ψ) = _ at e
      rw [← X.composition,eval_natural,e,X.composition]
      exact congrArg (X.map _) (z.natural P W (ψ.comp φ) η) }
  natural _ _ _ := rfl

theorem decode_encode : decode (encode F) = F := by
  apply Family.ext
  intro B φ t
  apply Sample.ext
  intro W ψ
  let k := ψ.comp φ
  let d := t.val W ψ
  let δ := (Arrow.id W.alg).evaluate d
  have e := get_natural F W.tangent W ((includeBase _).comp k) δ (genericInf W.alg)
  have b : δ.comp ((includeBase _).comp k) = k :=
    congrArg (fun f => f.comp k) (Arrow.evaluate_base (Arrow.id W.alg) d)
  have c : Inf.map δ (genericInf W.alg) = d := Subtype.ext (Arrow.evaluate_eps _ _)
  erw [b,c] at e
  exact e.trans (get_full F φ t W ψ).symm

theorem encode_decode (z : Sample (T X) A) : encode (decode z) = z := by
  apply Sample.ext
  intro W φ
  have e := z.natural W W.tangent φ (includeBase W.alg)
  have k : ((Arrow.id W.alg.tangent).evaluate (Inf.map (Arrow.id W.alg.tangent)
      (genericInf W.alg))).comp (includeBase W.alg).tangent = Arrow.id W.alg.tangent := by
    apply Arrow.ext
    intro a
    change ((includeBase W.alg).tangent.hom a).fst +
      ε * ((includeBase W.alg).tangent.hom a).snd = a
    rw [Arrow.tangent_apply]
    exact TrivSqZeroExt.ext (by simp [includeBase]) (by simp [includeBase])
  change X.map ((Arrow.id W.alg.tangent).evaluate (Inf.map (Arrow.id W.alg.tangent)
    (genericInf W.alg))) (z.val W.tangent ((includeBase W.alg).comp φ)) = _
  erw [← e]
  exact (X.composition _ _ _).symm.trans ((congrArg (fun p => X.map p (z.val W φ)) k).trans
    (X.identity _))

end Path

def paths (X : Space.{u}) : Iso (exponential Delta (sampled X)) (sampled (T X)) where
  component _ := ⟨Path.encode,Path.decode,Path.decode_encode,Path.encode_decode⟩
  natural _ _ := rfl

end GR.Synthetic.Formal
