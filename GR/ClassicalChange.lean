import GR.SmoothTransfer

/-!
# Scalars and contravariant vectors under the comparison

Pullback of a real scalar is composition. The ordinary derivative of
the transition sends the components of the pulled field to the original
field. The transition may involve any two preferred charts and a
smooth diffeomorphism between the manifolds.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold Fan
open scoped ContDiff _root_.Manifold

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (J → ℝ) N] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N]
  (d : M ≃ₘ⟮𝓘(ℝ, I → ℝ), 𝓘(ℝ, J → ℝ)⟯ N) (p : M) (q : N)

theorem real_value (s : Scalar (glued I M)) (x : (glued I M).obj body) :
    (manifoldScalars I M s).val (forget x) = s.val body x := by
  obtain ⟨b,z,rfl⟩ := representatives x
  let t := (presentation I M).scalar.symm (globalScalars I M s)
  exact (read_chart I t b (realPoint z)).trans
    (read_real ((globalScalars I M s).val b) z).symm

theorem scalar_pull (s : Scalar (glued J N)) :
    (manifoldScalars I M (pullScalar (localDiff d) s)).val =
      (manifoldScalars J N s).val ∘ d := by
  funext x
  obtain ⟨y,rfl⟩ := (points I M).surjective x
  obtain ⟨U,r,b,t,rfl,h⟩ := local_lift (localDiff d) y
  have e := congrArg (fun a : Scalar (openSpace U) => a.val body t)
    (match_scalar (localDiff d) h s)
  have k : d (points I M (r.map.app t)) = forget (b.map.app t) := by
    have a : bodyDiff d (r.map.app t) = b.map.app t := h (realPoint t)
    rw [← a]
    exact ((points J N).apply_symm_apply _).symm
  exact (real_value _ _).trans (e.trans ((real_value _ _).symm.trans
    (congrArg (manifoldScalars J N s).val k.symm)))

def onBody (s : VectorField (glued I M)) (p : M) (x : Point (Smooth.Manifold.patch I p)) (i : I) : ℝ :=
  eval x ((manifoldFields I M s).val p i)

omit [DecidableEq J] [IsManifold 𝓘(ℝ, J → ℝ) ∞ N] in
theorem direct_field (s : VectorField (glued I M)) (x : Pt (region d p q) body) :
    coords x ((Etale.field (direct d p q).etale s).value x) =
      onBody s p (chartOf d p q (realPoint x)) := by
  let h : (region d p q).carrier ⊆ (Smooth.Manifold.patch I p).carrier := fun _ h => h.1
  let t := (includeOpen h).app x
  let v := (Etale.field (direct d p q).etale s).value x
  have e : push (into I p) (push (includeOpen h) v) = s.value ((into I p).app t) :=
    Subtype.ext (Etale.field_related (direct d p q).etale s x)
  have he : coords x v = (localFrame t).basis (s.value ((into I p).app t)) := by
    rw [← e]
    exact congrArg (coords t) ((tangentChart t).symm_apply_apply (push (includeOpen h) v)).symm
  refine he.trans (funext fun i => ?_)
  exact (field_coords s t i).trans (read_real ((vectorFields I M s).val p i) t)

theorem vector_pull (s : VectorField (glued J N)) (x : Point (region d p q)) :
    let F := convertChart d p q
    F.push x (onBody (pullVector (localDiff d) s) p (chartOf d p q x)) =
      onBody s q (chartOf d.symm q p (F.atPt x)) := by
  intro F
  let b := direct d p q
  let c := direct d.symm q p
  let v := Etale.field b.etale (pullVector (localDiff d) s)
  let w := Etale.field c.etale s
  let r := realizeMap F
  have h : v = Etale.field (across d p q).etale s := match_vector (localDiff d) (matches_diff d p q) s
  have e : push r (v.value (bodyPoint x)) = w.value (r.app (bodyPoint x)) := by
    apply (c.etale _).injective
    apply Subtype.ext
    rw [h]
    exact (Etale.field_related (across d p q).etale s (bodyPoint x)).trans
      (Etale.field_related c.etale s _).symm
  have k := tangent_body F x (coords (bodyPoint x) (v.value (bodyPoint x)))
  rw [Equiv.symm_apply_apply] at k
  have b₀ := direct_field d p q (pullVector (localDiff d) s) (bodyPoint x)
  have c₀ := direct_field d.symm q p s (r.app (bodyPoint x))
  refine (congrArg (F.push x) b₀.symm).trans (k.symm.trans ?_)
  refine (congrArg (coords _) e).trans (c₀.trans ?_)
  rw [show r.app (bodyPoint x) = bodyPoint (F.atPt x) from body_map _ _]
  rfl

end GR.Synthetic.Spacetime
