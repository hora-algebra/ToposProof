import GR.OpenForms
import GR.FormalProbe
import GR.LocalReality

/-!
# Reading alternating path functions on arbitrary plots

A finite tuple is lifted on a common neighbourhood of its base. This
lets us glue descriptions of a function of sheaf paths with no
assumption of linearity on the function used in the locality lemma.
-/
noncomputable section
namespace GR.Synthetic.Formal.Forms
open GR.Smooth Spacetime
universe u v w
variable {I : Type} [Fintype I] {U V : Domain I} {n : ℕ}
  {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} {K : Type}

def onPaths (a : Form X n) : OnPaths X (Fin n) := (tensorOf a.val).val

def pre (f : Morph (complete X) (complete Y)) (F : OnPaths Y K) : OnPaths X K :=
  F.comp (along K f)

theorem pre_comp (f : Morph (complete X) (complete Y)) (g : Morph (complete Y) (complete Z))
    (F : OnPaths Z K) : pre f (pre g F) = pre (g.comp f) F := rfl

theorem pre_complete (f : Morph X Y) (F : OnPaths Y K) (W : Test) (z : PathTuple X K W.alg) :
    coefficient (pre (completeMap f) F) W z = coefficient F W (z.along f) := by
  have h := along_on (completeMap f) (Morph.id X) f
    (Morph.ext fun _ x => complete_value f x) z
  exact congrArg (fun t => read W (Arrow.id _) (F.app t)) h

theorem pre_paths (h : Fans Y) (f : Morph X Y) (b : Form Y n) :
    pre (completeMap f) (onPaths b) = onPaths (Form.pull h f b) := by
  apply coefficient_ext
  intro W z
  rw [pre_complete, onPaths, onPaths, tensorOf_read, tensorOf_read]
  rfl

theorem paths_injective [DecidableEq I] :
    Function.Injective (onPaths (n:=n) (X:=openSpace U)) := by
  intro a b e
  apply Subtype.ext
  apply tensor_detect
  intro W z
  exact (tensorOf_read a.val W z).symm.trans
    ((congrArg (fun F => coefficient F W z) e).trans (tensorOf_read b.val W z))

def small (s : V.carrier ⊆ U.carrier) (F : OnPaths (openSpace U) K) :=
  pre (completeMap (includeOpen s)) F

theorem cut_paths (s : V.carrier ⊆ U.carrier) (a : Form (openSpace U) n) :
    small s (onPaths a) = onPaths (Form.cut s a) := pre_paths _ _ _

theorem local_paths [Fintype K] {F G : OnPaths (openSpace U) K}
    (h : ∀ x : Point U, ∃ (V : Domain I) (s : V.carrier ⊆ U.carrier),
      x.val ∈ V.carrier ∧ small s F = small s G) : F = G := by
  apply coefficient_ext
  intro W z
  apply gluing_line.local_eq W
  intro t
  let φ : Arrow (basic U).alg W.alg := classify z.atPoint.property
  let r := (reductionMap (s:=[]) (t:=W.shape) φ).atPt t
  obtain ⟨V,s,m,e⟩ := h r
  obtain ⟨B,k,l,ψ,j⟩ := shrink (s:=[]) (t:=W.shape) φ s t m
  let y := represent V (W.sub B).alg ψ
  have yp : (includeOpen s).app y = (z.change (W.res k)).atPoint := by
    apply Subtype.ext
    funext i
    have q := congrArg (fun f => f.hom (coord U i)) j
    change ψ.hom ((subArrow s).hom (coord _ i)) =
      (W.res k).hom (W.alg.act z.atPoint.property (coord _ i)) at q
    rw [sub_coord,W.alg.projections] at q
    exact q
  obtain ⟨w,hw⟩ := tuple_lift (include_etale s) (z.change (W.res k)) y yp
  refine ⟨B,k,l,?_⟩
  refine (coefficient_map F W (W.sub B) (W.res k) z).trans ?_
  refine Eq.trans ?_ (coefficient_map G W (W.sub B) (W.res k) z).symm
  rw [← hw,← pre_complete, ← pre_complete]
  exact congrArg (fun H => coefficient H (W.sub B) w) e

theorem local_repr (F : OnPaths (openSpace U) (Fin n))
    (h : ∀ x : Point U, ∃ (V : Domain I) (s : V.carrier ⊆ U.carrier),
      x.val ∈ V.carrier ∧ ∃ a : Form (openSpace V) n, small s F = onPaths a) :
    ∃ a : Form (openSpace U) n, F = onPaths a := by
  classical
  choose V s m a e using h
  obtain ⟨b,hb,_⟩ := Form.glue_open V s m a (by
    intro x y
    apply paths_injective
    let l : (meet (V x) (V y)).carrier ⊆ (V x).carrier := fun _ b => b.1
    let r : (meet (V x) (V y)).carrier ⊆ (V y).carrier := fun _ b => b.2
    refine (cut_paths l (a x)).symm.trans (Eq.trans ?_ (cut_paths r (a y)))
    rw [← e x, ← e y]
    unfold small
    erw [pre_comp,pre_comp,← complete_comp,← complete_comp]
    rfl)
  refine ⟨b,local_paths fun x => ⟨V x,s x,m x,?_⟩⟩
  rw [cut_paths,hb,e]

end GR.Synthetic.Formal.Forms
