import GR.TensorDescent
import GR.RealStage

/-!
# Alternating functions of infinitesimal paths

A repeated path annihilates a form. This condition is imposed over
every test algebra, including those with nilpotents. Pullback only
uses composition of paths. On a chart it suffices to check the skew
law on the coordinate paths at ordinary points.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth Fan
universe u v w
variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}}
  {A : Stage} {n : ℕ}

def Alternates (a : Tensor X (Fin n)) : Prop :=
  ∀ {A : Stage} (z : PathTuple X (Fin n) A) {i j : Fin n},
    z.paths i = z.paths j → i ≠ j → a.val.val A z = 0

abbrev Form (X : Space.{u}) (n : ℕ) := {a : Tensor X (Fin n) // Alternates a}

namespace Form

def pull (h : Fans Y) (f : Morph X Y) (a : Form Y n) : Form X n :=
  ⟨Tensor.pull h f a.val, fun z _ _ e hne =>
    a.property (z.along f) (congrArg f.app e) hne⟩

theorem pull_id (h : Fans X) (a : Form X n) : pull h (Morph.id X) a = a := rfl

theorem pull_comp (h : Fans Y) (k : Fans Z) (f : Morph X Y) (g : Morph Y Z)
    (a : Form Z n) : pull h f (pull k g a) = pull k (g.comp f) a := rfl

def zero (X : Space.{u}) (n : ℕ) : Form X n :=
  ⟨⟨0,by
    intro A L _ h x c v
    change (0 : A.ring) = ∑ i : Fin n → L, (∏ k, c k (i k)) * 0
    simp⟩,fun _ _ _ _ _ => rfl⟩

variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

def value (a : Tensor (openSpace U) (Fin n)) (x : Point U) (v : Fin n → I → ℝ) : ℝ :=
  a.val.val body (Tensor.frameAt (bodyPoint x) v)

theorem read_value (a : Tensor (openSpace U) (Fin n)) (x : Point U) (r : Fin n → I) :
    character (X:=openSpace U) (bodyPoint x) (Tensor.read a r) =
      value a x (fun k => dir (r k)) := by
  have e (i : I) : (axis i : I → ℝ) = dir i := by
    funext j
    simp [axis,dir,Pi.single_apply]
  change value a x (fun k => axis (r k)) = _
  simp only [e]

theorem tensor_ext {a b : Tensor (openSpace U) (Fin n)}
    (h : ∀ (x : Point U) (r : Fin n → I),
      value a x (fun k => dir (r k)) = value b x (fun k => dir (r k))) : a = b := by
  apply (Tensor.basis U (Fin n)).injective
  funext r
  apply body_detects
  intro x
  exact (read_value a (realPoint x) r).trans <|
    (h (realPoint x) r).trans (read_value b (realPoint x) r).symm

theorem of_skew (a : Tensor (openSpace U) (Fin n))
    (h : ∀ (x : Point U) (r : Fin n → I) (i j : Fin n), i ≠ j →
      value a x ((fun k => dir (r k)) ∘ Equiv.swap i j) =
        -value a x (fun k => dir (r k))) : Alternates a := by
  intro A z i j eq ne
  let σ := Equiv.swap i j
  have skew (r : Fin n → I) : Tensor.read a (r ∘ σ) = -Tensor.read a r := by
    apply body_detects
    intro y
    rw [map_neg]
    exact (read_value a (realPoint y) _).trans <|
      (h (realPoint y) r i j ne).trans (congrArg Neg.neg (read_value a (realPoint y) r).symm)
  have vel (k : Fin n) : Tensor.velocity z (σ k) = Tensor.velocity z k := by
    by_cases l : k = i
    · subst k
      funext l
      simp only [σ, Equiv.swap_apply_left, Tensor.velocity, eq]
    by_cases r : k = j
    · subst k
      funext l
      simp only [σ, Equiv.swap_apply_right, Tensor.velocity, eq]
    rw [show σ k = k from Equiv.swap_apply_of_ne_of_ne l r]
  let t (r : Fin n → I) := (∏ k, Tensor.velocity z k (r k)) *
    character (X:=openSpace U) z.atPoint (Tensor.read a r)
  have neg (r : Fin n → I) : t (r ∘ σ) = -t r := by
    have e : (∏ k, Tensor.velocity z k ((r ∘ σ) k)) = ∏ k, Tensor.velocity z k (r k) := by
      simpa only [vel,Function.comp_apply] using
        Equiv.prod_comp σ (fun k => Tensor.velocity z k (r k))
    unfold t
    rw [e, skew, map_neg, mul_neg]
  have p : a.val.val A z = ∑ r, t r := by
    conv_lhs => rw [← Tensor.assemble_read a]
    rfl
  rw [p]
  apply A.halve
  have reindex : (∑ r, t (r ∘ σ)) = ∑ r, t r :=
    (σ.symm.arrowCongr (Equiv.refl I)).sum_comp t
  simp only [neg, Finset.sum_neg_distrib] at reindex
  exact eq_neg_iff_add_eq_zero.mp reindex.symm

end Form
end GR.Synthetic
