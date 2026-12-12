import GR.TupleLifting

/-!
# Descent of multilinear functions of infinitesimal paths

The common-point tuple objects admit the same chart description as the
space itself. The resulting correspondence works for any finite set of
tensor slots, including the empty set.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold Fan
open scoped ContDiff _root_.Manifold
universe u
variable {I : Type} [Fintype I] {M : Type u} [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] {A : Stage}
  {K : Type} [Fintype K] [DecidableEq K] {p q : M}

theorem glued_fans (I : Type) [Fintype I] (M : Type u) [TopologicalSpace M]
    [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] :
    Fans (glued I M) := glued_fan I M

def Consistent (f : ∀ p : M, Tensor (chartSpace I p) K) : Prop :=
  ∀ p q, Tensor.pull (Tensor.chart_fans _) (leg I p q) (f p) =
    Tensor.pull (Tensor.chart_fans _) (other I p q) (f q)

def localTensor (s : Tensor (glued I M) K) (p : M) : Tensor (chartSpace I p) K :=
  Tensor.pull (glued_fans I M) (into I p) s

theorem local_consistent (s : Tensor (glued I M) K) : Consistent (localTensor s) := by
  intro p q
  apply Subtype.ext
  apply Subtype.ext
  funext A z
  exact congrArg (s.val.val A) (tuple_join z)

variable (f : ∀ p : M, Tensor (chartSpace I p) K) (h : Consistent f)

private def glueValue (z : PathTuple (glued I M) K A) : A.ring :=
  (f (tuple_representatives z).choose).val.val A
    (tuple_representatives z).choose_spec.choose

include h in
private theorem agree (x : PathTuple (chartSpace I p) K A)
    (y : PathTuple (chartSpace I q) K A)
    (e : x.along (into I p) = y.along (into I q)) :
    (f p).val.val A x = (f q).val.val A y := by
  obtain ⟨z,rfl,rfl⟩ := tuple_overlap x y e
  exact congrArg (fun s : Tensor (intersection I p q) K => s.val.val A z) (h p q)

include h in
private theorem value_at (x : PathTuple (chartSpace I p) K A) :
    glueValue f (x.along (into I p)) = (f p).val.val A x :=
  agree f h _ _ (tuple_representatives (x.along (into I p))).choose_spec.choose_spec

def glueTensor (h : Consistent f) : Tensor (glued I M) K := by
  refine ⟨⟨fun _ => glueValue f, ?_⟩, ?_⟩
  · intro A B φ z
    obtain ⟨p,x,rfl⟩ := tuple_representatives z
    dsimp only
    rw [value_at f h, (f p).val.property A B φ]
    have e : (tuples (glued I M) K).map φ (x.along (into I p)) =
        ((tuples (chartSpace I p) K).map φ x).along (into I p) := (tupleMap K (into I p)).natural _ _
    exact ((congrArg (glueValue f) e).trans (value_at f h _)).symm
  · intro A L _ hX x c v
    obtain ⟨p,y,rfl⟩ := representatives x
    let w (k : K) (j : L) := (tangentChart y).symm (v k j)
    have e (k : K) (j : L) : v k j = push (into I p) (w k j) :=
      ((tangentChart y).apply_symm_apply _).symm
    have E : v = fun k j => push (into I p) (w k j) := funext fun k => funext (e k)
    rw [E]
    have get (b : K → TangentAt (chartSpace I p) y) :
        glueValue f (.of ((into I p).app y) (fun i => push (into I p) (b i))) =
          (f p).val.val A (.of y b) :=
      value_at f h (.of y b)
    have step (k : K) : combine hX (c k) (fun j => push (into I p) (w k j)) =
        push (into I p) (combine (chart_limits _ _) (c k) (w k)) :=
      (Fan.linear _ _ _ _ _).symm
    simp only [step, get]
    exact (f p).property (chart_limits _ _) y c w

theorem glue_local (p : M) : localTensor (glueTensor f h) p = f p :=
  Subtype.ext <| Subtype.ext <| funext fun _ => funext fun x => value_at f h x

variable (I M K)

def tensorDescent :
    Tensor (glued I M) K ≃ {s : ∀ p : M, Tensor (chartSpace I p) K // Consistent s} where
  toFun z := ⟨localTensor z,local_consistent z⟩
  invFun f := glueTensor f.val f.property
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    funext A t
    obtain ⟨p,x,rfl⟩ := tuple_representatives t
    exact value_at (localTensor z) (local_consistent z) x
  right_inv f := Subtype.ext (funext (glue_local f.val f.property))

end GR.Synthetic.Spacetime
