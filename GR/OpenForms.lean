import GR.FormDescent

/-!
# Locality of forms on an open subset of affine space

Both equality and alternation are local. Together with descent of the
underlying tensor this gives existence and uniqueness on every open
cover indexed by the ordinary points.
-/
noncomputable section
namespace GR.Synthetic.Form
open GR.Smooth
variable {I : Type} [Fintype I] {U V : Domain I} {n : ℕ}

def cut (s : V.carrier ⊆ U.carrier) (a : Form (openSpace U) n) :=
  pull (Tensor.chart_fans _) (includeOpen s) a

theorem local_eq {a b : Form (openSpace U) n}
    (e : ∀ x : Point U, ∃ (V : Domain I) (s : V.carrier ⊆ U.carrier),
      x.val ∈ V.carrier ∧ cut s a = cut s b) : a = b := by
  classical
  apply Subtype.ext
  apply tensor_ext
  intro x r
  obtain ⟨V,s,h,g⟩ := e x
  exact congrArg (fun f : Form (openSpace V) n =>
    value f.val ⟨x.val,h⟩ (fun k => dir (r k))) g

theorem local_alternation (a : Tensor (openSpace U) (Fin n))
    (e : ∀ x : Point U, ∃ (V : Domain I) (s : V.carrier ⊆ U.carrier),
      x.val ∈ V.carrier ∧ Alternates (Tensor.pull (Tensor.chart_fans _) (includeOpen s) a)) :
    Alternates a := by
  classical
  apply of_skew
  intro x r i j ne
  obtain ⟨V,s,h,k⟩ := e x
  let b : Form (openSpace V) n := ⟨_,k⟩
  let y : Point V := ⟨x.val,h⟩
  let v := fun k => dir (r k)
  change value b.val y (v ∘ Equiv.swap i j) = -value b.val y v
  rw [← fibre_apply,← fibre_apply]
  exact (fibre b y).toAlternatingMap.map_swap v ne

theorem glue_open (V : Point U → Domain I) (s : ∀ x, (V x).carrier ⊆ U.carrier)
    (m : ∀ x, x.val ∈ (V x).carrier) (a : ∀ x, Form (openSpace (V x)) n)
    (h : ∀ x y, cut (V:=meet (V x) (V y)) (fun _ b => b.1) (a x) =
      cut (V:=meet (V x) (V y)) (fun _ b => b.2) (a y)) :
    ∃! b : Form (openSpace U) n, ∀ x, cut (s x) b = a x := by
  obtain ⟨t,ht,_⟩ := FieldKind.glues_tensor (Fin n) V s m (fun x => (a x).val)
    (fun x y => congrArg Subtype.val (h x y))
  have k : Alternates t := by
    apply local_alternation
    intro x
    refine ⟨V x,s x,m x,?_⟩
    change Alternates ((FieldKind.tensor (Fin n)).cut (s x) t)
    rw [ht]
    exact (a x).property
  refine ⟨⟨t,k⟩,fun x => Subtype.ext (ht x),?_⟩
  intro b hb
  exact local_eq fun x => ⟨V x,s x,m x,(hb x).trans (Subtype.ext (ht x).symm)⟩

end GR.Synthetic.Form
