import GR.OpenRicci

/-!
# The intrinsic Einstein equation on a smooth domain

The two directions include arbitrary generalized points. In particular a
single test at the generic point recovers equality of coefficients.
-/
noncomputable section
namespace GR.Synthetic.Patch
open GR.Smooth Fan PerfectPairing
variable {I : Type} [Fintype I] [DecidableEq I] {U : Domain I}

def gamma (g h : I → I → Functions U) := christoffel diff g h (half (openSpace U))
def Ric (g h : I → I → Functions U) := ricci (curvature diff (gamma g h))

variable {g h : I → I → Functions U} (m : Metric g h)

theorem compatible : (Grid.connect (gamma g h)).LeviCivita (metric m).val := by
  have k : Metric (Tensor.matrix U (pair g)) h := by rw [matrix_pair]; exact m
  have l := Grid.leviCivita k (half_add (openSpace U))
  rw [matrix_pair] at l
  exact l

def data : IntrinsicData (metric m) where
  connection := Grid.connect (gamma g h)
  leviCivita := compatible m
  lifts := Grid.complete _
  ricci := pair (Ric g h)
  measured := measured _ _ (compatible m).2
  scalar := trace h (Ric g h)
  contracted := contraction m _

theorem unique (d : IntrinsicData (metric m)) : d = data m :=
  IntrinsicData.unique (fun x => ⟨I,inferInstance,⟨chartFrame x⟩⟩) (Grid.has_squares U) d _

theorem balance_iff (r b s : I → I → Functions U) (a c : Functions U) :
    Balance (pair r) (pair b) (pair s) a c ↔ ∀ i j, r i j + a * b i j = c * s i j := by
  constructor
  · intro e i j
    let x := genericPoint U
    have k := e _ x ((coords x).symm (axis i)) ((coords x).symm (axis j))
    rw [entry, entry, entry] at k
    apply (smoothEquiv U).symm.injective
    rw [map_add, map_mul, map_mul]
    exact k
  · intro e A x v w
    rw [value, value, value]
    let f := Grid.read x
    let t := coords x v
    let u := coords x w
    simp only [gram,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change t i * u j * f (r i j) + f a * (t i * u j * f (b i j)) = f c * (t i * u j * f (s i j))
    calc
      _ = t i * u j * f (r i j + a * b i j) := by rw [map_add,map_mul]; ring
      _ = _ := by rw [e,map_mul]; ring

theorem einstein_iff (Λ κ : Functions U) (t : I → I → Functions U) :
    Einstein (metric m) Λ κ (pair t) ↔
      Field g h (Ric g h) t (half (openSpace U)) Λ κ := by
  constructor
  · rintro ⟨d,e⟩
    rw [unique m d] at e
    exact (balance_iff (Ric g h) g t (Λ - half _ * trace h (Ric g h)) κ).mp e
  · exact fun f => ⟨data m, (balance_iff (Ric g h) g t (Λ - half _ * trace h (Ric g h)) κ).mpr f⟩

theorem vacuum (r : Ric g h = 0) (κ : Functions U) :
    Einstein (metric m) 0 κ (pair 0) := by
  apply (einstein_iff m _ _ _).mpr
  intro i j
  simp [einstein,r,trace]

end GR.Synthetic.Patch
