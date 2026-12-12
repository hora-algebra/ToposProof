import GR.EdgeChart

/-!
# Transport of tensors and the Bianchi identities

A vector slot is acted on by the arrow, a covector slot by the transpose
of its inverse. The slope of the resulting tensor is the covariant derivative.
All the identities below are consequently statements about transports.
-/

namespace GR.MicroConnection
open TrivSqZeroExt
open scoped DualNumber

variable {A I : Type*} [CommRing A] [DecidableEq I] [Fintype I]
  {d : I → A → A} (P : MicroConnection I A)

def reverse (k a b : I) : A[ε] := (axis b a, -P.coeff a k b)

omit [Fintype I] in
theorem reverse_fst (k a b : I) : (P.reverse k a b).fst = axis b a := rfl

omit [Fintype I] in
theorem reverse_snd (k a b : I) : (P.reverse k a b).snd = -P.coeff a k b := rfl

theorem inverse (k a b : I) :
    ∑ c, P.mat k a c * P.reverse k c b = axis b a := by
  apply TrivSqZeroExt.ext
  · simp [fst_sum, reverse_fst, unit, axis, mul_ite, apply_ite TrivSqZeroExt.fst]
  · simp [snd_sum, reverse_fst, reverse_snd, Finset.sum_add_distrib, unit, axis, ite_mul, mul_ite, coeff,
      apply_ite TrivSqZeroExt.snd]

def output (k : I) (v : I → A[ε]) (a : I) : A[ε] := ∑ c, P.mat k a c * v c

def input (k : I) (v : I → A[ε]) (a : I) : A[ε] := ∑ c, P.reverse k c a * v c

theorem output_fst (k : I) (v : I → A[ε]) (a : I) : (P.output k v a).fst = (v a).fst := by
  simp [output, fst_sum, unit, axis, ite_mul]

theorem output_snd (k : I) (v : I → A[ε]) (a : I) :
    (P.output k v a).snd = (v a).snd + ∑ c, P.coeff a k c * (v c).fst := by
  simp [output, snd_sum, unit, axis, ite_mul, coeff,
    Finset.sum_add_distrib]

theorem input_fst (k : I) (v : I → A[ε]) (a : I) : (P.input k v a).fst = (v a).fst := by
  simp [input, fst_sum, reverse_fst, axis, ite_mul]

theorem input_snd (k : I) (v : I → A[ε]) (a : I) :
    (P.input k v a).snd = (v a).snd - ∑ c, P.coeff c k a * (v c).fst := by
  simp [input, snd_sum, reverse_fst, reverse_snd, axis, ite_mul,
    Finset.sum_add_distrib, sub_eq_add_neg]

/-- The endpoint of the k-th coordinate edge. -/
def endpoint (hd : Partial d) (k : I) : A →+* A[ε] where
  toFun f := (f, d k f)
  map_zero' := TrivSqZeroExt.ext rfl (hd.zero _)
  map_one' := TrivSqZeroExt.ext rfl (hd.one _)
  map_add' _ _ := TrivSqZeroExt.ext rfl (hd.add _ _ _)
  map_mul' f g := TrivSqZeroExt.ext rfl ((hd.mul k f g).trans (add_comm _ _))

omit [Fintype I] [DecidableEq I] in
theorem endpoint_fst (hd : Partial d) (k : I) (x : A) : (endpoint hd k x).fst = x := rfl

omit [Fintype I] [DecidableEq I] in
theorem endpoint_snd (hd : Partial d) (k : I) (x : A) : (endpoint hd k x).snd = d k x := rfl

variable (hd : Partial d)

def bring2 (T : I → I → A) (k i j : I) : A[ε] :=
  P.input k (fun u => P.input k (fun v => endpoint hd k (T u v)) j) i

def bringR (R : I → I → I → I → A) (k a b i j : I) : A[ε] :=
  P.output k (fun z => P.input k (fun y => P.input k (fun u =>
    P.input k (fun v => endpoint hd k (R z y u v)) j) i) b) a

theorem bring2_snd (T : I → I → A) (k i j : I) :
    (P.bring2 hd T k i j).snd = cov2 d P.coeff T k i j := by
  simp only [bring2, input_fst, input_snd, endpoint_fst, endpoint_snd, cov2,
    Finset.sum_add_distrib]
  abel

theorem bringR_snd (R : I → I → I → I → A) (k a b i j : I) :
    (P.bringR hd R k a b i j).snd = covR d P.coeff R k a b i j := by
  simp only [bringR, output_snd, input_fst, input_snd, endpoint_fst, endpoint_snd, covR,
    Finset.sum_sub_distrib]
  abel

def divergence (h T : I → I → A) (j : I) : A :=
  ∑ i, ∑ b, h i b * (P.bring2 hd T i b j).snd

theorem divergence_eq (h T : I → I → A) :
    P.divergence hd h T = div d P.coeff h T := by
  funext j
  simp only [divergence, bring2_snd, div]

def R := loopR hd P.coeff

theorem first (tf : P.Closes) (a b i j : I) :
    P.R hd a b i j + P.R hd a i j b + P.R hd a j b i = 0 := by
  rw [R, loopR_eq]
  exact first_bianchi d _ (P.closes_iff.mp tf) a b i j

theorem second (tf : P.Closes) (k a b i j : I) :
    (P.bringR hd (P.R hd) k a b i j).snd + (P.bringR hd (P.R hd) i a b j k).snd +
      (P.bringR hd (P.R hd) j a b k i).snd = 0 := by
  simp only [bringR_snd, R, loopR_eq]
  exact second_bianchi d _ hd (P.closes_iff.mp tf) k a b i j

variable {g h : I → I → A} {half : A}

theorem interchange (tf : P.Closes) (iso : P.Isometric d g)
    (sym : ∀ i j, g i j = g j i) (two : half + half = 1) (a b i j : I) :
    (∑ c, g a c * P.R hd c b i j) = ∑ c, g i c * P.R hd c j a b := by
  rw [R, loopR_eq]
  exact curvature_pair_symmetry d _ g half two (P.closes_iff.mp tf)
    (curvature_metric_skew sym hd (P.isometric_iff.mp iso)) a b i j

theorem contracted (tf : P.Closes) (iso : P.Isometric d g)
    (m : Metric g h) (two : half + half = 1) (Λ : A) (j : I) :
    P.divergence hd h (einstein g h (ricci (P.R hd)) half Λ) j = d j Λ := by
  rw [divergence_eq, R, loopR_eq]
  exact div_einstein m hd (P.isometric_iff.mp iso) (P.closes_iff.mp tf) two Λ j

end GR.MicroConnection
