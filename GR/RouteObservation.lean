import GR.ChartRoutes

/-!
# Measuring the curvature by pairing the results of transport

Transport one vector in each order across an arbitrary infinitesimal
square and measure the mixed coefficient of their pairing at the opposite
corner. This gives the fully covariant Riemann tensor on the four input
vectors, independently of the mixed displacement of the square.
-/
noncomputable section
namespace GR.Synthetic.Grid
open GR.Smooth TrivSqZeroExt Fan GR.PerfectPairing
open scoped DualNumber
variable {I : Type} [Fintype I] {U : Domain I} {A : Stage} {x : Pt U A}
  {a b : TangentAt (openSpace U) x}

private theorem extract {R : Type} [CommRing R] (c : R) (y z : R[ε][ε]) :
    ((dualPair (dualPair 0 0) (dualPair 0 c) * y) * z).snd.snd =
      c * y.fst.fst * z.fst.fst := by
  simp [dp_fst,dp_snd]

theorem read_origin (s : Square a b) (f : Functions U) :
    (read s.point f).fst.fst = read x f := by
  have e : (read s.point f).fst = f.val A.tangent a.val := path_const s.leg f
  rw [e]
  exact path_const a f

variable [DecidableEq I] (Γ : I → I → I → Functions U) (g : Bilinear (openSpace U))

private theorem pair_difference (s : Square a b) (r t : TangentAt (openSpace U) x) :
    let K := connect Γ
    let h : K.Complete := complete Γ
    g.value (K.reverseRoute h s r) (K.route h s t) -
      g.value (K.route h s r) (K.route h s t) =
    ∑ i, ∑ j, (returning Γ s r i - journey Γ s r i) * journey Γ s t j *
      read s.point (Tensor.matrix U g i j) := by
  intro K h
  rw [Bilinear.components, Bilinear.components]
  simp only [sub_mul,Finset.sum_sub_distrib]
  rfl

theorem observation (co : (connect Γ).Compatible g)
    (s : Square a b) (r t : TangentAt (openSpace U) x) :
    (connect Γ).observation (complete Γ) g s r t =
      gram (fun i j => read x (Tensor.matrix U g i j))
        (curvatureVector Γ a b r) (coords x t) := by
  have e := congrArg (fun z : A.ring[ε][ε] => z.snd.snd) (pair_difference Γ g s r t)
  have he := (connect Γ).pair_route (complete Γ) g co (fun v => open_zero g v) s r t
  simp only [he, snd_sub, snd_inl, sub_zero, snd_sum, route_difference, extract,
    read_origin s, journey_origin] at e
  exact e

end GR.Synthetic.Grid
