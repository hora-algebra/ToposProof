import GR.InfinitesimalVariation

/-!
# Dual-number metrics and the two coefficients of the Hilbert action

The full metric and density, including their square-zero parts, are
retained. The base coefficient recovers the original density. The
coefficient of ε separates into a bulk term and a specified current.
-/
namespace GR.Variation
open TrivSqZeroExt
open scoped DualNumber
variable {A I : Type*} [CommRing A]

def raised (h K : I → I → A) (i j : I) : A[ε] := (h i j, K i j)

variable [Fintype I] [DecidableEq I]

structure Lift (g h : I → I → A) (ρ : A) (K : I → I → A) where
  G : I → I → A[ε]
  z : A[ε]
  base : ∀ i j, (G i j).fst = g i j
  metric : Metric G (raised h K)
  density : z.fst = ρ
  square : z^2 = -(Matrix.of G).det

variable {g h K : I → I → A} {ρ half : A}

theorem exists_lift (m : Metric g h) (two : half + half = 1)
    (det : ρ^2 = -(Matrix.of g).det) (sk : ∀ i j, K i j = K j i) :
    Nonempty (Lift g h ρ K) := by
  obtain ⟨G,e,m'⟩ := metric_lift m K sk
  obtain ⟨z,ez,det'⟩ := density_lift m half ρ two det e
  exact ⟨⟨G,z,e,m',ez,det'⟩⟩

namespace Lift
variable (l : Lift g h ρ K) (d : I → A → A) (half Λ : A)

def connection := christoffel (prolong d) l.G (raised h K) (inl half)

def lagrangian : A[ε] :=
  hilbert (prolong d) (l.connection d half) (raised h K) (inl Λ) l.z

def current (a : I) : A :=
  ρ * trace h (adjust (fun b i j => (l.connection d half b i j).snd) a)

omit [DecidableEq I] in
private theorem sum_fst (f : I → A[ε]) : (∑ i, f i).fst = ∑ i, (f i).fst := fst_sum _ _
omit [CommRing A] [Fintype I] [DecidableEq I] in
private theorem prolong_fst (i : I) (a : A[ε]) : (prolong d i a).fst = d i a.fst := rfl
omit [CommRing A] [Fintype I] [DecidableEq I] in
private theorem raised_fst (i j : I) : (raised h K i j).fst = h i j := rfl

theorem connection_base (a i j : I) :
    (l.connection d half a i j).fst = christoffel d g h half a i j := by
  simp only [connection,christoffel,sum_fst,fst_mul,raised_fst,fst_inl,
    fst_add,fst_sub,prolong_fst,l.base]

theorem lagrangian_base :
    (l.lagrangian d half Λ).fst = hilbert d (christoffel d g h half) h Λ ρ := by
  simp only [lagrangian,hilbert,trace,ricci,curvature,sum_fst,fst_mul,fst_sub,
    fst_add,fst_inl,prolong_fst,raised_fst,l.density,l.connection_base]

theorem first (hd : Partial d) (two : half + half = 1) :
    (l.lagrangian d half Λ).snd =
      ρ * trace K (einstein g h (ricci (curvature d (christoffel d g h half))) half Λ) +
      ∑ a, d a (l.current d half a) :=
  lift_formula hd two Λ K l.G l.z l.base l.metric l.density l.square

end Lift
end GR.Variation
