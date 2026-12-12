import GR.MaximalEvolution
import GR.ChartConnector

/-!
# A maximal geodesic inside a smooth coordinate domain

For an arbitrary connection on an open chart, the geodesic spray is
smooth on its tangent bundle. Every initial position and velocity
determine a unique maximal affinely parametrized geodesic in that chart.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth GR.Evolution GR.PerfectPairing Set
open scoped ContDiff
variable {I : Type} [Fintype I] {U : Domain I} {J : Set ℝ}

abbrev Vec (I : Type) := I → ℝ
abbrev Symbols (U : Domain I) := I → I → I → Functions U

def value (f : Functions U) : Vec I → ℝ := extFn ((smoothEquiv U).symm f).val
theorem value_smooth (f : Functions U) : ContDiffOn ℝ ∞ (value f) U.carrier :=
  smooth ((smoothEquiv U).symm f)

def force (Γ : Symbols U) (x v w : Vec I) (k : I) : ℝ :=
  -gram (fun i j => value (Γ k i j) x) v w

def phase (U : Domain I) : Set (Vec I × Vec I) := Prod.fst ⁻¹' U.carrier

def spray (Γ : Symbols U) (z : Vec I × Vec I) : Vec I × Vec I :=
  (z.2,force Γ z.1 z.2 z.2)

theorem spray_smooth (Γ : Symbols U) : ContDiffOn ℝ ∞ (spray Γ) (phase U) := by
  refine contDiffOn_snd.prodMk (contDiffOn_pi.mpr fun k => ?_)
  have p : ContDiffOn ℝ ∞ (@Prod.snd (Vec I) (Vec I)) (phase U) := contDiffOn_snd
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((contDiffOn_pi.mp p i).mul (contDiffOn_pi.mp p j)).mul
      ((value_smooth (Γ k i j)).comp contDiffOn_fst fun _ h => h)).neg

def Geodesic (Γ : Symbols U) (J : Set ℝ) (x v : ℝ → Vec I) : Prop :=
  ∀ t ∈ J, x t ∈ U.carrier ∧ HasDerivAt x (v t) t ∧ HasDerivAt v (force Γ (x t) (v t) (v t)) t

variable {Γ : Symbols U} {x v : ℝ → Vec I}

theorem Geodesic.solves (g : Geodesic Γ J x v) :
    Solves (phase U) (spray Γ) J (fun t => (x t,v t)) :=
  fun t ht => ⟨(g t ht).1,(g t ht).2.1.prodMk (g t ht).2.2⟩

theorem Geodesic.smooth (g : Geodesic Γ J x v) (o : IsOpen J) :
    ContDiffOn ℝ ∞ x J ∧ ContDiffOn ℝ ∞ v J :=
  let h := g.solves.smooth (spray_smooth Γ) o
  ⟨h.fst,h.snd⟩

theorem Geodesic.unique (g : Geodesic Γ J x v) {y w : ℝ → Vec I}
    (h : Geodesic Γ J y w) (o : IsOpen J) (c : IsPreconnected J) {a : ℝ}
    (m : a ∈ J) (e : x a = y a) (d : v a = w a) : EqOn x y J ∧ EqOn v w J :=
  let r := g.solves.unique h.solves (spray_smooth Γ) (U.isOpen.preimage continuous_fst)
    o c m (Prod.ext e d)
  ⟨fun _ ht => congrArg Prod.fst (r ht),fun _ ht => congrArg Prod.snd (r ht)⟩

theorem maximal_geodesic (Γ : Symbols U) (a : ℝ) (p : Point U) (q : Vec I) :
    ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ a ∈ J ∧
      ∃ x v : ℝ → Vec I, x a = p.val ∧ v a = q ∧ Geodesic Γ J x v ∧
        ∀ (L : Set ℝ), IsOpen L → IsPreconnected L → a ∈ L →
          ∀ y w, y a = p.val → w a = q → Geodesic Γ L y w →
            L ⊆ J ∧ EqOn x y L ∧ EqOn v w L := by
  obtain ⟨D,o,c,m,u,e,h,_,full⟩ := maximal (spray_smooth Γ)
    (U.isOpen.preimage continuous_fst) a (p.val,q) p.property
  refine ⟨D,o,c,m,fun t => (u t).1,fun t => (u t).2,congrArg Prod.fst e,congrArg Prod.snd e,
    fun t ht => ⟨(h t ht).1,fst_deriv (h t ht).2,snd_deriv (h t ht).2⟩,?_⟩
  intro L op k b y w hy hw g
  obtain ⟨sub,r⟩ := full L op k b _ (Prod.ext hy hw) g.solves
  exact ⟨sub,fun _ ht => congrArg Prod.fst (r ht),fun _ ht => congrArg Prod.snd (r ht)⟩

end GR.Synthetic.Motion
