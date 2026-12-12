import GR.OpenEinstein
import GR.LorentzDensity

/-!
# Lorentz metrics and timelike fields from real tests

An orthonormal frame is enough to test the signature, without a separate
inverse calculation. A timelike field need not be normalized.
-/
noncomputable section
namespace GR.Synthetic.Patch
open GR.Smooth Fan PerfectPairing Cubical
variable {U : Domain Four} {g h : Four → Four → Functions U}

theorem signature_of_map (b : Four × Four → ℝ) (L : (Four → ℝ) →ₗ[ℝ] (Four → ℝ))
    (e : ∀ v w, gram (fun i j => b (i,j)) (L v) (L w) = minkowski v w) :
    Signature b := by
  have inj : Function.Injective L := by
    intro v w eq
    exact minkowski_injective fun t => by rw [← e, ← e, eq]
  exact ⟨LinearEquiv.ofBijective L ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩,e⟩

theorem reductions {n : ℕ} {V : Domain (Fin n)} {K : Type} (f : K → Functions V)
    (Q : (K → ℝ) → Prop) :
    (∀ x : Point V, Q (fun i => sample x (f i))) ↔
    (∀ (A : Stage) (x : Pt V A) (p : A.ring →+* ℝ), p ∈ A.faces →
      Q (fun i => p (Grid.read x (f i)))) := by
  have e := face_test (U:=V) (fun i => (smoothEquiv V).symm (f i)) Q
  simp only [RingEquiv.apply_symm_apply] at e
  exact e

theorem lorentz_iff : LorentzSignature (pair g) ↔ LorentzChart g := by
  rw [LorentzChart,reductions (fun ij : Four × Four => g ij.1 ij.2) Signature]
  exact forall_congr' fun A => forall_congr' fun x => forall_congr' fun p => forall_congr' fun hp =>
    signature_criterion (chartFrame x) _ _ (value g x) p hp (chart_limits U _)

def vector (v : Four → Functions U) : VectorField (openSpace U) :=
  (VectorField.components U).symm v

theorem gram_value (v w : Four → Functions U) {A : Stage} (x : Pt U A) :
    (pair g).value ((vector v).value x) ((vector w).value x) =
      Grid.read x (gram g v w) := by
  rw [value]
  simp only [gram,map_sum,map_mul]
  rfl

theorem observer_iff {v : Four → Functions U} :
    Observer (pair g) (vector v) ↔ ∀ x : Point U, sample x (gram g v v) < 0 := by
  unfold Observer
  simp only [gram_value]
  exact (reductions (fun _ : Unit => gram g v v) (fun f => f () < 0)).symm

def solution (m : Metric g h) (sig : LorentzChart g) (v : Four → Functions U)
    (obs : ∀ x : Point U, sample x (gram g v v) < 0)
    (Λ κ : Functions U) (t : Four → Four → Functions U)
    (eq : Field g h (Ric g h) t (half (openSpace U)) Λ κ) :
    EinsteinSpacetimes Λ κ (pair t) :=
  ⟨⟨metric m,vector v⟩,lorentz_iff.mpr sig,observer_iff.mpr obs,(einstein_iff m _ _ _).mpr eq⟩

end GR.Synthetic.Patch
