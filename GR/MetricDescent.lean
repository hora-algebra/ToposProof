import GR.ScalarDescent
import GR.InverseDescent

/-!
# The perfect pairing condition is local on a smooth open

At its generic point the pairing is perfect exactly when the matrix
of natural functions has an inverse. Local inverses glue uniquely,
including for empty charts.
-/
noncomputable section
namespace GR.Synthetic
open GR.Smooth Fan
variable {I : Type} [Fintype I] {U V : Domain I} {A : Stage}

def chartFrame (x : Pt U A) : Frame (X:=openSpace U) x I where
  basis := coords x
  linear _ c v i := combine_coords x c v i

variable [DecidableEq I]

theorem open_criterion (g : Bilinear (openSpace U)) (x : Pt U A) :
    AtMetric g x ↔ ∃ h, Metric (fun i j => Grid.read x (Tensor.matrix U g i j)) h :=
  Frame.criterion (chartFrame x) g _ (Bilinear.components g x) (chart_limits _ _)

theorem perfect_iff (g : Bilinear (openSpace U)) :
    IsMetric g ↔ ∃ h, Metric (Tensor.matrix U g) h := by
  constructor
  · intro m
    obtain ⟨h,k⟩ := (open_criterion g (genericPoint U)).mp (m _ _)
    have n := PerfectPairing.map k (smoothEquiv U).toRingHom
    have e : (fun i j => (smoothEquiv U).toRingHom
        (Grid.read (genericPoint U) (Tensor.matrix U g i j))) = Tensor.matrix U g :=
      funext fun i => funext fun j => (smoothEquiv U).apply_symm_apply (Tensor.matrix U g i j)
    rw [e] at n
    exact ⟨_,n⟩
  · rintro ⟨h,k⟩ B x
    exact (open_criterion g x).mpr ⟨_,PerfectPairing.map k (Grid.read x)⟩

theorem matrix_restrict (s : V.carrier ⊆ U.carrier) (g : Bilinear (openSpace U)) :
    Tensor.matrix V ((FieldKind.tensor Bool).cut s g) =
      fun i j => cutScalar s (Tensor.matrix U g i j) := rfl

theorem perfect_local {B : Type*} (A : Cover U B) (g : Bilinear (openSpace U))
    (h : ∀ b, IsMetric ((FieldKind.tensor Bool).cut (A.sub b) g)) : IsMetric g := by
  apply (perfect_iff g).mpr
  apply (OpenFamily.equalizer A).inverse
  intro b
  have m := (perfect_iff _).mp (h b)
  rw [matrix_restrict] at m
  exact m

namespace FieldKind

theorem glues_metric : metric.Glues := by
  classical
  intro I _ U V sub mem z h
  let A : Cover U (Point U) := ⟨V,sub,fun x => ⟨x,mem x⟩⟩
  let g := fun x => (z x : MetricTensor _).val
  have c : (tensor Bool).Agree V g := by
    intro x y
    exact congrArg Subtype.val (h x y)
  obtain ⟨t,ht,uniq⟩ := glues_tensor Bool V sub mem g c
  have m : IsMetric t := by
    apply perfect_local A
    intro x
    change IsMetric ((tensor Bool).cut (sub x) t)
    rw [ht]
    exact (z x : MetricTensor _).property
  refine ⟨(⟨t,m⟩ : MetricTensor (openSpace U)),fun x => Subtype.ext (ht x),?_⟩
  intro s hs
  exact Subtype.ext (uniq (s : MetricTensor _).val fun x => congrArg Subtype.val (hs x))

end FieldKind
end GR.Synthetic
