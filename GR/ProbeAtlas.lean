import GR.MetricDescent
import GR.VectorTransfer

/-!
# Descent from the canonical probes of a manifold

The images of parameter opens in the glued presentation admit a common
chart representative by applying the map at the generic point. Thus
matching the two legs of each chart overlap suffices for descent along
all probes.
-/
noncomputable section
namespace GR.Synthetic.Spacetime
open GR.Smooth GR.Smooth.Manifold
open scoped ContDiff _root_.Manifold

variable {I : Type} [Fintype I] {M : Type} [TopologicalSpace M] [ChartedSpace (I → ℝ) M]
  [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]

variable (I)
def preferred (p : M) : Probe (Smooth.Manifold.patch I p) (glued I M) :=
  ⟨into I p, push_bijective⟩

def firstProbe (p q : M) : Probe (common I p q) (chartSpace I p) :=
  .inc (subset I p q)

def nextProbe (p q : M) : Probe (common I p q) (chartSpace I q) := by
  have eq : (into I q).comp (other I p q) = (into I p).comp (leg I p q) :=
    Morph.ext fun _ z => (joined z).symm
  refine ⟨other I p q,Etale.cancel (preferred I q).etale ?_⟩
  change Etale ((into I q).comp (other I p q))
  rw [eq]
  exact Etale.comp (preferred I p).etale (firstProbe I p q).etale

theorem same_probe (p q : M) :
    (preferred I p).pre (firstProbe I p q) = (preferred I q).pre (nextProbe I p q) :=
  Probe.ext (Morph.ext fun _ x => joined x)

variable {I}

theorem factors {J : Type} [Fintype J] {U : Domain J} (f : Probe U (glued I M)) :
    ∃ (p : M) (c : Probe U (chartSpace I p)), (preferred I p).pre c = f := by
  obtain ⟨p,c,h⟩ := probe_chart f.map
  have e : Etale ((into I p).comp c) := by rw [h]; exact f.etale
  exact ⟨p,⟨c, Etale.cancel (preferred I p).etale e⟩,Probe.ext h⟩

variable (I M) (P : FieldKind)

def AtlasDescent : Prop :=
  ∀ (z : ∀ p : M, P.obj (chartSpace I p)),
    (∀ p q : M, P.onProbe (firstProbe I p q) (z p) = P.onProbe (nextProbe I p q) (z q)) →
    ∃! t : P.obj (glued I M), ∀ p : M, P.test (glued_fans I M) (preferred I p) t = z p

theorem descent (d : AtlasDescent I M P) : P.Descends (glued_fans I M) := by
  intro z h
  let c := fun p : M => z (preferred I p)
  have matchC (p q : M) : P.onProbe (firstProbe I p q) (c p) = P.onProbe (nextProbe I p q) (c q) := by
    unfold c
    rw [h,h,same_probe]
  obtain ⟨t,ht,uniq⟩ := d c matchC
  refine ⟨t,?_,fun w hw => uniq w (fun p => hw (preferred I p))⟩
  intro J _ U f
  obtain ⟨p,r,rfl⟩ := factors f
  rw [← P.test_pre,ht]
  exact h _ _

theorem ready (g : P.Glues) (d : AtlasDescent I M P) : P.Ready (glued_fans I M) :=
  ⟨g,descent I M P d,probe_separated I M⟩

open FieldKind

theorem scalar_descent : AtlasDescent I M scalar := by
  intro z h
  let a := fun p : M => scalarMaps (chartSpace I p) (z p)
  have c : CompatibleMaps a := by
    intro p q A x
    exact congrArg (fun t : Scalar (intersection I p q) => t.val A x) (h p q)
  refine ⟨(scalarMaps _).symm (descend a c),fun _ => rfl,?_⟩
  intro t ht
  apply (scalarMaps (glued I M)).injective
  apply hom_ext
  intro p
  exact congrArg (scalarMaps (chartSpace I p)) (ht p)

theorem tensor_descent (K : Type) [Fintype K] [DecidableEq K] : AtlasDescent I M (tensor K) := by
  intro z h
  have c : Consistent (I:=I) (M:=M) (K:=K) z := fun p q => h p q
  refine ⟨glueTensor z c,glue_local z c,?_⟩
  intro t ht
  apply (tensorDescent I M K).injective
  exact Subtype.ext (funext fun p => (ht p).trans (glue_local z c p).symm)

theorem scalars_ready : scalar.Ready (glued_fans I M) :=
  ready I M _ glues_scalar (scalar_descent I M)

theorem tensors_ready (K : Type) [Fintype K] [DecidableEq K] :
    (tensor K).Ready (glued_fans I M) :=
  ready I M _ (glues_tensor K) (tensor_descent I M K)

end GR.Synthetic.Spacetime
