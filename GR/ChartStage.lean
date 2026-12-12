import GR.SmoothStage

/-!
# Smooth chart stages represent their generalized points

The evaluation at the generic tuple of a smooth open determines all of
its natural scalar observables. In particular these observables include
non-polynomial smooth functions. Empty open sets are allowed.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth

variable {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J}

abbrev chartBase (U : Domain I) : Base where
  ring := Fn U
  scalar := C U
  faces := Set.range eval

def asMap {x : J → Fn U} (hx : (chartBase U).In V x) : Map U V where
  fn t j := extFn (x j).val t
  smooth := contDiffOn_pi.mpr fun j => smooth (x j)
  into := by
    intro t ht
    have h := hx (eval ⟨t,ht⟩) ⟨⟨t,ht⟩, rfl⟩
    change (fun j => extFn (x j).val (⟨t,ht⟩ : Point U).val) ∈ V.carrier
    have e : (fun j => extFn (x j).val t) = fun j => eval (⟨t,ht⟩ : Point U) (x j) :=
      funext fun j => ext_val (x j).val ⟨t,ht⟩
    rw [e]
    exact h

theorem asMap_eval {x : J → Fn U} (hx : (chartBase U).In V x) (t : Point U) (j : J) :
    ((asMap hx).atPt t).val j = eval t (x j) := ext_val (x j).val t

theorem asMap_coord {x : J → Fn U} (hx : (chartBase U).In V x) (j : J) :
    (asMap hx).pullback (coord V j) = x j := by
  apply GR.Smooth.ext
  intro t
  rw [Map.pull_apply]
  exact asMap_eval hx t j

abbrev chartCalculus (U : Domain I) : Calculus where
  toBase := chartBase U
  act hx := (asMap hx).pullback
  real hx r := (asMap hx).pull_C r
  projections hx j := asMap_coord hx j
  reduce hx p hp f := by
    obtain ⟨t,rfl⟩ := hp
    rw [Map.pull_apply]
    refine congrArg (fun a => eval a f) ?_
    exact Subtype.ext (funext (asMap_eval hx t))
  subst hx F hy f := by
    apply GR.Smooth.ext
    intro t
    rw [Map.pull_apply, Map.pull_apply, Map.pull_apply]
    refine congrArg (fun a => eval a f) ?_
    apply Subtype.ext
    funext j
    rw [asMap_eval hy, Map.pull_apply, F.pull_apply]
    rfl

theorem chart_taylor (U : Domain I) : (chartCalculus U).Taylor := by
  intro J _ _ V x hx t ht v f
  have e : t = 0 := by
    apply GR.Smooth.ext
    intro y
    rw [map_zero]
    exact mul_self_eq_zero.mp (by rw [← map_mul, ht, map_zero])
  subst t
  simp only [zero_mul, add_zero]

abbrev chartStage (U : Domain I) : Stage :=
  ⟨chartCalculus U, chart_taylor U⟩

theorem generic (U : Domain I) : (chartStage U).In U (coord U) := by
  intro p hp
  obtain ⟨t,rfl⟩ := hp
  exact t.property

theorem act_generic (f : Fn U) : (chartStage U).act (generic U) f = f := by
  apply GR.Smooth.ext
  intro t
  exact (chartStage U).reduce (generic U) (eval t) ⟨t,rfl⟩ f

/-- An admissible tuple at any stage gives a substitution from the generic chart. -/
def classify {S : Stage} {x : I → S.ring} (hx : S.In U x) : Arrow (chartStage U) S where
  hom := S.act hx
  real := S.real hx
  faces p hp := by
    refine ⟨⟨_, hx p hp⟩, ?_⟩
    exact RingHom.ext fun f => (S.reduce hx p hp f).symm
  natural {J} _ {V} {y} hy f := by
    change S.act hx ((asMap hy).pullback f) = _
    have eq (j : J) := asMap_coord hy j
    have hv := S.subst hx (asMap hy) (S.maps hx (asMap hy)) f
    convert hv using 1
    simp only [eq]

def tuple {S : Stage} (φ : Arrow (chartStage U) S) : I → S.ring :=
  fun i => φ.hom (coord U i)

theorem tuple_in {S : Stage} (φ : Arrow (chartStage U) S) : S.In U (tuple φ) :=
  (generic U).map φ.faces

theorem classify_tuple {S : Stage} (φ : Arrow (chartStage U) S) : classify (tuple_in φ) = φ := by
  apply Arrow.ext
  intro f
  have e := φ.natural (generic U) f
  rw [act_generic] at e
  exact e.symm

/-- Hom out of a chart stage is precisely its tuple functor. -/
def represent (U : Domain I) (S : Stage) :
    Arrow (chartStage U) S ≃ {x : I → S.ring // S.In U x} where
  toFun φ := ⟨tuple φ, tuple_in φ⟩
  invFun x := classify x.property
  left_inv := classify_tuple
  right_inv x := Subtype.ext (funext (S.projections x.property))

end GR.Synthetic
