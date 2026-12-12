import GR.SmoothDual

/-!
# Limits of test algebras

Compatible families form a subring of the product. We use the real
reductions induced by all projections. This produces a limit in the
smooth stage category, even for diagrams with parallel arrows.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth

structure Diagram (J E : Type) where
  obj : J → Stage
  src : E → J
  dst : E → J
  hom : ∀ e, Arrow (obj (src e)) (obj (dst e))

namespace Diagram
variable {J E I : Type} [Fintype I] {U : Domain I} (F : Diagram J E)

def matching : Subring ((j : J) → (F.obj j).ring) where
  carrier := {x | ∀ e, (F.hom e).hom (x (F.src e)) = x (F.dst e)}
  zero_mem' _ := map_zero _
  one_mem' _ := map_one _
  add_mem' {_ _} hx hy e := (map_add _ _ _).trans (congrArg₂ (· + ·) (hx e) (hy e))
  neg_mem' {_} hx e := (map_neg _ _).trans (congrArg Neg.neg (hx e))
  mul_mem' {_ _} hx hy e := (map_mul _ _ _).trans (congrArg₂ (· * ·) (hx e) (hy e))

def project (j : J) : ↥F.matching →+* (F.obj j).ring where
  toFun x := x.val j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem joint {x y : ↥F.matching} (h : ∀ j, F.project j x = F.project j y) : x = y :=
  Subtype.ext (funext h)

abbrev base : Base where
  ring := ↥F.matching
  scalar := {
    toFun r := ⟨fun j => (F.obj j).scalar r, fun e => (F.hom e).real r⟩
    map_zero' := F.joint fun j => map_zero (F.obj j).scalar
    map_one' := F.joint fun j => map_one (F.obj j).scalar
    map_add' a b := F.joint fun j => map_add (F.obj j).scalar a b
    map_mul' a b := F.joint fun j => map_mul (F.obj j).scalar a b }
  faces := {p | ∃ j, ∃ q ∈ (F.obj j).faces, p = q.comp (F.project j)}

theorem proj_faces (j : J) : F.base.Reduction (F.obj j).toBase (F.project j) :=
  fun q hq => ⟨j,q,hq,rfl⟩

variable {x : I → F.base.ring}

theorem eval_match (hx : F.base.In U x) (f : Fn U) (e : E) :
    (F.hom e).hom ((F.obj (F.src e)).act (hx.map (F.proj_faces (F.src e))) f) =
      (F.obj (F.dst e)).act (hx.map (F.proj_faces (F.dst e))) f := by
  rw [Arrow.natural]
  have eq : (fun i => (F.hom e).hom (F.project (F.src e) (x i))) =
      fun i => F.project (F.dst e) (x i) := funext fun i => (x i).property e
  congr 2

def evalAll (hx : F.base.In U x) : Fn U →+* F.base.ring where
  toFun f := ⟨fun j => (F.obj j).act (hx.map (F.proj_faces j)) f, F.eval_match hx f⟩
  map_zero' := F.joint fun j => map_zero ((F.obj j).act (hx.map (F.proj_faces j)))
  map_one' := F.joint fun j => map_one ((F.obj j).act (hx.map (F.proj_faces j)))
  map_add' a b := F.joint fun j => map_add ((F.obj j).act (hx.map (F.proj_faces j))) a b
  map_mul' a b := F.joint fun j => map_mul ((F.obj j).act (hx.map (F.proj_faces j))) a b

theorem project_eval (hx : F.base.In U x) (f : Fn U) (j : J) :
    F.project j (F.evalAll hx f) = (F.obj j).act (hx.map (F.proj_faces j)) f := rfl

abbrev calculus : Calculus where
  toBase := F.base
  act := F.evalAll
  real hx r := F.joint fun j => (F.obj j).real (hx.map (F.proj_faces j)) r
  projections hx i := F.joint fun j => (F.obj j).projections (hx.map (F.proj_faces j)) i
  reduce hx _ hp f := by
    obtain ⟨j,q,hq,rfl⟩ := hp
    exact (F.obj j).reduce (hx.map (F.proj_faces j)) q hq f
  subst hx G _ f := F.joint fun j => (F.obj j).subst (hx.map (F.proj_faces j)) G
    ((F.obj j).maps (hx.map (F.proj_faces j)) G) f

theorem taylor : F.calculus.Taylor := by
  intro I _ _ U x hx t ht v f
  apply F.joint
  intro j
  have sq : F.project j t * F.project j t = 0 := by rw [← map_mul, ht, map_zero]
  change F.project j (F.evalAll (hx.move ht v) f) =
    F.project j (F.evalAll hx f + t * ∑ i, v i * F.evalAll hx (d i f))
  simp only [map_add, map_mul, map_sum]
  refine Eq.trans ?_ ((F.obj j).taylor (hx.map (F.proj_faces j)) _ sq (fun i => F.project j (v i)) f)
  refine (F.project_eval _ _ _).trans ?_
  congr 2

abbrev limit : Stage := ⟨F.calculus, F.taylor⟩

def leg (j : J) : Arrow F.limit (F.obj j) where
  hom := F.project j
  real _ := rfl
  faces := F.proj_faces j
  natural _ _ := rfl

variable {S : Stage}

structure Cone (F : Diagram J E) (S : Stage) where
  leg : ∀ j, Arrow S (F.obj j)
  comm : ∀ e, (F.hom e).comp (leg (F.src e)) = leg (F.dst e)

theorem comm (e : E) : (F.hom e).comp (F.leg (F.src e)) = F.leg (F.dst e) :=
  Arrow.ext fun a => a.property e

variable (c : F.Cone S)

def liftRing : S.ring →+* F.limit.ring where
  toFun x := ⟨fun j => (c.leg j).hom x, fun e =>
    congrArg (fun φ : Arrow S (F.obj (F.dst e)) => φ.hom x) (c.comm e)⟩
  map_zero' := F.joint fun j => map_zero (c.leg j).hom
  map_one' := F.joint fun j => map_one (c.leg j).hom
  map_add' a b := F.joint fun j => map_add (c.leg j).hom a b
  map_mul' a b := F.joint fun j => map_mul (c.leg j).hom a b

def lift : Arrow S F.limit where
  hom := F.liftRing c
  real r := F.joint fun j => (c.leg j).real r
  faces _ hp := by
    obtain ⟨j,q,hq,rfl⟩ := hp
    exact (c.leg j).faces q hq
  natural hx f := F.joint fun j => (c.leg j).natural hx f

theorem isLimit : ∃! φ : Arrow S F.limit, ∀ j, (F.leg j).comp φ = c.leg j := by
  refine ⟨F.lift c, fun _ => rfl, ?_⟩
  intro ψ h
  exact Arrow.ext fun x => F.joint fun j =>
    congrArg (fun a : Arrow S (F.obj j) => a.hom x) (h j)

end Diagram
end GR.Synthetic
