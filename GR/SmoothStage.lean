import GR.SmoothMap

/-!
# Test algebras for smooth, open charts

A stage has a real algebra, a family of real reductions, and operations
for smooth functions on open sets. A tuple lies over an open set when all
its reductions do. Evaluation respects smooth substitution. We keep the
Taylor condition separate, so that it can be proved for the examples.

The category uses algebra arrows (extensions of context). Spaces of points
are covariant in these arrows.
-/

noncomputable section
namespace GR.Synthetic
open GR.Smooth

structure Base where
  ring : Type
  [inst : CommRing ring]
  scalar : ℝ →+* ring
  faces : Set (ring →+* ℝ)

attribute [instance] Base.inst

variable {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J}

def Base.In (A : Base) (U : Domain I) (x : I → A.ring) : Prop :=
  ∀ p ∈ A.faces, (fun i => p (x i)) ∈ U.carrier

def Base.Reduction (A B : Base) (φ : A.ring →+* B.ring) : Prop :=
  ∀ p ∈ B.faces, p.comp φ ∈ A.faces

theorem Base.In.map {A B : Base} {φ : A.ring →+* B.ring} {x : I → A.ring}
    (h : A.In U x) (r : A.Reduction B φ) : B.In U (fun i => φ (x i)) :=
  fun p hp => h _ (r p hp)

theorem Base.In.move {A : Base} {x : I → A.ring} (h : A.In U x)
    {t : A.ring} (ht : t*t = 0) (v : I → A.ring) :
    A.In U (fun i => x i + t * v i) := by
  intro p hp
  have e : p t = 0 := mul_self_eq_zero.mp (by rw [← map_mul, ht, map_zero])
  simpa only [map_add, map_mul, e, zero_mul, add_zero] using h p hp

theorem Base.halve (A : Base) {z : A.ring} (e : z + z = 0) : z = 0 := by
  have h : A.scalar (1/2) + A.scalar (1/2) = 1 := by
    rw [← map_add, show (1/2 : ℝ) + 1/2 = 1 by norm_num, map_one]
  calc
    z = (A.scalar (1/2) + A.scalar (1/2)) * z := by rw [h, one_mul]
    _ = A.scalar (1/2) * (z+z) := by ring
    _ = 0 := by rw [e, mul_zero]

/-- A smooth functional calculus. Its substitution law is deliberately
expressed using any witness of membership in the target open. -/
structure Calculus extends Base where
  act {I : Type} [Fintype I] {U : Domain I} {x : I → ring} :
    toBase.In U x → Fn U →+* ring
  real {I : Type} [Fintype I] {U : Domain I} {x : I → ring}
    (hx : toBase.In U x) (r : ℝ) : act hx (C U r) = scalar r
  projections {I : Type} [Fintype I] {U : Domain I} {x : I → ring}
    (hx : toBase.In U x) (i : I) : act hx (coord U i) = x i
  reduce {I : Type} [Fintype I] {U : Domain I} {x : I → ring}
    (hx : toBase.In U x) (p : ring →+* ℝ) (hp : p ∈ faces) (f : Fn U) :
    p (act hx f) = eval ⟨_, hx p hp⟩ f
  subst {I J : Type} [Fintype I] [Fintype J] {U : Domain I} {V : Domain J} {x : I → ring}
    (hx : toBase.In U x) (F : Map U V)
    (hy : toBase.In V (fun j => act hx (F.pullback (coord V j)))) (f : Fn V) :
    act hx (F.pullback f) = act hy f

variable {A : Calculus} {x : I → A.ring}

theorem Calculus.maps (A : Calculus) {x : I → A.ring} (hx : A.In U x) (F : Map U V) :
    A.In V (fun j => A.act hx (F.pullback (coord V j))) := by
  intro p hp
  simp only [A.reduce hx p hp, F.pull_apply]
  exact F.into (hx p hp)

def Calculus.Taylor (A : Calculus) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {U : Domain I} {x : I → A.ring}
    (hx : A.In U x) (t : A.ring) (ht : t*t = 0) (v : I → A.ring) (f : Fn U),
    A.act (hx.move ht v) f = A.act hx f + t * ∑ i, v i * A.act hx (d i f)

structure Stage extends Calculus where
  taylor : toCalculus.Taylor

/-- Smooth extension of context. -/
structure Arrow (A B : Stage) where
  hom : A.ring →+* B.ring
  real (r : ℝ) : hom (A.scalar r) = B.scalar r
  faces : A.Reduction B.toBase hom
  natural {I : Type} [Fintype I] {U : Domain I} {x : I → A.ring}
    (hx : A.In U x) (f : Fn U) : hom (A.act hx f) = B.act (hx.map faces) f

namespace Arrow
variable {S T W : Stage}

def id (S : Stage) : Arrow S S where
  hom := RingHom.id _
  real _ := rfl
  faces _ hp := hp
  natural _ _ := rfl

def comp (g : Arrow T W) (f : Arrow S T) : Arrow S W where
  hom := g.hom.comp f.hom
  real r := by rw [RingHom.comp_apply, f.real, g.real]
  faces p hp := f.faces _ (g.faces p hp)
  natural hx a := by rw [RingHom.comp_apply, f.natural, g.natural]

@[ext] theorem ext {f g : Arrow S T} (h : ∀ x, f.hom x = g.hom x) : f = g := by
  cases f
  cases g
  congr
  exact RingHom.ext h

end Arrow
end GR.Synthetic
