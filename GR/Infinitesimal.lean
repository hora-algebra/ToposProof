import GR.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# A model of the synthetic affine chart

At a stage A (a commutative algebra over the fixed base S), a scalar is an
element of A. An observable is natural in all stages, not an arbitrary function
on the underlying set of a single ring. The dual number algebra represents
a freely varying square-zero argument. Thus all infinitesimal calculations
below have ordinary, nontrivial set-theoretic semantics.
-/

namespace GR.SDG
open TrivSqZeroExt
open scoped DualNumber

structure Stage (S : Type) [CommRing S] where
  carrier : Type
  [ring : CommRing carrier]
  base : S →+* carrier

attribute [instance] Stage.ring
variable {S : Type} [CommRing S] {I : Type}

instance : CoeSort (Stage S) Type := ⟨Stage.carrier⟩

abbrev Stage.dual (A : Stage S) : Stage S :=
  ⟨A[ε], (inlHom A A).comp A.base⟩

def Stage.Over {A B : Stage S} (f : A →+* B) : Prop :=
  ∀ s, f (A.base s) = B.base s

/-- Algebra map induced by f on dual numbers. -/
def push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : A[ε] →+* B[ε] where
  toFun x := (f x.fst, f x.snd)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_add' x y := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' x y := TrivSqZeroExt.ext (map_mul f _ _) (by
    change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
    rw [map_add, map_mul, map_mul])

/-- Interchange the two independent square-zero parameters. -/
def flip (A : Type) [CommRing A] : A[ε][ε] →+* A[ε][ε] where
  toFun x := ((x.fst.fst, x.snd.fst), (x.fst.snd, x.snd.snd))
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := rfl
  map_mul' x y := by
    refine TrivSqZeroExt.ext (TrivSqZeroExt.ext rfl rfl) (TrivSqZeroExt.ext rfl ?_)
    change (x.fst.fst * y.snd.snd + x.fst.snd * y.snd.fst) +
        (x.snd.fst * y.fst.snd + x.snd.snd * y.fst.fst) =
      (x.fst.fst * y.snd.snd + x.snd.fst * y.fst.snd) +
        (x.fst.snd * y.snd.fst + x.snd.snd * y.fst.fst)
    ring

def observables (S I : Type) [CommRing S] :
    Subring ((A : Stage S) → (I → A) → A) where
  carrier := {F | ∀ (A B : Stage S) (f : A →+* B), Stage.Over (A:=A) (B:=B) f →
    ∀ x, f (F A x) = F B (f ∘ x)}
  zero_mem' := fun _ _ f _ _ => map_zero f
  one_mem' := fun _ _ f _ _ => map_one f
  add_mem' := by
    intro F G hF hG A B f hf x
    exact (map_add f _ _).trans (congrArg₂ (· + ·) (hF A B f hf x) (hG A B f hf x))
  mul_mem' := by
    intro F G hF hG A B f hf x
    exact (map_mul f _ _).trans (congrArg₂ (· * ·) (hF A B f hf x) (hG A B f hf x))
  neg_mem' := by
    intro F hF A B f hf x
    exact (map_neg f _).trans (congrArg Neg.neg (hF A B f hf x))

abbrev Obs (S I : Type) [CommRing S] := ↥(observables S I)

def coord (S : Type) [CommRing S] (i : I) : Obs S I :=
  ⟨fun _ x => x i, fun _ _ _ _ _ => rfl⟩

def const (I : Type) : S →+* Obs S I where
  toFun s := ⟨fun A _ => A.base s, fun _ _ _ hf _ => hf s⟩
  map_one' := Subtype.ext <| funext fun A => funext fun _ => map_one A.base
  map_zero' := Subtype.ext <| funext fun A => funext fun _ => map_zero A.base
  map_add' x y := Subtype.ext <| funext fun A => funext fun _ => map_add A.base x y
  map_mul' x y := Subtype.ext <| funext fun A => funext fun _ => map_mul A.base x y

instance [Nontrivial S] : Nontrivial (Obs S I) :=
  ⟨⟨0, 1, fun h => zero_ne_one (α:=S) <| congrArg
    (fun F : Obs S I => F.val ⟨S, RingHom.id S⟩ (fun _ => (0:S))) h⟩⟩

variable [DecidableEq I]

/-- The point x + ε eᵢ at the extended stage. -/
def jet (A : Stage S) (i : I) (x : I → A) : I → A.dual :=
  fun j => (x j, if i = j then (1 : A) else 0)

theorem push_jet {A B : Stage S} (f : A →+* B) (i : I) (x : I → A) :
    (push f) ∘ jet A i x = jet B i (f ∘ x) := by
  funext j
  refine TrivSqZeroExt.ext rfl ?_
  change f (if i = j then 1 else 0) = if i = j then 1 else 0
  split
  · exact map_one f
  · exact map_zero f

/-- The slope at the generic infinitesimal. -/
def deriv (i : I) (F : Obs S I) : Obs S I := by
  refine ⟨fun A x => snd (F.val A.dual (jet A i x)), ?_⟩
  intro A B f hf x
  have ho : Stage.Over (A:=A.dual) (B:=B.dual) (push f) :=
    fun s => TrivSqZeroExt.ext (hf s) (map_zero f)
  have h := F.property _ _ _ ho (jet A i x)
  rw [push_jet (A:=A) (B:=B)] at h
  exact congrArg snd h

theorem jet_base (F : Obs S I) (A : Stage S) (i : I) (x : I → A) :
    fst (F.val A.dual (jet A i x)) = F.val A x :=
  F.property A.dual A (fstHom A A A).toRingHom (fun _ => rfl) (jet A i x)

theorem flip_jet (A : Stage S) (i j : I) (x : I → A) :
    flip A ∘ jet A.dual j (jet A i x) = jet A.dual i (jet A j x) := by
  funext k
  by_cases h : i = k <;> by_cases h' : j = k <;>
    simp only [Function.comp_apply, jet, h, h', ite_true, ite_false] <;> rfl

theorem second_comm (i j : I) (F : Obs S I) :
    deriv i (deriv j F) = deriv j (deriv i F) := by
  refine Subtype.ext <| funext fun A => funext fun x => ?_
  have h := F.property A.dual.dual A.dual.dual (flip A) (fun _ => rfl)
      (jet A.dual j (jet A i x))
  rw [flip_jet] at h
  have he := congrArg (fun z : A[ε][ε] => z.snd.snd) h
  exact he

theorem partial_deriv : Partial (deriv (S:=S) (I:=I)) where
  add i F G := rfl
  mul i F G := by
    refine Subtype.ext <| funext fun A => funext fun x => ?_
    change snd (F.val A.dual (jet A i x) * G.val A.dual (jet A i x)) =
      snd (F.val A.dual (jet A i x)) * G.val A x +
        F.val A x * snd (G.val A.dual (jet A i x))
    rw [DualNumber.snd_mul, jet_base, jet_base, add_comm]
  comm := second_comm

theorem deriv_coord (i j : I) :
    deriv i (coord S j) = if i = j then 1 else 0 := by
  split
  · next h => subst j; exact Subtype.ext <| funext fun _ => funext fun _ => ite_eq_left rfl
  · next h => exact Subtype.ext <| funext fun _ => funext fun _ => ite_eq_right h

theorem deriv_const (i : I) (s : S) : deriv i (const I s) = 0 := rfl

/-! ## The Kock–Lawvere property at *each* stage

Over a stage A, a map D → R must also act at every A-algebra,
naturally under A-algebra homomorphisms. Testing only D(A) would not
give uniqueness when A is reduced.
-/
section KL

abbrev D (A : Type) [CommRing A] := {u : A // u * u = 0}

def D.map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : D A) : D B :=
  ⟨f u.val, by rw [← map_mul, u.property, map_zero]⟩

structure Curve (A : Type) [CommRing A] where
  val (B : Stage A) : D B → B
  natural (B C : Stage A) (f : B →+* C) (hf : Stage.Over (A:=B) (B:=C) f)
    (u : D B) : f (val B u) = val C (D.map f u)

variable {A : Type} [CommRing A]

abbrev generic (A : Type) [CommRing A] : Stage A := ⟨A[ε], inlHom A A⟩

def universal (A : Type) [CommRing A] : D A[ε] :=
  ⟨ε, DualNumber.eps_mul_eps⟩

def Curve.coeff (F : Curve A) : A[ε] := F.val (generic A) (universal A)

/-- The unique evaluation formula for a generic square-zero variable. -/
def specialize (B : Stage A) (u : D B) : A[ε] →+* B where
  toFun z := B.base z.fst + B.base z.snd * u.val
  map_zero' := by change B.base 0 + B.base 0 * u.val = 0; simp
  map_one' := by change B.base 1 + B.base 0 * u.val = 1; simp
  map_add' x y := by
    change B.base (x.fst + y.fst) + B.base (x.snd + y.snd) * u.val = _
    rw [map_add, map_add]
    ring
  map_mul' x y := by
    change B.base (x.fst * y.fst) + B.base (x.fst * y.snd + x.snd * y.fst) * u.val = _
    rw [map_add, map_mul, map_mul, map_mul]
    calc
      _ = B.base x.fst * B.base y.fst +
          (B.base x.fst * B.base y.snd + B.base x.snd * B.base y.fst) * u.val +
          B.base x.snd * B.base y.snd * (u.val * u.val) := by rw [u.property, mul_zero, add_zero]
      _ = _ := by ring

theorem Curve.expansion (F : Curve A) (B : Stage A) (u : D B) :
    F.val B u = B.base F.coeff.fst + B.base F.coeff.snd * u.val := by
  have h : Stage.Over (A:=generic A) (B:=B) (specialize B u) := by
    intro s
    change B.base s + B.base 0 * u.val = B.base s
    simp
  have he : D.map (specialize B u) (universal A) = u := by
    apply Subtype.ext
    change B.base 0 + B.base 1 * u.val = u.val
    simp
  have hn := F.natural (generic A) B _ h (universal A)
  rw [he] at hn
  exact hn.symm

theorem kock_lawvere (F : Curve A) :
    ∃! p : A × A, ∀ (B : Stage A) (u : D B),
      F.val B u = B.base p.1 + B.base p.2 * u.val := by
  refine ⟨(F.coeff.fst, F.coeff.snd), F.expansion, ?_⟩
  intro p hp
  have h := hp (generic A) (universal A)
  change F.coeff = inl p.1 + inl p.2 * (ε : A[ε]) at h
  have h₁ := congrArg fst h
  have h₂ := congrArg snd h
  apply Prod.ext
  · simpa using h₁.symm
  · simpa only [snd_add, DualNumber.snd_mul, fst_inl, snd_inl, DualNumber.snd_eps,
      DualNumber.fst_eps, zero_mul, mul_one, add_zero, zero_add] using h₂.symm
end KL

/-! ## Interpretation of the coordinate derivative -/

abbrev Stage.restrict (A : Stage S) (B : Stage A) : Stage S :=
  ⟨B.carrier, B.base.comp A.base⟩

def line (F : Obs S I) (A : Stage S) (x v : I → A) : Curve A where
  val B u := F.val (A.restrict B) (fun k => B.base (x k) + B.base (v k) * u.val)
  natural B C f hf u := by
    have h : Stage.Over (A:=A.restrict B) (B:=A.restrict C) f := fun s => hf (A.base s)
    refine (F.property (A.restrict B) (A.restrict C) f h _).trans ?_
    refine congrArg (F.val (A.restrict C)) ?_
    funext k
    change f (B.base (x k) + B.base (v k) * u.val) =
        C.base (x k) + C.base (v k) * f u.val
    rw [map_add, map_mul, hf, hf]

omit [DecidableEq I] in
theorem line_coeff (F : Obs S I) (A : Stage S) (x v : I → A) :
    (line F A x v).coeff = F.val A.dual (fun k => (x k, v k)) := by
  change F.val A.dual (fun k => inl (x k) + inl (v k) * (ε : A[ε])) = _
  refine congrArg (F.val A.dual) ?_
  funext k
  apply TrivSqZeroExt.ext
  · simp
  · simp only [snd_add, DualNumber.snd_mul, snd_mk, fst_inl, snd_inl, DualNumber.snd_eps,
      DualNumber.fst_eps, zero_mul, mul_one, add_zero, zero_add]

theorem taylor (F : Obs S I) (A : Stage S) (x : I → A) (i : I)
    (B : Stage A) (u : D B) :
    F.val (A.restrict B) (fun k => B.base (x k) + if i = k then u.val else 0) =
      B.base (F.val A x) + B.base ((deriv i F).val A x) * u.val := by
  let v : I → A := fun k => if i = k then 1 else 0
  have h := (line F A x v).expansion B u
  have hc : (line F A x v).coeff = F.val A.dual (jet A i x) := line_coeff F A x v
  rw [hc, jet_base] at h
  refine Eq.trans ?_ h
  refine congrArg (F.val (A.restrict B)) ?_
  funext k
  change B.base (x k) + (if i = k then u.val else 0) =
    B.base (x k) + B.base (if i = k then 1 else 0) * u.val
  split <;> simp

end GR.SDG
