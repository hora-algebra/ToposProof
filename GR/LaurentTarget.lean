import GR.VacuumScalar

/-! Target functors which detect equality after inverting a free variable.
This generalizes the scalar argument, with an explicit injectivity assumption.
In particular, one may take the functor of points of any affine scheme. -/
namespace GR.Wave
open SDG Polynomial

structure LaurentTarget where
  obj (S : Type) [CommRing S] : Type
  map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) : obj S → obj T
  ident {S : Type} [CommRing S] (a : obj S) : map (RingHom.id S) a = a
  comp {S T U : Type} [CommRing S] [CommRing T] [CommRing U]
    (f : S →+* T) (g : T →+* U) (a : obj S) : map g (map f a) = map (g.comp f) a
  detect (S : Type) [CommRing S] :
    Function.Injective (map (toLaurent : S[X] →+* LaurentPolynomial S))

def LaurentTarget.affine (A : Type) [CommRing A] : LaurentTarget where
  obj S := A →+* S
  map f p := f.comp p
  ident _ := rfl
  comp _ _ _ := rfl
  detect := by
    intro S _ p q h
    apply RingHom.ext
    intro a
    exact toLaurent_injective (DFunLike.congr_fun h a)

def LaurentTarget.scalar : LaurentTarget where
  obj S := S
  map f := f
  ident _ := rfl
  comp _ _ _ := rfl
  detect := by
    intro S _ p q h
    exact toLaurent_injective h

structure VacuumRule (R : Type) [CommRing R] (D : LaurentTarget) where
  value {S : Type} [CommRing S] (i : R →+* S) (P : Obs S (Fin 3)) (x : Fin 4 → S)
    (hP : Harmonic P) : D.obj S
  natural {S T : Type} [CommRing S] [CommRing T] (i : R →+* S) (f : S →+* T)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) (hP : Harmonic P) :
    D.map f (value i P x hP) = value (f.comp i) (baseChange (Fin 3) f P) (f ∘ x) (hP.base f)
  isometry {S : Type} [CommRing S] (i : R →+* S) (P Q : Obs S (Fin 3)) (x : Fin 4 → S)
    (hP : Harmonic P) (hQ : Harmonic Q) (G H : Fin 4 → Obs S (Fin 4))
    (hg : ∀ j, substMap G (H j) = coord S j)
    (hh : ∀ j, substMap H (G j) = coord S j)
    (iso : pull (substMap G) (jacobian G) (g (liftH P)) = g (liftH Q)) :
      value i Q x hQ = value i P (fun j => evalAt x (G j)) hP

variable {D : LaurentTarget} {R S : Type} [CommRing R] [CommRing S]

theorem VacuumRule.congr (F : VacuumRule R D) {i j : R →+* S} {P Q : Obs S (Fin 3)}
    {x y : Fin 4 → S} {hP : Harmonic P} {hQ : Harmonic Q}
    (a : i = j) (b : P = Q) (c : x = y) : F.value i P x hP = F.value j Q y hQ := by
  subst j Q y
  rfl

theorem VacuumRule.boost_invariant (F : VacuumRule R D) (i : R →+* S)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) (hP : Harmonic P) (u : Sˣ) :
    F.value i (deform P x (u:S)) x (hP.deform x u) = F.value i P x hP := by
  rw [F.isometry i _ _ x hP _ _ _ (boost_inverse u x)
    (by simpa only [inv_inv] using boost_inverse u⁻¹ x) (boost_profile P x u)]
  exact F.congr rfl rfl (funext fun j => boost_fixed u x (coord S j))

theorem VacuumRule.at_flat (F : VacuumRule R D) (i : R →+* S)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) (hP : Harmonic P) :
    F.value i P x hP = F.value i 0 x harmonic_zero := by
  let C' : S →+* S[X] := Polynomial.C
  let π := evalRingHom (0 : S)
  let Q := baseChange (Fin 3) C' P
  let y := C' ∘ x
  let j := C'.comp i
  have hQ : Harmonic Q := hP.base C'
  have unitX : IsUnit (toLaurent (X : S[X])) := by
    rw [toLaurent_X]
    exact LaurentPolynomial.isUnit_T 1
  obtain ⟨u, hu⟩ := unitX
  have h : F.value j (deform Q y X) y (hQ.deform y X) = F.value j Q y hQ := by
    apply D.detect S
    rw [F.natural, F.natural]
    refine Eq.trans ?_ (F.boost_invariant _ _ _ (hQ.base toLaurent) u)
    exact F.congr rfl (by rw [deform_base, hu]) rfl
  have spec := congrArg (D.map π) h
  have pc : π.comp C' = RingHom.id S := by
    ext a
    simp [π,C']
  have pj : π.comp j = i := by
    change (π.comp C').comp i = i
    rw [pc]
    rfl
  have py : π ∘ y = x := by
    change (π.comp C') ∘ x = x
    rw [pc]
    rfl
  have pq : baseChange (Fin 3) π Q = P := by
    change baseChange (Fin 3) (π.comp C') P = P
    rw [pc]
    rfl
  rw [F.natural, F.natural] at spec
  refine (F.congr pj.symm pq.symm py.symm).trans (spec.symm.trans ?_)
  exact F.congr pj (by rw [deform_base, show π X = 0 by simp [π], deform_zero]) py

/-- Degeneration at the marked point, followed by a translation of the
flat metric, proves constancy without a bound on differential order. -/
theorem VacuumRule.constant (F : VacuumRule R D) (i : R →+* S)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) (hP : Harmonic P) :
    F.value i P x hP = D.map i (F.value (RingHom.id R) 0 0 harmonic_zero) := by
  have rev : ∀ j, substMap (shift (-x)) (shift x j) = coord S j := by
    simpa only [neg_neg] using shift_inverse (-x)
  have iso : pull (substMap (shift x)) (jacobian (shift x)) (g (liftH 0)) = g (liftH 0) := by
    simpa [liftH, family] using shift_flat x
  have trans := F.isometry i 0 0 0 harmonic_zero harmonic_zero _ _ (shift_inverse x) rev iso
  have p : (fun j => evalAt 0 (shift x j)) = x := by
    funext j
    change (0 : S) + x j = x j
    exact zero_add _
  rw [p] at trans
  rw [F.at_flat, ← trans, F.natural]
  exact F.congr rfl (map_zero _).symm (funext fun _ => (map_zero i).symm)

def VacuumRule.ofBase (r : D.obj R) : VacuumRule R D where
  value i _ _ _ := D.map i r
  natural i f _ _ _ := D.comp i f r
  isometry _ _ _ _ _ _ _ _ _ _ _ := rfl

theorem VacuumRule.unique_base (F : VacuumRule R D) :
    ∃! r : D.obj R, ∀ (T : Type) [CommRing T] (i : R →+* T) (P : Obs T (Fin 3)) (x : Fin 4 → T)
      (hP : Harmonic P), F.value i P x hP = D.map i r := by
  refine ⟨F.value (RingHom.id R) 0 0 harmonic_zero, fun _ _ i P x hP => F.constant i P x hP, ?_⟩
  intro r hr
  exact (D.ident r).symm.trans (hr R (RingHom.id R) 0 0 harmonic_zero).symm

end GR.Wave
