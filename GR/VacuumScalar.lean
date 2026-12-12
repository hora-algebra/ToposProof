import GR.Harmonic

/-! Natural observables defined only on pointed vacuum profiles. -/
namespace GR.Wave
open SDG Polynomial

/-- The argument hP ensures that values are requested only on vacuum
profiles. No field equations are required away from that subfamily. -/
structure VacuumScalar (R : Type) [CommRing R] where
  value {S : Type} [CommRing S] (i : R →+* S) (P : Obs S (Fin 3)) (x : Fin 4 → S)
    (hP : Harmonic P) : S
  natural {S T : Type} [CommRing S] [CommRing T] (i : R →+* S) (f : S →+* T)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) (hP : Harmonic P) :
    f (value i P x hP) = value (f.comp i) (baseChange (Fin 3) f P) (f ∘ x) (hP.base f)
  isometry {S : Type} [CommRing S] (i : R →+* S) (P Q : Obs S (Fin 3)) (x : Fin 4 → S)
    (hP : Harmonic P) (hQ : Harmonic Q) (G H : Fin 4 → Obs S (Fin 4))
    (hg : ∀ j, substMap G (H j) = coord S j)
    (hh : ∀ j, substMap H (G j) = coord S j)
    (iso : pull (substMap G) (jacobian G) (g (liftH P)) = g (liftH Q)) :
      value i Q x hQ = value i P (fun j => evalAt x (G j)) hP

variable {R S : Type} [CommRing R] [CommRing S]

theorem VacuumScalar.congr (F : VacuumScalar R) {i j : R →+* S} {P Q : Obs S (Fin 3)}
    {x y : Fin 4 → S} {hP : Harmonic P} {hQ : Harmonic Q}
    (a : i = j) (b : P = Q) (c : x = y) : F.value i P x hP = F.value j Q y hQ := by
  subst j Q y
  rfl

theorem VacuumScalar.boost_invariant (F : VacuumScalar R) (i : R →+* S)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) (hP : Harmonic P) (u : Sˣ) :
    F.value i (deform P x (u:S)) x (hP.deform x u) = F.value i P x hP := by
  rw [F.isometry i _ _ x hP _ _ _ (boost_inverse u x)
    (by simpa only [inv_inv] using boost_inverse u⁻¹ x) (boost_profile P x u)]
  exact F.congr rfl rfl (funext fun j => boost_fixed u x (coord S j))

theorem VacuumScalar.at_flat (F : VacuumScalar R) (i : R →+* S)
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
    apply toLaurent_injective
    rw [F.natural, F.natural]
    refine Eq.trans ?_ (F.boost_invariant _ _ _ (hQ.base toLaurent) u)
    exact F.congr rfl (by rw [deform_base, hu]) rfl
  have spec := congrArg π h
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
theorem VacuumScalar.constant (F : VacuumScalar R) (i : R →+* S)
    (P : Obs S (Fin 3)) (x : Fin 4 → S) (hP : Harmonic P) :
    F.value i P x hP = i (F.value (RingHom.id R) 0 0 harmonic_zero) := by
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

def VacuumScalar.ofBase (r : R) : VacuumScalar R where
  value i _ _ _ := i r
  natural _ _ _ _ _ := rfl
  isometry _ _ _ _ _ _ _ _ _ _ _ := rfl

theorem VacuumScalar.unique_base (F : VacuumScalar R) :
    ∃! r : R, ∀ (T : Type) [CommRing T] (i : R →+* T) (P : Obs T (Fin 3)) (x : Fin 4 → T)
      (hP : Harmonic P), F.value i P x hP = i r := by
  refine ⟨F.value (RingHom.id R) 0 0 harmonic_zero, fun _ _ i P x hP => F.constant i P x hP, ?_⟩
  intro r hr
  exact (hr R (RingHom.id R) 0 0 harmonic_zero).symm

end GR.Wave
