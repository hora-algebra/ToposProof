import GR.Basic

namespace GR.Partial
variable {A : Type*} {I : Type*} [CommRing A] {d : I → A → A}

def additive (hd : Partial d) (i : I) : A →+ A where
  toFun := d i
  map_add' := hd.add i
  map_zero' := by
    have h := hd.add i 0 0
    rw [add_zero] at h
    exact (add_left_cancel (show d i 0 + d i 0 = d i 0 + 0 from h.symm.trans (add_zero _).symm))

theorem zero (hd : Partial d) (i : I) : d i 0 = 0 := (hd.additive i).map_zero

theorem one (hd : Partial d) (i : I) : d i 1 = 0 := by
  have h := hd.mul i 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem sub (hd : Partial d) (i : I) (x y : A) : d i (x-y) = d i x - d i y :=
  map_sub (hd.additive i) x y

theorem neg (hd : Partial d) (i : I) (x : A) : d i (-x) = -d i x :=
  map_neg (hd.additive i) x

theorem sum (hd : Partial d) (i : I) {J : Type*} [Fintype J] (f : J → A) :
    d i (∑ j, f j) = ∑ j, d i (f j) := map_sum (hd.additive i) f Finset.univ

theorem half (hd : Partial d) {v : A} (two : v + v = 1) (i : I) : d i v = 0 := by
  have t := hd.add i v v
  rw [two, hd.one] at t
  calc
    _ = (v+v) * d i v := by rw [two, one_mul]
    _ = v * (d i v + d i v) := by ring
    _ = 0 := by rw [← t, mul_zero]

end GR.Partial
