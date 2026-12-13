import gravity.Four

/-! Read internal functions on finite labels. The parameter sheaf X may be any
object. In particular X need not be representable or have global elements. -/
namespace ToposProof.Gravity.Coordinates
open GR.Synthetic GR.Synthetic.Formal Base Model Labels Four
noncomputable section

variable {X Y Z : Sheaf} {A : Stage}

abbrev call (f : Hom X (functions Y Z)) (a : Hom X Y) : Hom X Z :=
  Base.ap (E := E) (X := X) (A := Y) (B := Z) f a

def fixed (X : Sheaf) (i : K) : Hom X I :=
  (Labels.named i).comp (E.bang X)

def read (v : Hom X (Power K Y)) (i : K) : Hom X Y := call v (fixed X i)

theorem read_app (v : Hom X (Power K Y)) (i : K) (x : X.space.obj A) :
    (read v i).app x = coords (v.app x) i := rfl

def tabulate (a : K → Hom X Y) : Hom X (Power K Y) where
  app x := assemble (Y := Y) fun i => (a i).app x
  natural φ x := by
    rw [assemble_map]
    exact congrArg (assemble (Y := Y)) (funext fun i => (a i).natural φ x)

@[simp] theorem entry (a : K → Hom X Y) (i : K) : read (tabulate a) i = a i :=
  Morph.ext fun _ _ => coords_assemble (Y := Y) _ i

theorem ext {u v : Hom X (Power K Y)} (e : ∀ i, read u i = read v i) : u = v :=
  Morph.ext fun _ x => coords_ext (Y := Y) fun i =>
    congrArg (fun f : Hom X Y => f.app x) (e i)

theorem beta {a b : Ty} {g : Ctx} (t : Tm (a :: g) b)
    (ρ : (Koszul.model I).Env g X) (z : Hom X ((Koszul.model I).obj a)) :
    call (eval (.bind .lam t) ρ) z = eval t (ρ.cons z) := by
  have h := curry_apply (E := E) (eval t (ρ.up a)) (E.ident X) z
  rw [id_comp, eval_pair, Env.pull_id] at h
  exact h

def total : Hom V line where
  app u := ∑ i : K, coords u i
  natural {A B} φ u := by
    change subst φ (∑ i : K, coords u i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (coords_map φ u i).symm

def sumOp (X : Sheaf) : Hom X (functions V line) := (Gravity.named total).comp (E.bang X)

theorem call_sum (v : Hom X V) :
    call (sumOp X) v = total.comp v := rfl

theorem sum_app (v : Hom X V) (x : X.space.obj A) :
    (call (sumOp X) v).app x = ∑ i : K, (read v i).app x := rfl

abbrev axes (X : Sheaf) : Hom X Four.Matrix := basis.comp (E.bang X)
abbrev axis (X : Sheaf) (i : K) := read (axes X) i

theorem axis_entry (i k : K) (x : X.space.obj A) :
    (read (axis X i) k).app x = (if i = k then 1 else 0 : R.obj A) :=
  basis_entry (E.bang X |>.app x) i k

#print axioms sum_app
end
end ToposProof.Gravity.Coordinates
