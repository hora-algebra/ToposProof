import gravity.Microlinear

/-! The maps in the finite-fan presentation of D(2) and D(3). -/
namespace ToposProof.Gravity.Fans
open GR.Synthetic GR.Synthetic.Formal
noncomputable section
variable {n m : ℕ} {A B : Stage} {U : Sheaf}

abbrev fan (n : ℕ) := Disk.W (axes (Fin n))

def originD : Hom terminal delta := ⟨fun {_} _ => origin _, fun _ _ => rfl⟩

def project (i : Fin n) : Hom (fan n) delta :=
  factorD (Disk.coordinate (axes (Fin n)) i) (fun _ x =>
    Disk.orthogonal (axes (Fin n)) x i i)

abbrev value (i : Fin n) (z : (fan n).space.obj A) := inc.app ((project i).app z)

theorem joint (z : (fan n).space.obj A) : Disk.Joint (fun i : Fin n => value i z) :=
  fun i j => Disk.orthogonal (axes (Fin n)) z i j

theorem ext {z t : (fan n).space.obj A}
    (h : ∀ i : Fin n, (project i).app z = (project i).app t) : z = t :=
  Disk.ext (axes (Fin n)) fun i => congrArg inc.app (h i)

def assemble (v : Fin n → Hom U delta)
    (hv : ∀ A (x : U.space.obj A), Disk.Joint (fun i => inc.app ((v i).app x))) :
    Hom U (fan n) where
  app x := Disk.pack (axes (Fin n)) _ (hv _ x)
  natural φ x := by
    apply ext
    intro i
    apply inc_injective
    exact (inc.natural φ ((v i).app x)).trans (congrArg inc.app ((v i).natural φ x))

theorem component (v : Fin n → Hom U delta)
    (hv : ∀ A (x : U.space.obj A), Disk.Joint (fun i => inc.app ((v i).app x))) (i : Fin n) :
    (project i).comp (assemble v hv) = v i :=
  inc_mono _ _ rfl

def diagonal (n : ℕ) : Hom delta (fan n) :=
  assemble (fun _ => Morph.id _) fun _ d _ _ => square d

def axis (i : Fin n) : Hom delta (fan n) := Disk.ray (axes (Fin n)) i

theorem axis_value (i j : Fin n) (d : Delta.obj A) :
    value j ((axis i).app d) = if i = j then inc.app d else 0 := by
  have h := Disk.axis_coordinate (axes (Fin n)) i j d
  refine h.trans ?_
  split <;> split <;> first | rfl | contradiction

def coord (k : Option (Fin n)) : Hom (fan n) delta :=
  match k with
  | none => originD.comp (E.bang _)
  | some j => project j

def face (idx : Fin m → Option (Fin n)) : Hom (fan n) (fan m) :=
  assemble (fun i => coord (idx i)) fun _ z i j => by
    dsimp only
    cases idx i <;> cases idx j
    · exact zero_mul _
    · exact zero_mul _
    · exact mul_zero _
    · exact joint z _ _

theorem product {a b x y : R.obj A} (h : x * y = 0) : a * x * (b * y) = 0 := by
  rw [mul_mul_mul_comm, h, mul_zero]

def scale : Hom (pairSheaf line delta) delta :=
  factorD (times.comp (E.pair (E.fst _ _) (inc.comp (E.snd _ _)))) fun _ p =>
    product (square p.2)

def both (n : ℕ) : Hom (pairSheaf line (fan n)) (fan n) :=
  assemble (fun j => scale.comp (E.pair (E.fst _ _) ((project j).comp (E.snd _ _))))
    fun _ p i j => product (joint p.2 i j)

def combo : Hom (pairSheaf lines (fan 2)) line where
  app p := p.1.1 * value 0 p.2 + p.1.2 * value 1 p.2
  natural _ _ := rfl

def linear : Hom (pairSheaf lines (fan 2)) delta :=
  factorD combo fun A p => by
    let a : R.obj A := p.1.1
    let b : R.obj A := p.1.2
    let x := value 0 p.2
    let y := value 1 p.2
    change (a*x+b*y)*(a*x+b*y) = 0
    rw [add_mul,mul_add,mul_add,
      product (joint p.2 0 0),product (joint p.2 0 1),
      product (joint p.2 1 0),product (joint p.2 1 1),add_zero,add_zero]

def named₃ {X Y Z T : Sheaf} (f : Hom (pairSheaf (pairSheaf X Y) Z) T) :
    Hom terminal (functions X (functions Y (functions Z T))) :=
  named₂ (GR.Synthetic.curry _ _ _ f)

end
end ToposProof.Gravity.Fans
