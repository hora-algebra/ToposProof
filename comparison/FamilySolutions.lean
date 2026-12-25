import comparison.FamilyEquation
import comparison.FamilyParameters

/-! Relative solutions over the plots of a smooth parameter domain P are the
jointly smooth families of Einstein solutions on ℝ⁴ indexed by P. The inverse
reads the sixteen metric components and the four components of the observer at
the ordinary points (p,v). -/
namespace ToposProof.Gravity.Families
open GR.Synthetic GR.Synthetic.Formal GR.Smooth Base Model Four Coordinates Koszul
noncomputable section

variable {J : Type} [Fintype J] {P : Domain J}

/-- Jointly smooth candidates for a metric and an observer, before imposing any law. -/
abbrev SmoothFields (P : Domain J) :=
  {z : (Label → Label → Point P → Spacetime → ℝ) × (Label → Point P → Spacetime → ℝ) //
    (∀ i j, JointlySmooth P (z.1 i j)) ∧ ∀ i, JointlySmooth P (z.2 i)}

/-- Values of the components at an ordinary parameter and an ordinary event. -/
def readFields (m : Relative.Fields (Param P)) : SmoothFields P :=
  ⟨(fun i j p v => value (at_ p v) ((scalars P).symm (entry₂ (Relative.matrix m) i j)),
    fun i p v => value (at_ p v) ((scalars P).symm (Coordinates.read (Relative.velocity m) i))),
    fun _ _ => jointly_smooth _, fun _ => jointly_smooth _⟩

def writeFields (z : SmoothFields P) : Relative.Fields (Param P) :=
  unknown (fun i j => (z.property.1 i j).function) (fun i => (z.property.2 i).function)

theorem read_unknown (g : Matrix₂ (total P)) (u : K → Functions (total P)) :
    (readFields (unknown g u)).val =
      (fun i j p v => value (at_ p v) (g i j), fun i p v => value (at_ p v) (u i)) := by
  have hg (i j : K) : (scalars P).symm (entry₂ (metric g) i j) = g i j := by
    rw [metric_entry, Equiv.symm_apply_apply]
  have hu (i : K) : (scalars P).symm (Coordinates.read (vector u) i) = u i := by
    rw [vector, Coordinates.entry, Equiv.symm_apply_apply]
  apply Prod.ext
  · funext i j p v
    exact congrArg (value (at_ p v)) (hg i j)
  · funext i p v
    exact congrArg (value (at_ p v)) (hu i)

/-- Fields on X × V are jointly smooth functions on P × ℝ⁴. -/
def fields (P : Domain J) : Relative.Fields (Param P) ≃ SmoothFields P where
  toFun := readFields
  invFun := writeFields
  left_inv m := by
    obtain ⟨g,u,rfl⟩ := unknown_onto m
    have e := read_unknown g u
    unfold writeFields
    congr 1
    · funext i j
      apply total_ext
      intro p v
      rw [JointlySmooth.value]
      exact congrFun (congrFun (congrFun (congrFun (congrArg Prod.fst e) i) j) p) v
    · funext i
      apply total_ext
      intro p v
      rw [JointlySmooth.value]
      exact congrFun (congrFun (congrFun (congrArg Prod.snd e) i) p) v
  right_inv z := by
    apply Subtype.ext
    unfold writeFields
    rw [read_unknown]
    simp only [JointlySmooth.value]

def dataOf (D : Prescribed P) : Relative.Data (Param P) :=
  prescribed D.smoothΛ.function D.smoothκ.function fun i j => (D.smoothS i j).function

/-- The map from the parameters to the object of prescribed data. -/
def given (D : Prescribed P) : Relative.Given (Param P) :=
  Relative.bundle (model I) Relative.prescribed (dataOf D)

theorem given_data (D : Prescribed P) : Relative.dataOn (given D) = dataOf D :=
  Tuple.display_collect (model I) vec Relative.prescribed (dataOf D)

/-- Prescribed maps with a bilinear source are exactly the smooth prescriptions. -/
theorem given_onto (d : Relative.Given (Param P))
    (linear : Jet.RicciLinear.valid (Relative.source (Relative.dataOn d))) :
    ∃ D : Prescribed P, given D = d := by
  obtain ⟨Λ,κ,s,e⟩ := prescribed_onto _ linear
  refine ⟨⟨_, _, _, jointly_smooth Λ, jointly_smooth κ, fun i j => jointly_smooth (s i j)⟩, ?_⟩
  have same (f : Functions (total P)) : (jointly_smooth f).function = f :=
    total_ext fun p v => (jointly_smooth f).value p v
  unfold given dataOf
  simp only [same]
  rw [e]
  exact Tuple.collect_display (model I) vec Relative.prescribed d

theorem given_injective {D C : Prescribed P} (e : given D = given C) :
    D.Λ = C.Λ ∧ D.κ = C.κ ∧ D.S = C.S := by
  have k : dataOf D = dataOf C := by rw [← given_data, ← given_data, e]
  have a := (scalars P).injective (congrArg Relative.cosmological k)
  have b := (scalars P).injective (congrArg Relative.coupling k)
  let sD : Matrix₂ (total P) := fun i j => (D.smoothS i j).function
  let sC : Matrix₂ (total P) := fun i j => (C.smoothS i j).function
  have c : metric sD = metric sC := by
    apply Coordinates.ext
    intro i
    apply Coordinates.ext
    intro j
    have q := congrArg (fun d => matrixOf (Relative.source d) i j) k
    exact (metric_entry sD i j).trans ((metric_basis sD i j).symm.trans
      (q.trans ((metric_basis sC i j).trans (metric_entry sC i j).symm)))
  have s := metric_injective c
  refine ⟨?_,?_,?_⟩
  · funext p v
    rw [← D.smoothΛ.value, ← C.smoothΛ.value, a]
  · funext p v
    rw [← D.smoothκ.value, ← C.smoothκ.value, b]
  · funext i j p v
    rw [← (D.smoothS i j).value, ← (C.smoothS i j).value]
    exact congrArg (value (at_ p v)) (congrFun (congrFun s i) j)

/-- A relative solution is a solution of the ordinary equation at every parameter. -/
theorem solves_members (laws : Jet.Certified) (D : Prescribed P)
    (m : Relative.Fields (Param P)) :
    Relative.Solves (dataOf D) m ↔ ∀ p, Solves (D.Λ p) (D.κ p) (fun i j => D.S i j p)
      (fun i j => (fields P m).val.1 i j p) (fun i => (fields P m).val.2 i p) := by
  classical
  obtain ⟨g,u,rfl⟩ := unknown_onto m
  rw [dataOf, solves_iff laws, ← solves_iff_total]
  have e : (fields P (unknown g u)).val = _ := read_unknown g u
  rw [e]
  simp only [JointlySmooth.value]

/-- The equivalence between relative solutions and smooth families. -/
def solutions (laws : Jet.Certified) (D : Prescribed P) :
    Relative.Solutions (dataOf D) ≃ Family D where
  toFun m := ⟨(fields P m.val).val, (fields P m.val).property.1, (fields P m.val).property.2,
    (solves_members laws D m.val).mp m.property⟩
  invFun z := ⟨(fields P).symm ⟨z.val, z.property.1, z.property.2.1⟩, by
    rw [solves_members laws D, Equiv.apply_symm_apply]
    exact z.property.2.2⟩
  left_inv m := Subtype.ext ((fields P).symm_apply_apply m.val)
  right_inv z := by
    let w : SmoothFields P := ⟨z.val, z.property.1, z.property.2.1⟩
    have e : ((fields P) ((fields P).symm w)).val = w.val := by rw [Equiv.apply_symm_apply]
    exact Subtype.ext e

theorem solutions_val (laws : Jet.Certified) (D : Prescribed P)
    (m : Relative.Solutions (dataOf D)) :
    (solutions laws D m).val = (fields P m.val).val := rfl

/-- Change the name of equal prescribed data. -/
def recast {X : Sheaf} {p q : Relative.Data X} (e : p = q) :
    Relative.Solutions p ≃ Relative.Solutions q :=
  Equiv.subtypeEquivRight fun _ => by rw [e]

/-- Arrows into the solution object over a smooth prescription are smooth families. -/
def arrows (h : Relative.Checked) (laws : Jet.Certified) (D : Prescribed P) :
    Relative.Arrows (given D) ≃ Family D :=
  (Relative.equivalence h (given D)).trans ((recast (given_data D)).trans (solutions laws D))

theorem arrows_val (h : Relative.Checked) (laws : Jet.Certified) (D : Prescribed P)
    (w : Relative.Arrows (given D)) :
    (arrows h laws D w).val = (fields P (Relative.value (given D) w)).val := rfl

#print axioms fields
#print axioms given_onto
#print axioms given_injective
#print axioms solves_members
#print axioms solutions
#print axioms arrows
#print axioms arrows_val
end
end ToposProof.Gravity.Families
