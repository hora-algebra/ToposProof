import comparison.FamilyParameters
import comparison.FamilyAtlas

/-! Families of Einstein solutions pull back along smooth maps of parameters,
and along changes of spacetime coordinates depending on the parameters. The
two operations commute. Over a one-point parameter space a family is a single
solution on ℝ⁴. -/
namespace ToposProof.Gravity.Families
open GR.Smooth GR.Synthetic Four
open scoped ContDiff
noncomputable section

variable {J J' J'' : Type} [Fintype J] [Fintype J'] [Fintype J'']
  {P : Domain J} {P' : Domain J'} {P'' : Domain J''}

section parameters
variable (F : Map P' P) (G : Map P'' P')

def Prescribed.reparam (D : Prescribed P) : Prescribed P' where
  Λ p := D.Λ (F.atPt p)
  κ p := D.κ (F.atPt p)
  S i j p := D.S i j (F.atPt p)
  smoothΛ := D.smoothΛ.reparam
  smoothκ := D.smoothκ.reparam
  smoothS i j := (D.smoothS i j).reparam

variable {D : Prescribed P}

/-- The family obtained by substituting F in the parameter. -/
def Family.reparam (z : Family D) : Family (D.reparam F) :=
  ⟨(fun i j p => z.val.1 i j (F.atPt p), fun i p => z.val.2 i (F.atPt p)),
    fun i j => (z.property.1 i j).reparam, fun i => (z.property.2.1 i).reparam,
    fun p => z.property.2.2 (F.atPt p)⟩

@[simp] theorem Family.reparam_metric (z : Family D) (i j : Label) (p : Point P') :
    (z.reparam F).val.1 i j p = z.val.1 i j (F.atPt p) := rfl

@[simp] theorem Family.reparam_vector (z : Family D) (i : Label) (p : Point P') :
    (z.reparam F).val.2 i p = z.val.2 i (F.atPt p) := rfl

theorem Prescribed.reparam_id : D.reparam (Map.id P) = D := rfl

theorem Prescribed.reparam_comp : (D.reparam F).reparam G = D.reparam (F.comp G) := rfl

theorem Family.reparam_id (z : Family D) : (z.reparam (Map.id P)).val = z.val := rfl

theorem Family.reparam_comp (z : Family D) :
    ((z.reparam F).reparam G).val = (z.reparam (F.comp G)).val := rfl
end parameters

section coordinates
variable (φ : ParamChange P)

def Prescribed.change (D : Prescribed P) : Prescribed P where
  Λ p := (φ.member p).onScalar (D.Λ p)
  κ p := (φ.member p).onScalar (D.κ p)
  S i j p := (φ.member p).onTensor (fun i j => D.S i j p) i j
  smoothΛ := φ.smooth_scalar D.smoothΛ
  smoothκ := φ.smooth_scalar D.smoothκ
  smoothS := (by classical exact φ.smooth_tensor D.smoothS)

/-- The components of a family in the new coordinates. -/
def changed (z : (Label → Label → Point P → Spacetime → ℝ) × (Label → Point P → Spacetime → ℝ)) :
    (Label → Label → Point P → Spacetime → ℝ) × (Label → Point P → Spacetime → ℝ) :=
  (fun i j p => (φ.member p).onTensor (fun i j => z.1 i j p) i j,
    fun i p => (φ.member p).onVector (fun i => z.2 i p) i)

theorem changed_symm (z) : changed φ.symm (changed φ z) = z := by
  refine Prod.ext ?_ ?_
  · funext i j p
    exact congrFun (congrFun ((φ.member p).symm_tensor fun i j => z.1 i j p) i) j
  · funext i p
    exact congrFun ((φ.member p).symm_vector fun i => z.2 i p) i

theorem symm_changed (z) : changed φ (changed φ.symm z) = z := changed_symm φ.symm z

variable {D : Prescribed P}

theorem solves_changed (z) (hg : ∀ i j, JointlySmooth P (z.1 i j))
    (hu : ∀ i, JointlySmooth P (z.2 i)) (p : Point P) :
    Solves ((D.change φ).Λ p) ((D.change φ).κ p) (fun i j => (D.change φ).S i j p)
      (fun i j => (changed φ z).1 i j p) (fun i => (changed φ z).2 i p) ↔
    Solves (D.Λ p) (D.κ p) (fun i j => D.S i j p) (fun i j => z.1 i j p) (fun i => z.2 i p) :=
  solves_change_iff (φ.member p) (Λ := D.Λ p) (κ := D.κ p) (S := fun i j => D.S i j p)
    (g := fun i j => z.1 i j p) (u := fun i => z.2 i p) (D.smoothΛ.at_point p) (D.smoothκ.at_point p)
    (fun i j => (D.smoothS i j).at_point p) (fun i j => (hg i j).at_point p)
    (fun i => (hu i).at_point p)

theorem smooth_changed {z} (hg : ∀ i j, JointlySmooth P (z.1 i j))
    (hu : ∀ i, JointlySmooth P (z.2 i)) :
    (∀ i j, JointlySmooth P ((changed φ z).1 i j)) ∧ ∀ i, JointlySmooth P ((changed φ z).2 i) := by
  classical
  exact ⟨φ.smooth_tensor hg, φ.smooth_vector hu⟩

/-- A change of coordinates acts bijectively on families of solutions. -/
def Family.change : Family D ≃ Family (D.change φ) where
  toFun z := ⟨changed φ z.val, (smooth_changed φ z.property.1 z.property.2.1).1,
    (smooth_changed φ z.property.1 z.property.2.1).2, fun p =>
      (solves_changed φ z.val z.property.1 z.property.2.1 p).mpr (z.property.2.2 p)⟩
  invFun w :=
    have h := smooth_changed φ.symm w.property.1 w.property.2.1
    ⟨changed φ.symm w.val, h.1, h.2, fun p => by
      refine (solves_changed φ _ h.1 h.2 p).mp ?_
      rw [symm_changed]
      exact w.property.2.2 p⟩
  left_inv z := Subtype.ext (changed_symm φ z.val)
  right_inv w := Subtype.ext (symm_changed φ w.val)

theorem Family.change_val (z : Family D) : (Family.change φ z).val =
    (fun i j p => (φ.member p).onTensor (fun i j => z.val.1 i j p) i j,
      fun i p => (φ.member p).onVector (fun i => z.val.2 i p) i) := rfl

theorem Family.change_symm_val (w : Family (D.change φ)) :
    ((Family.change φ).symm w).val = changed φ.symm w.val := rfl
end coordinates

section compatibility
variable (φ : ParamChange P) (F : Map P' P) (D : Prescribed P)

def ParamChange.reparam : ParamChange P' where
  map i p := φ.map i (F.atPt p)
  inv i p := φ.inv i (F.atPt p)
  smooth i := (φ.smooth i).reparam
  smooth_inv i := (φ.smooth_inv i).reparam
  left p := φ.left (F.atPt p)
  right p := φ.right (F.atPt p)

@[simp] theorem ParamChange.reparam_member (p : Point P') :
    (φ.reparam F).member p = φ.member (F.atPt p) := rfl

theorem Prescribed.change_reparam :
    (D.change φ).reparam F = (D.reparam F).change (φ.reparam F) := rfl

variable {D}

/-- Substituting parameters commutes with changing coordinates. -/
theorem Family.change_reparam (z : Family D) :
    ((Family.change φ z).reparam F).val = (Family.change (φ.reparam F) (z.reparam F)).val := rfl
end compatibility

namespace ParamChange
variable (φ : ParamChange P)

/-- The components of the change and of its inverse, as elements of the ring. -/
abbrev mapF (a : Label) : Functions (total P) := (φ.smooth a).function
abbrev invF (a : Label) : Functions (total P) := (φ.smooth_inv a).function

theorem scalar_function {f : Point P → Spacetime → ℝ} (h : JointlySmooth P f) :
    (φ.smooth_scalar h).function = φ.pull h.function :=
  total_ext fun p v => by
    simp only [JointlySmooth.value, value_pull]
    rfl

variable [DecidableEq J]

theorem jacobian_total (a b : Label) :
    ∑ i, D i (φ.mapF a) * φ.pull (D b (φ.invF i)) = if a = b then 1 else 0 :=
  total_ext fun p v => by
    simp only [map_sum, map_mul, value_pull, value_partial, apply_ite (value (at_ p v)),
      map_one, map_zero]
    exact (φ.member p).jacobian v a b

theorem tensor_function {g : Label → Label → Point P → Spacetime → ℝ}
    (h : ∀ i j, JointlySmooth P (g i j)) (i j : Label) :
    (φ.smooth_tensor h i j).function =
      ∑ a, ∑ b, D i (φ.mapF a) * D j (φ.mapF b) * φ.pull (h a b).function :=
  total_ext fun p v => by
    simp only [map_sum, map_mul, value_pull, value_partial, JointlySmooth.value]
    rfl

theorem vector_function {u : Label → Point P → Spacetime → ℝ}
    (h : ∀ i, JointlySmooth P (u i)) (i : Label) :
    (φ.smooth_vector h i).function =
      ∑ a, φ.pull (D a (φ.invF i)) * φ.pull (h a).function :=
  total_ext fun p v => by
    simp only [map_sum, map_mul, value_pull, value_partial, JointlySmooth.value]
    rfl
end ParamChange

theorem JointlySmooth.reparam_function (F : Map P' P) {f : Point P → Spacetime → ℝ}
    (h : JointlySmooth P f) : (h.reparam (F := F)).function = pullParam F h.function :=
  total_ext fun p v => by simp only [JointlySmooth.value, value_pullParam]

section point
/-- The parameter space with one point. -/
def pointDomain : Domain (Fin 0) := ⟨Set.univ, isOpen_univ⟩

def origin : Point pointDomain := ⟨fun i => i.elim0, trivial⟩

theorem eq_origin (p : Point pointDomain) : p = origin := Subtype.ext (funext fun i => i.elim0)

variable {Λ κ : Spacetime → ℝ} {S : Label → Label → Spacetime → ℝ}
  (hΛ : ContDiff ℝ ∞ Λ) (hκ : ContDiff ℝ ∞ κ) (hS : ∀ i j, ContDiff ℝ ∞ (S i j))

def constantData : Prescribed pointDomain where
  Λ _ := Λ
  κ _ := κ
  S i j _ := S i j
  smoothΛ := ParamChange.const_smooth hΛ
  smoothκ := ParamChange.const_smooth hκ
  smoothS i j := ParamChange.const_smooth (hS i j)

/-- Families over one point are the solutions on ℝ⁴. -/
def pointFamily : Family (constantData hΛ hκ hS) ≃ Coordinate Λ κ S where
  toFun z := ⟨(fun i j => z.val.1 i j origin, fun i => z.val.2 i origin),
    fun i j => (z.property.1 i j).at_point origin, fun i => (z.property.2.1 i).at_point origin,
    z.property.2.2 origin⟩
  invFun y := ⟨(fun i j _ => y.val.1 i j, fun i _ => y.val.2 i),
    fun i j => ParamChange.const_smooth (y.property.1 i j),
    fun i => ParamChange.const_smooth (y.property.2.1 i), fun _ => y.property.2.2⟩
  left_inv z := Subtype.ext <| Prod.ext
    (funext fun i => funext fun j => funext fun p => by rw [eq_origin p])
    (funext fun i => funext fun p => by rw [eq_origin p])
  right_inv _ := rfl

theorem pointFamily_val (z : Family (constantData hΛ hκ hS)) :
    (pointFamily hΛ hκ hS z).val =
      (fun i j => z.val.1 i j origin, fun i => z.val.2 i origin) := rfl

theorem constantData_change (ψ : Change) :
    (constantData hΛ hκ hS).change (ParamChange.const pointDomain ψ) =
      constantData (Change.smooth_scalar (φ := ψ) hΛ) (Change.smooth_scalar (φ := ψ) hκ)
        (Change.smooth_tensor (φ := ψ) hS) := rfl

/-- A fixed change of coordinates acts on one-point families as on solutions. -/
theorem pointFamily_change (ψ : Change) (z : Family (constantData hΛ hκ hS)) :
    (pointFamily (Change.smooth_scalar (φ := ψ) hΛ) (Change.smooth_scalar (φ := ψ) hκ)
      (Change.smooth_tensor (φ := ψ) hS)
      (Family.change (ParamChange.const pointDomain ψ) z)).val =
    (ψ.onTensor (pointFamily hΛ hκ hS z).val.1, ψ.onVector (pointFamily hΛ hκ hS z).val.2) := rfl
end point

#print axioms Family.reparam
#print axioms Family.change
#print axioms Family.change_reparam
#print axioms ParamChange.jacobian_total
#print axioms ParamChange.tensor_function
#print axioms ParamChange.vector_function
#print axioms pointFamily
#print axioms pointFamily_change
end
end ToposProof.Gravity.Families
