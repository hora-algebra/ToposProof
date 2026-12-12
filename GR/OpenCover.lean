import GR.SmoothMap
import GR.Gluing

/-! Effective gluing for actual open covers in the smooth model. -/
noncomputable section
namespace GR.Smooth
open Set Filter
open scoped ContDiff Topology

variable {I : Type} [Fintype I] {U V : Domain I}

def meet (V W : Domain I) : Domain I :=
  ⟨V.carrier ∩ W.carrier, V.isOpen.inter W.isOpen⟩

def inclusion (h : V.carrier ⊆ U.carrier) : Map V U :=
  ⟨id, contDiff_id.contDiffOn, fun _ hx => h hx⟩

def restr (h : V.carrier ⊆ U.carrier) := (inclusion h).pullback

theorem restr_apply (h : V.carrier ⊆ U.carrier) (f : Fn U) (x : Point V) :
    eval x (restr h f) = eval (U:=U) ⟨x.val,h x.property⟩ f :=
  (inclusion h).pull_apply f x

theorem inclusion_chart [DecidableEq I] (h : V.carrier ⊆ U.carrier) :
    Chart d d (restr h) (fun a i => if a = i then 1 else 0)
      (fun a i => if a = i then 1 else 0) := by
  have idJ (a i : I) : (inclusion h).jac a i = if a = i then 1 else 0 := by
    have e : (inclusion h).pullback (coord U a) = coord V a :=
      ext fun x => (inclusion h).pull_apply _ x
    rw [Map.jac, e, d_coord]
    simp only [eq_comm (a:=i)]
  constructor
  · intro i f
    simpa only [idJ, restr] using (inclusion h).chain i f
  · intro a i j
    split_ifs <;> simp only [partials.one, partials.zero]
  · intro i j
    simp
  · intro i j
    simp

structure Cover (U : Domain I) (B : Type*) where
  part : B → Domain I
  sub : ∀ b, (part b).carrier ⊆ U.carrier
  covers : ∀ x : Point U, ∃ b, x.val ∈ (part b).carrier

namespace Cover

variable {B : Type*} (A : Cover U B)

def res (b : B) : Fn U →+* Fn (A.part b) := restr (A.sub b)

def left (b c : B) : Fn (A.part b) →+* Fn (meet (A.part b) (A.part c)) :=
  restr (fun _ hx => hx.1)

def right (b c : B) : Fn (A.part c) →+* Fn (meet (A.part b) (A.part c)) :=
  restr (fun _ hx => hx.2)

theorem equalizer : ScalarCover A.res A.left A.right where
  comm b c f := by
    refine ext fun x => ?_
    unfold left right res
    erw [restr_apply, restr_apply, restr_apply, restr_apply]
  sep f g h := by
    refine ext fun x => ?_
    obtain ⟨b,hb⟩ := A.covers x
    have e := congrArg (eval (U:=A.part b) ⟨x.val,hb⟩) (h b)
    unfold res at e
    erw [restr_apply, restr_apply] at e
    exact e
  glue z h := by
    classical
    choose b hb using A.covers
    let f : Point U → ℝ := fun x => eval (U:=A.part (b x)) ⟨x.val,hb x⟩ (z (b x))
    have agree (c : B) (x : Point U) (hc : x.val ∈ (A.part c).carrier) :
        f x = eval (U:=A.part c) ⟨x.val,hc⟩ (z c) := by
      let y : Point (meet (A.part (b x)) (A.part c)) := ⟨x.val,hb x,hc⟩
      have e := congrArg (eval y) (h (b x) c)
      unfold left right at e
      erw [restr_apply, restr_apply] at e
      exact e
    have sm : ContDiffOn ℝ ∞ (extFn f) U.carrier := by
      intro x hx
      let p : Point U := ⟨x,hx⟩
      have nb : (A.part (b p)).carrier ∈ 𝓝 x := (A.part (b p)).isOpen.mem_nhds (hb p)
      have e : extFn f =ᶠ[𝓝 x] extFn (z (b p)).val := by
        filter_upwards [nb] with y hy
        exact (ext_val f ⟨y,A.sub _ hy⟩).trans ((agree (b p) ⟨y,A.sub _ hy⟩ hy).trans
          (ext_val _ (⟨y,hy⟩ : Point (A.part (b p)))).symm)
      exact (((smooth (z (b p))).contDiffAt nb).congr_of_eventuallyEq e).contDiffWithinAt
    refine ⟨⟨f,sm⟩,fun c => ext fun x => ?_⟩
    unfold res
    rw [restr_apply]
    exact agree c ⟨x.val,A.sub c x.property⟩ x.property

variable [DecidableEq I]

def frame (b : B) (a i : I) : Fn (A.part b) := if a = i then 1 else 0

theorem chart (b : B) : Chart d d (A.res b) (A.frame b) (A.frame b) := by
  exact inclusion_chart (A.sub b)

/-- The unique assembled field restricts to the given local solution on
each open set. This is uniqueness of gluing, not PDE uniqueness. -/
theorem glue_fields (g h t : (b : B) → I → I → Fn (A.part b))
    (m : ∀ b, Metric (g b) (h b))
    (Λ κ : Fn U)
    (mg : ∀ b c i j, A.left b c (g b i j) = A.right b c (g c i j))
    (mt : ∀ b c i j, A.left b c (t b i j) = A.right b c (t c i j))
    (sol : ∀ b, Field (g b) (h b)
      (ricci (curvature d (christoffel d (g b) (h b) (C (A.part b) (1/2)))))
      (t b) (C (A.part b) (1/2)) (A.res b Λ) (A.res b κ)) :
    ∃! w : FieldData I (Fn U), Metric w.metric w.inverse ∧
      Field w.metric w.inverse
        (ricci (curvature d (christoffel d w.metric w.inverse (C U (1/2))))) w.matter
        (C U (1/2)) Λ κ ∧
      (∀ b, (fun i j => A.res b (w.metric i j)) = g b) ∧
      (∀ b, (fun i j => A.res b (w.inverse i j)) = h b) ∧
      (∀ b, (fun i j => A.res b (w.matter i j)) = t b) := by
  have two : C U (1/2) + C U (1/2) = 1 := by
    rw [← map_add, show (1/2:ℝ) + 1/2 = 1 by norm_num, map_one]
  have matchG : Matching A.left A.right A.frame g := by
    intro b c i j
    simpa [unframe, pull, frame, ite_mul, mul_ite] using mg b c i j
  have matchT : Matching A.left A.right A.frame t := by
    intro b c i j
    simpa [unframe, pull, frame, ite_mul, mul_ite] using mt b c i j
  have eq (b : B) : A.res b (C U (1/2)) = C (A.part b) (1/2) := (inclusion (A.sub b)).pull_C _
  have sol' := (glue_solution_iff (t:=t) (Λ:=Λ) (κ:=κ) A.equalizer A.chart
    (fun _ => partials) m two).mp ⟨matchG,matchT, fun b => by rw [eq]; exact sol b⟩
  have cov (b : B) (w : I → I → Fn U) :
      pull (A.res b) (A.frame b) w = fun i j => A.res b (w i j) := by
    funext i j
    simp [pull, frame, ite_mul, mul_ite]
  have contra (b : B) (w : I → I → Fn U) :
      pullInv (A.res b) (A.frame b) w = fun i j => A.res b (w i j) := by
    funext i j
    simp [pullInv, frame, ite_mul, mul_ite]
  simpa only [cov, contra] using sol'

end Cover
end GR.Smooth
