import GR.FormalSheaf
import GR.SheafPaths
import GR.FullCharts

/-!
# Representables on formal opens and smooth full faithfulness

Smoothness of a substitution and preservation of the chosen reductions
are local in its target algebra. A representable with a formal source
retains its entire Yoneda property after sampling.
-/
noncomputable section
namespace GR.Synthetic.Formal
open GR.Smooth
universe u v
variable {A B : Stage} {X : Space.{u}} {Y : Space.{v}}

theorem gluing_repr (A : Stage) : Gluing (representable A) := by
  intro T V k mem z matchz
  have s {x y : T.alg.ring} (e : ∀ p, (T.res (k p)).hom x = (T.res (k p)).hom y) :
      x = y :=
    gluing_line.local_eq T fun p => ⟨V p,k p,mem p,e p⟩
  have sections (a : A.ring) := gluing_line T V k mem (fun p => (z p).hom a)
    (fun p q => congrArg (fun φ => φ.hom a) (matchz p q))
  let f := fun a => (sections a).choose
  have e (p : Point T.dom) (a : A.ring) :
      (T.res (k p)).hom (f a) = (z p).hom a := (sections a).choose_spec.1 p
  let g : A.ring →+* T.alg.ring := {
    toFun := f
    map_zero' := s fun p => by rw [e,map_zero,map_zero]
    map_one' := s fun p => by rw [e,map_one,map_one]
    map_add' a b := s fun p => by rw [e,map_add,map_add,e,e]
    map_mul' a b := s fun p => by rw [e,map_mul,map_mul,e,e] }
  have eq (p : Point T.dom) (a : A.ring) :
      (T.res (k p)).hom (g a) = (z p).hom a := e p a
  have red : A.Reduction T.alg.toBase g := by
    intro q hq
    obtain ⟨p,rfl⟩ := faces T.shape T.dom q hq
    let w : Point (V p) := ⟨p.val,mem p⟩
    have r : (value T.shape p).comp g = (value T.shape w).comp (z p).hom := by
      apply RingHom.ext
      intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,← eq]
      exact (cut_value _ (k p) w (g a)).symm
    rw [r]
    exact (z p).faces _ (value_face _ _)
  let t : Arrow A T.alg := {
    hom := g
    real r := s fun p => by rw [eq,(z p).real,(T.res (k p)).real]
    faces := red
    natural := by
      intro I _ U x hx b
      apply s
      intro p
      rw [eq,(z p).natural,(T.res (k p)).natural]
      congr 2
      exact funext fun i => (eq p (x i)).symm }
  refine ⟨t,fun p => Arrow.ext (e p),fun w hw => Arrow.ext fun a => ?_⟩
  exact (sections a).choose_spec.2 (w.hom a) fun p => congrArg (fun φ => φ.hom a) (hw p)

theorem Gluing.iso (h : Gluing X) (i : Iso X Y) : Gluing Y := by
  intro T V k mem z m
  obtain ⟨x,e,u⟩ := h T V k mem (fun p => i.inv.app (z p))
    (fun p q => by rw [i.inv.natural,i.inv.natural,m])
  refine ⟨i.hom.app x,fun p => ?_,fun t ht => ?_⟩
  · rw [i.hom.natural,e]
    exact Equiv.apply_symm_apply _ _
  · exact (i.component T.alg).symm.injective ((u (i.inv.app t)
      (fun p => by rw [i.inv.natural,ht])).trans ((i.component _).symm_apply_apply x).symm)

theorem represented_sheaf (A : Stage) : IsSheaf (sampled (representable A)) :=
  (gluing_repr A).sheaf

theorem map_ext {f g : Morph (sampled X) (sampled Y)}
    (h : ∀ (T : Test) (x : X.obj T.alg), f.app ((sample X).app x) = g.app ((sample X).app x)) :
    f = g := by
  apply Morph.ext
  intro A x
  apply Sample.ext
  intro T φ
  have e : (sampled Y).map φ (f.app x) = (sampled Y).map φ (g.app x) := by
    rw [f.natural,g.natural,sample_at x T,h]
  exact congrArg (fun u : Sample Y T.alg => u.val T (Arrow.id _)) e

def sampledYoneda (T : Test) (X : Space.{u}) :
    Morph (sampled (representable T.alg)) (sampled X) ≃ X.obj T.alg where
  toFun f := (exactTest X T).symm (f.app ((sample _).app (Arrow.id T.alg)))
  invFun x := sampledMap ((yoneda T.alg X).symm x)
  left_inv f := by
    apply map_ext
    intro W φ
    have h := f.natural φ ((sample _).app (Arrow.id T.alg))
    rw [(sample _).natural] at h
    refine Eq.trans ?_ h
    apply Sample.ext
    intro P ψ
    exact (f.app ((sample _).app (Arrow.id T.alg))).natural T P (Arrow.id _) (ψ.comp φ)
  right_inv x := X.identity x

end GR.Synthetic.Formal
