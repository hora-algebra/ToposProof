import GR.SheafFibre

/-!
# Locality of finite tuples with a common base

First lift the base and all legs independently on one cover.
On a refinement the lifted legs actually have the chosen base.
-/
noncomputable section
namespace GR.Synthetic.Formal.Fibre
universe u v w z
variable {A B : Stage} {X : Space.{u}} {P : Space.{v}} {Y : Space.{w}} {Q : Space.{z}}
  {p : Morph P X} {q : Morph Q Y}
  {f : Morph X Y} {g : Morph P Q} (hf : LocalIso f) (hg : LocalIso g)
  (e : q.comp g = f.comp p) (K : Type) [Fintype K]

include hf hg in
theorem map_local : LocalIso (map K f g e) := by
  constructor
  · intro A y
    apply ((hf.onto y.base).both (covers_every (fun k => hg.onto (y.leg k)))).trans
    intro B φ a
    obtain ⟨⟨x,hx⟩,b⟩ := a
    have leg (k : K) : ∃ t : P.obj B, g.app t = Q.map φ (y.leg k) := b k
    choose t ht using leg
    have eq (k : K) : EqualLocally X (p.app (t k)) x := by
      apply hf.reflect
      have h : f.app (p.app (t k)) = q.app (g.app (t k)) :=
        congrArg (fun a => a.app (t k)) e.symm
      rw [h,ht,← q.natural,y.origin,hx]
    apply (covers_every (U:=fun k => equalOn X (p.app (t k)) x) eq).mono
    intro C ψ r
    let w : Fibre p K C := ⟨X.map ψ x,fun k => P.map ψ (t k),fun k =>
      (p.natural ψ _).symm.trans (r k)⟩
    refine ⟨w,ext ?_ (fun k => ?_)⟩
    · exact (f.natural ψ x).symm.trans
        ((congrArg (Y.map ψ) hx).trans (Y.composition _ _ _).symm)
    · exact (g.natural ψ (t k)).symm.trans
        ((congrArg (Q.map ψ) (ht k)).trans (Q.composition _ _ _).symm)
  · intro A x y a
    have b : EqualLocally X x.base y.base := hf.reflect (congrArg base a)
    have d (k : K) : EqualLocally P (x.leg k) (y.leg k) :=
      hg.reflect (congrArg (fun w => w.leg k) a)
    exact (Covers.both b (covers_every (U:=fun k => equalOn P (x.leg k) (y.leg k)) d)).mono
      fun _ r => ext r.1 r.2

end GR.Synthetic.Formal.Fibre
