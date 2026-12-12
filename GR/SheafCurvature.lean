import GR.SheafLeviCivita

/-!
# Two-route measurement and contractions in the sheaf model

Both lifts are performed on formal stages. The second lift uses the
dual extension of the first test. The mixed coefficient is evaluated
on the twice-prolonged test. The traces are tested in every finite
frame, irrespective of the atlas.
-/
noncomputable section
namespace GR.Synthetic.Formal
open Fan
universe u
variable {X : Space.{u}} {K : Connection X}

namespace Transport
variable (H : Transport K) (G : Pairing X) (W : Test) {x : X.obj W.alg}
    {a b : TangentAt X x}

def parallel (a b : TangentAt X x) : TangentAt X a.val := (H.lift W a b).leg

def route (z : Square a b) (r : TangentAt X x) : TangentAt X z.point :=
  H.parallel W.tangent z.leg (H.parallel W a r)

def reverseRoute (z : Square a b) (r : TangentAt X x) : TangentAt X z.point :=
  ⟨X.map (swapAxes W.alg).tangent (H.route W z.transpose r).val, by
    have e := (T.change (swapAxes W.alg) (H.route W z.transpose r)).property
    exact e.trans (Connector.flip_twice (X:=X) z.point)⟩

def observation (z : Square a b) (r t : TangentAt X x) : W.alg.ring :=
  (pairingAt G W.tangent.tangent (H.reverseRoute W z r) (H.route W z t)).snd.snd

def Measures (a b r k : TangentAt X x) : Prop :=
  ∀ (z : Square a b) (t : TangentAt X x),
    pairingAt G W k t = H.observation G W z r t

def Ricci (R : Pairing X) : Prop :=
  ∀ (P : Test) (y : X.obj P.alg) (v w : TangentAt X y), ∃ L : TangentAt X y → TangentAt X y,
    (∀ u, H.Measures G P u w v (L u)) ∧ HasTrace L (pairingAt R P v w)

theorem measures_unique (sep : Separates G) (sq : HasSquares X)
    {r k l : TangentAt X x} (hk : H.Measures G W a b r k) (hl : H.Measures G W a b r l) :
    k = l := by
  obtain ⟨z⟩ := sq x a b
  exact sep W k l fun t => (hk z t).trans (hl z t).symm

theorem ricci_unique (sep : Separates G) (sq : HasSquares X) (fr : Framed X)
    {r t : Pairing X} (e : H.Ricci G r) (d : H.Ricci G t) : r = t := by
  apply Subtype.ext
  apply coefficient_ext
  intro P z
  obtain ⟨L,hL,u⟩ := e P z.atPoint (z.vec true) (z.vec false)
  obtain ⟨B,hB,v⟩ := d P z.atPoint (z.vec true) (z.vec false)
  have k : L = B := funext fun w => H.measures_unique G P sep sq (hL w) (hB w)
  subst B
  have h := HasTrace.unique fr u v
  have p : Tensor.two (z.vec true) (z.vec false) = z.vec := funext fun i => by cases i <;> rfl
  unfold pairingAt at h
  rw [p,PathTuple.of_vec] at h
  exact h

theorem observation_of (L : Connector X) (h : L.Complete) (g : Bilinear X)
    (z : Square a b) (r t : TangentAt X x) :
    (transportOf L h).observation (tensorOf g) W z r t = L.observation h g z r t := by
  unfold observation
  erw [pairingOf]
  rfl

theorem ricci_of (L : Connector X) (h : L.Complete) (g r : Bilinear X) (hr : L.Ricci h g r) :
    (transportOf L h).Ricci (tensorOf g) (tensorOf r) := by
  intro P y v w
  obtain ⟨B,hB,e⟩ := hr P.alg y v w
  rw [pairingOf]
  refine ⟨B,?_,e⟩
  intro u z t
  rw [pairingOf,observation_of]
  exact hB u z t

end Transport

def Contraction (G r : Pairing X) (s : FunctionOn X) : Prop :=
  ∀ (W : Test) (x : X.obj W.alg), ∃ L : TangentAt X x → TangentAt X x,
    (∀ v w, pairingAt G W v (L w) = pairingAt r W v w) ∧ HasTrace L (scalarAt s W x)

theorem contraction_of {g r : Bilinear X} {s : Scalar X} (h : Synthetic.Contraction g r s) :
    Contraction (tensorOf g) (tensorOf r) (functionOf s) := by
  intro W x
  simp only [pairingOf,scalar_read]
  exact h W.alg x

theorem contraction_unique {G r : Pairing X} {s t : FunctionOn X} (m : Perfect G)
    (fr : Framed X) (a : Contraction G r s) (b : Contraction G r t) : s = t := by
  apply scalar_ext
  intro W x
  obtain ⟨L,e,u⟩ := a W x
  obtain ⟨B,d,v⟩ := b W x
  have k : L = B := by
    funext w
    apply separating G m fr W
    intro z
    rw [(m W x).1,(m W x).1 (B w),e,d]
  subst B
  exact HasTrace.unique fr u v

end GR.Synthetic.Formal
