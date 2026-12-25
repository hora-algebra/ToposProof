import representation.Models
import representation.LineQuiver
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Relation

/-! Splitting a one-dimensional piece off a diagram on a line, for any
orientation and without a dimension hypothesis.

For a set S of vertices, `Into S x` says that the vectors `x i` form a map
into the diagram from the one-dimensional diagram supported on S, and
`Onto S f` that the functionals `f i` form a map onto it. The space at the
head carries a finite chain of subspaces from zero to everything. At a step
from F to G there is one S such that every vector of G extends to a map from
S and every functional vanishing on F extends to a map to S. The chain is
built by adding vertices at the head: take preimages along an edge map which
leaves the new space, and images along an edge map which enters it. -/
namespace ToposProof.Representations
noncomputable section
variable {K : Type} [Field K]

section Families
variable {Q : Type} [Quiver.{0} Q] {A : OppRep K Q}

structure Into (S : Set Q) (x : ∀ i, A.V i) : Prop where
  off : ∀ i, i ∉ S → x i = 0
  edge : ∀ i j (a : i ⟶ j), j ∈ S → A.arrow a (x j) = x i

structure Onto (S : Set Q) (f : ∀ i, A.V i →ₗ[K] K) : Prop where
  off : ∀ i, i ∉ S → f i = 0
  edge : ∀ i j (a : i ⟶ j), i ∈ S → ∀ v, f i (A.arrow a v) = f j v

end Families

namespace Line
variable {b : Bool} {o : List Bool}

/-- The added vertex and the old ones. -/
def new : Line (b :: o) := none
def old (i : Line o) : Line (b :: o) := some i

def glue {V : Line (b :: o) → Sort*} (x : V new) (y : ∀ i, V (old i)) :
    ∀ i, V i
  | none => x
  | some i => y i

/-- The old vertices in S, together with the new one when p holds. -/
def put (b : Bool) (p : Prop) (S : Set (Line o)) : Set (Line (b :: o)) :=
  {i | glue (V := fun _ => Prop) p (fun j => j ∈ S) i}

theorem edges {P : ∀ i j : Line (b :: o), (i ⟶ j) → Prop}
    (within : ∀ (i j : Line o) (a : i ⟶ j), P (old i) (old j) a)
    (out : ∀ h : b = true, P new (old (head o)) ⟨h, rfl⟩)
    (back : ∀ h : b = false, P (old (head o)) new ⟨h, rfl⟩) :
    ∀ i j a, P i j a
  | some i, some j, a => within i j a
  | none, some _, ⟨h, rfl⟩ => out h
  | some _, none, ⟨h, rfl⟩ => back h
  | none, none, a => a.elim

/-- Every value on S is determined by the value at the head. -/
def Rigid (S : Set (Line o)) : Prop :=
  ∀ c : Line o → K, (∀ i j (_ : i ⟶ j), i ∈ S → j ∈ S → c i = c j) →
    ∀ i ∈ S, c i = c (head o)

omit [Field K] in
theorem rigid_single : Rigid (K := K) (put b True (∅ : Set (Line o)))
  | _, _, none, _ => rfl

omit [Field K] in
theorem rigid_put {S : Set (Line o)} (hs : head o ∈ S) (h : Rigid (K := K) S) :
    Rigid (K := K) (put b True S) := by
  intro c e
  have link : c (old (head o)) = c new := by
    cases b
    · exact e (old (head o)) new ⟨rfl, rfl⟩ hs trivial
    · exact (e new (old (head o)) ⟨rfl, rfl⟩ trivial hs).symm
  rintro (_|i) hi
  · rfl
  · exact (h (fun i => c (old i)) (fun i j a => e (old i) (old j) a) i hi).trans link

/-- Restrict a diagram to the old vertices. -/
abbrev tail (A : OppRep K (Line (b :: o))) : OppRep K (Line o) where
  V i := A.V (old i)
  group i := A.group (old i)
  action i := A.action (old i)
  arrow {i j} a := A.arrow (i := old i) (j := old j) a

def Step (A : OppRep K (Line o)) (F G : Submodule K (A.V (head o))) : Prop :=
  ∃ S : Set (Line o), head o ∈ S ∧ Rigid (K := K) S ∧
    (∀ v ∈ G, ∃ x, Into (A := A) S x ∧ x (head o) = v) ∧
    ∀ f : A.V (head o) →ₗ[K] K, F ≤ LinearMap.ker f →
      ∃ g, Onto (A := A) S g ∧ g (head o) = f

section Enter
variable (A : OppRep K (Line (true :: o)))

def enter : A.V (old (head o)) →ₗ[K] A.V new :=
  A.arrow (i := new) (j := old (head o)) ⟨rfl, rfl⟩

theorem step_map {F G : Submodule K (A.V (old (head o)))} (h : Step (tail A) F G) :
    Step A (F.map (enter A)) (G.map (enter A)) := by
  obtain ⟨S, hs, rig, up, down⟩ := h
  refine ⟨put true True S, trivial, rigid_put hs rig, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := up v hv
    refine ⟨glue (enter A (x (head o))) x, ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · exact hx.off i hi
    · exact edges (fun i j a => hx.edge i j a) (fun _ _ => rfl) (fun h => nomatch h)
  · intro f hf
    obtain ⟨g, hg, e⟩ := down (f ∘ₗ enter A) (fun v hv => hf ⟨v, hv, rfl⟩)
    refine ⟨glue f g, ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · exact hg.off i hi
    · exact edges (fun i j a => hg.edge i j a)
        (fun _ _ v => (LinearMap.congr_fun e v).symm) (fun h => nomatch h)

theorem step_top : Step A ((⊤ : Submodule K (A.V (old (head o)))).map (enter A)) ⊤ := by
  refine ⟨put true True ∅, trivial, rigid_single, ?_, ?_⟩
  · intro v _
    refine ⟨glue v (fun _ => 0), ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · rfl
    · exact edges (fun _ _ _ h => h.elim) (fun _ h => h.elim) (fun h => nomatch h)
  · intro f hf
    refine ⟨glue f (fun _ => 0), ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · rfl
    · exact edges (fun _ _ _ h => h.elim) (fun _ _ v => hf ⟨v, trivial, rfl⟩)
        (fun h => nomatch h)

end Enter

section Leave
variable (A : OppRep K (Line (false :: o)))

def leave : A.V new →ₗ[K] A.V (old (head o)) :=
  A.arrow (i := old (head o)) (j := new) ⟨rfl, rfl⟩

/-- A functional vanishing on the preimage of F factors through one
vanishing on F. -/
theorem extend {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (g : W →ₗ[K] V) (F : Submodule K V) (f : W →ₗ[K] K) (h : F.comap g ≤ LinearMap.ker f) :
    ∃ k : V →ₗ[K] K, F ≤ LinearMap.ker k ∧ k ∘ₗ g = f := by
  have m : f ∈ LinearMap.range (F.mkQ ∘ₗ g).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro w hw
    exact h ((Submodule.Quotient.mk_eq_zero F).mp hw)
  obtain ⟨k, e⟩ := m
  refine ⟨k ∘ₗ F.mkQ, fun v hv => ?_, e⟩
  change k (F.mkQ v) = 0
  rw [show F.mkQ v = 0 from (Submodule.Quotient.mk_eq_zero F).mpr hv, map_zero]

theorem step_comap {F G : Submodule K (A.V (old (head o)))} (h : Step (tail A) F G) :
    Step A (F.comap (leave A)) (G.comap (leave A)) := by
  obtain ⟨S, hs, rig, up, down⟩ := h
  refine ⟨put false True S, trivial, rigid_put hs rig, ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx, e⟩ := up (leave A v) hv
    refine ⟨glue v x, ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · exact hx.off i hi
    · exact edges (fun i j a => hx.edge i j a) (fun h => nomatch h) (fun _ _ => e.symm)
  · intro f hf
    obtain ⟨k, hk, ek⟩ := extend (leave A) F f hf
    obtain ⟨g, hg, e⟩ := down k hk
    refine ⟨glue f g, ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · exact hg.off i hi
    · exact edges (fun i j a => hg.edge i j a) (fun h => nomatch h)
        (fun _ _ v => (LinearMap.congr_fun e _).trans (LinearMap.congr_fun ek v))

theorem step_bot : Step A ⊥ ((⊥ : Submodule K (A.V (old (head o)))).comap (leave A)) := by
  refine ⟨put false True ∅, trivial, rigid_single, ?_, ?_⟩
  · intro v hv
    refine ⟨glue v (fun _ => 0), ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · rfl
    · exact edges (fun _ _ _ h => h.elim) (fun h => nomatch h) (fun _ _ => hv)
  · intro f _
    refine ⟨glue f (fun _ => 0), ⟨?_, ?_⟩, rfl⟩
    · rintro (_|i) hi
      · exact (hi trivial).elim
      · rfl
    · exact edges (fun _ _ _ h => h.elim) (fun h => nomatch h) (fun _ h => h.elim)

end Leave

theorem flag : ∀ (o : List Bool) (A : OppRep K (Line o)),
    Relation.ReflTransGen (Step A) ⊥ ⊤
  | [], A => .single ⟨Set.univ, trivial, fun _ _ _ _ => rfl,
      fun v _ => ⟨fun _ => v, ⟨fun _ h => (h trivial).elim, fun _ _ a => a.elim⟩, rfl⟩,
      fun f _ => ⟨fun _ => f, ⟨fun _ h => (h trivial).elim, fun _ _ a => a.elim⟩, rfl⟩⟩
  | true :: o, A => by
    have h := (flag o (tail A)).lift (Submodule.map (enter A)) (fun _ _ => step_map A)
    rw [Function.onFun, Submodule.map_bot] at h
    exact h.tail (step_top A)
  | false :: o, A => by
    have h := (flag o (tail A)).lift (Submodule.comap (leave A)) (fun _ _ => step_comap A)
    rw [Function.onFun, Submodule.comap_top] at h
    exact h.head (step_bot A)

/-- A chain from zero to a nonzero space has a step which grows. -/
theorem strict {V : Type} [AddCommGroup V] [Module K V]
    {r : Submodule K V → Submodule K V → Prop} {F G : Submodule K V}
    (h : Relation.ReflTransGen r F G) (n : ¬ G ≤ F) : ∃ F' G', r F' G' ∧ ¬ G' ≤ F' := by
  induction h with
  | refl => exact (n le_rfl).elim
  | @tail G' H _ s ih =>
    by_cases k : H ≤ G'
    · exact ih fun l => n (k.trans l)
    · exact ⟨G', H, s, k⟩

/-- A nonempty support and maps in both directions composing to the
identity on it. -/
def Splits (A : OppRep K (Line o)) : Prop :=
  ∃ (S : Set (Line o)) (x : ∀ i, A.V i) (f : ∀ i, A.V i →ₗ[K] K),
    S.Nonempty ∧ Into S x ∧ Onto S f ∧ ∀ i ∈ S, f i (x i) = 1

theorem splits_head (A : OppRep K (Line o)) {v : A.V (head o)} (hv : v ≠ 0) : Splits A := by
  have n : ¬ (⊤ : Submodule K (A.V (head o))) ≤ ⊥ := fun h => hv (h trivial)
  obtain ⟨F, G, ⟨S, hs, rig, up, down⟩, k⟩ := strict (flag o A) n
  obtain ⟨w, hw, nw⟩ := IsConcreteLE.not_le_iff_exists.mp k
  obtain ⟨f, fw, hf⟩ := F.exists_le_ker_of_notMem nw
  obtain ⟨x, hx, ex⟩ := up ((f w)⁻¹ • w) (G.smul_mem _ hw)
  obtain ⟨g, hg, eg⟩ := down f hf
  refine ⟨S, x, g, ⟨_, hs⟩, hx, hg, fun i hi => ?_⟩
  rw [rig (fun i => g i (x i))
    (fun i j a hi hj => by rw [← hx.edge i j a hj, hg.edge i j a hi]) i hi]
  rw [ex, eg, map_smul, smul_eq_mul, inv_mul_cancel₀ fw]

theorem splits : ∀ (o : List Bool) (A : OppRep K (Line o)) (i : Line o) (v : A.V i),
    v ≠ 0 → Splits A
  | [], A, (), _, hv => splits_head A hv
  | _ :: _, A, none, _, hv => splits_head A hv
  | b :: o, A, some i, v, hv => by
    by_cases z : ∃ w : A.V new, w ≠ 0
    · exact z.elim fun _ => splits_head (o := b :: o) A
    have z (w : A.V new) : w = 0 := not_not.mp fun h => z ⟨w, h⟩
    obtain ⟨S, x, f, ⟨k, hk⟩, hx, hf, one⟩ := splits o (tail A) i v hv
    refine ⟨put b False S, glue 0 x, glue 0 f, ⟨old k, hk⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · rintro (_|i) hi
      · rfl
      · exact hx.off i hi
    · exact edges (fun i j a => hx.edge i j a) (fun _ _ => z _) (fun _ h => h.elim)
    · rintro (_|i) hi
      · rfl
      · exact hf.off i hi
    · refine edges (fun i j a => hf.edge i j a) (fun _ h => h.elim) (fun _ _ v => ?_)
      rw [z v, map_zero, map_zero, map_zero]
    · rintro (_|i) hi
      · exact hi.elim
      · exact one i hi

#print axioms flag
#print axioms splits
end Line
end
end ToposProof.Representations
