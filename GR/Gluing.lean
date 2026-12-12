import GR.Covariance

/-! Effective gluing on a cover of a fixed global differential frame.

Scalar sections form an equalizer. Local tensors use their own coordinates,
so we convert their components into the global frame before comparing them
on overlaps. Local inverse metrics need no separate matching assumption.
-/

namespace GR

variable {A B I : Type*} [CommRing A] [CommRing B] [Fintype I] [DecidableEq I]
variable {U : Type*} {R : U → Type*} [∀ u, CommRing (R u)]
variable {S : U → U → Type*} [∀ u v, CommRing (S u v)]
variable {p : (u : U) → A →+* R u}
variable {L : (u v : U) → R u →+* S u v} {H : (u v : U) → R v →+* S u v}
variable {M N : (u : U) → I → I → R u}

/-- Scalar equalizer property for a specified diagram of rings. -/
structure ScalarCover (p : (u : U) → A →+* R u)
    (L : (u v : U) → R u →+* S u v) (H : (u v : U) → R v →+* S u v) : Prop where
  comm : ∀ u v x, L u v (p u x) = H u v (p v x)
  sep : ∀ x y : A, (∀ u, p u x = p u y) → x = y
  glue : ∀ z : (u : U) → R u, (∀ u v, L u v (z u) = H u v (z v)) →
    ∃ x : A, ∀ u, p u x = z u

/-- Convert two covariant indices back to the global frame. -/
def unframe (K : I → I → B) (w : I → I → B) : I → I → B :=
  pull (RingHom.id B) K w

def Matching (L : (u v : U) → R u →+* S u v) (H : (u v : U) → R v →+* S u v)
    (N : (u : U) → I → I → R u) (w : (u : U) → I → I → R u) : Prop :=
  ∀ u v a b, L u v (unframe (N u) (w u) a b) = H u v (unframe (N v) (w v) a b)

private theorem cancel_frame {J K : I → I → B}
    (jk : ∀ a b, ∑ i, J a i * K i b = if a = b then 1 else 0)
    (f : A →+* B) (w : I → I → A) (a b : I) :
    unframe K (pull f J w) a b = f (w a b) := by
  have recover (u : I → B) (x : I) : ∑ i, K i x * (∑ c, J c i * u c) = u x := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_comm (K _ x) (J _ _), ← Finset.sum_mul, jk]
    simp
  have last (i j : I) : pull f J w i j = ∑ e, J e j * (∑ c, J c i * f (w c e)) := by
    unfold pull
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc, mul_left_comm (J _ i) (J _ j)]
  unfold unframe
  rw [show pull (RingHom.id B) K (pull f J w) a b =
      ∑ i, K i a * (∑ j, K j b * pull f J w i j) by
    simp only [pull, RingHom.id_apply, Finset.mul_sum, mul_assoc]]
  simp only [last, recover]

/-- For any invertible local frames, matching is equivalent to existence
of a unique global two-covariant tensor. -/
theorem glue_tensor (cover : ScalarCover p L H)
    (mn : ∀ u a b, ∑ i, M u a i * N u i b = if a = b then 1 else 0)
    (nm : ∀ u a b, ∑ i, N u a i * M u i b = if a = b then 1 else 0)
    (w : (u : U) → I → I → R u) :
    Matching L H N w ↔ ∃! t : I → I → A, ∀ u, pull (p u) (M u) t = w u := by
  constructor
  · intro matchw
    have lift (a b : I) : ∃ x : A, ∀ u, p u x = unframe (N u) (w u) a b :=
      cover.glue (fun u ↦ unframe (N u) (w u) a b) (fun u v ↦ matchw u v a b)
    choose t ht using lift
    refine ⟨t, ?_, ?_⟩
    · intro u
      funext i j
      calc
        _ = unframe (M u) (unframe (N u) (w u)) i j := by
          simp only [unframe, pull, ht, RingHom.id_apply]
        _ = _ := cancel_frame (nm u) (RingHom.id _) _ _ _
    · intro s hs
      funext a b
      apply cover.sep
      intro u
      rw [ht, ← hs u, cancel_frame (mn u)]
  · rintro ⟨t, ht, _⟩ u v a b
    rw [← ht u, ← ht v, cancel_frame (mn u), cancel_frame (mn v)]
    exact cover.comm _ _ _


private theorem inverse_unique {g h h' : I → I → A} (m : Metric g h) (m' : Metric g h') :
    h = h' := by
  funext i j
  have e := raise_lower m (fun a ↦ h' a j) i
  simp only [m'.inv] at e
  simpa using e

private theorem metric_map (f : A →+* B) {g h : I → I → A} (m : Metric g h) :
    Metric (fun a b ↦ f (g a b)) (fun a b ↦ f (h a b)) := by
  refine ⟨fun a b ↦ congrArg f (m.symm a b), fun a b ↦ congrArg f (m.invSymm a b), ?_⟩
  intro a b
  simp [← map_mul, ← map_sum, m.inv, apply_ite f]

private theorem metric_unframe {J K : I → I → B} {g h : I → I → B}
    (jk : ∀ a b, ∑ i, J a i * K i b = if a = b then 1 else 0)
    (kj : ∀ a b, ∑ i, K a i * J i b = if a = b then 1 else 0) (m : Metric g h) :
    Metric (unframe K g) (unframe (fun a i ↦ J i a) h) := by
  -- The metric transformation is purely algebraic. Use zero derivations
  -- to instantiate it with the inverse change of frame.
  have change : Chart (fun _ _ ↦ 0) (fun _ _ ↦ 0) (RingHom.id B) K J :=
    ⟨by simp, by simp, kj, jk⟩
  exact metric_chart change m

variable {d : I → A → A} {δ : (u : U) → I → R u → R u}
variable {g h t : (u : U) → I → I → R u}

theorem matching_inverse (ch : ∀ u, Chart d (δ u) (p u) (M u) (N u))
    (m : ∀ u, Metric (g u) (h u)) (mg : Matching L H N g) :
    Matching L H (fun u a i ↦ M u i a) h := by
  intro u v a b
  have plain (w : U) := metric_unframe (ch w).jk (ch w).kj (m w)
  have left := metric_map (L u v) (plain u)
  have right := metric_map (H u v) (plain v)
  have eq : (fun i j ↦ L u v (unframe (N u) (g u) i j)) =
      (fun i j ↦ H u v (unframe (N v) (g v) i j)) := funext fun i ↦ funext (mg u v i)
  rw [eq] at left
  exact congrFun (congrFun (inverse_unique left right) a) b

private theorem glue_inverse (cover : ScalarCover p L H)
    (ch : ∀ u, Chart d (δ u) (p u) (M u) (N u))
    (m : ∀ u, Metric (g u) (h u)) (mg : Matching L H N g) :
    ∃! y : I → I → A, ∀ u, pullInv (p u) (N u) y = h u := by
  have tr (u : U) (J K : I → I → R u) (jk : ∀ a b, ∑ i, J a i * K i b = if a = b then 1 else 0)
      (a b : I) : ∑ i, K i a * J b i = if a = b then 1 else 0 := by
    simp only [mul_comm (K _ a), jk, eq_comm (a := b) (b := a)]
  exact (glue_tensor (M := fun u a i ↦ N u i a) (N := fun u a i ↦ M u i a) cover
    (fun u ↦ tr u _ _ (ch u).jk) (fun u ↦ tr u _ _ (ch u).kj) h).mp (matching_inverse ch m mg)

private theorem metric_global (cover : ScalarCover p L H)
    (ch : ∀ u, Chart d (δ u) (p u) (M u) (N u)) (m : ∀ u, Metric (g u) (h u))
    {x y : I → I → A} (hx : ∀ u, pull (p u) (M u) x = g u)
    (hy : ∀ u, pullInv (p u) (N u) y = h u) : Metric x y := by
  have mapped (u : U) : Metric (fun a b ↦ p u (x a b)) (fun a b ↦ p u (y a b)) := by
    have tr (a b : I) : ∑ i, N u i a * M u b i = if a = b then 1 else 0 := by
      simp only [mul_comm (N u _ a), (ch u).jk, eq_comm (a := b) (b := a)]
    have raw := metric_unframe (ch u).jk (ch u).kj (m u)
    rw [← hx u, ← hy u] at raw
    have ex : unframe (N u) (pull (p u) (M u) x) = (fun a b ↦ p u (x a b)) :=
      funext fun a ↦ funext (cancel_frame (ch u).jk (p u) x a)
    have ey : unframe (fun a i ↦ M u i a) (pullInv (p u) (N u) y) = (fun a b ↦ p u (y a b)) :=
      funext fun a ↦ funext (cancel_frame (J := fun i j ↦ N u j i)
        (K := fun i j ↦ M u j i) tr (p u) y a)
    rwa [ex, ey] at raw
  refine ⟨fun a b ↦ cover.sep _ _ (fun u ↦ (mapped u).symm a b),
    fun a b ↦ cover.sep _ _ (fun u ↦ (mapped u).invSymm a b), ?_⟩
  intro a b
  apply cover.sep
  intro u
  simpa only [map_sum, map_mul, apply_ite (p u), map_one, map_zero] using (mapped u).inv a b


/-- Metric, inverse metric, and matter in the global frame. -/
structure FieldData (I A : Type*) where
  metric : I → I → A
  inverse : I → I → A
  matter : I → I → A

/-- Local solutions with matching metric and matter are equivalent to
a unique global solution *restricting to the supplied local data*. -/
theorem glue_solution_iff (cover : ScalarCover p L H)
    (ch : ∀ u, Chart d (δ u) (p u) (M u) (N u)) (hd : ∀ u, Partial (δ u))
    (m : ∀ u, Metric (g u) (h u)) {half Λ κ : A} (two : half + half = 1) :
    (Matching L H N g ∧ Matching L H N t ∧
     ∀ u, Field (g u) (h u)
       (ricci (curvature (δ u) (christoffel (δ u) (g u) (h u) (p u half))))
       (t u) (p u half) (p u Λ) (p u κ)) ↔
    ∃! w : FieldData I A, Metric w.metric w.inverse ∧
      Field w.metric w.inverse
        (ricci (curvature d (christoffel d w.metric w.inverse half))) w.matter half Λ κ ∧
      (∀ u, pull (p u) (M u) w.metric = g u) ∧
      (∀ u, pullInv (p u) (N u) w.inverse = h u) ∧
      (∀ u, pull (p u) (M u) w.matter = t u) := by
  have glue := glue_tensor cover (fun u ↦ (ch u).jk) (fun u ↦ (ch u).kj)
  constructor
  · rintro ⟨mg, mt, localField⟩
    obtain ⟨x, hx, ux⟩ := (glue g).mp mg
    obtain ⟨y, hy, uy⟩ := glue_inverse cover ch m mg
    obtain ⟨z, hz, uz⟩ := (glue t).mp mt
    have globalMetric := metric_global cover ch m hx hy
    refine ⟨⟨x, y, z⟩, ⟨globalMetric, ?_, hx, hy, hz⟩, ?_⟩
    · apply (field_covariance_joint ch hd globalMetric two cover.sep).mpr
      intro u
      rw [hx u, hy u, hz u]
      exact localField u
    · rintro ⟨x', y', z'⟩ ⟨_, _, hx', hy', hz'⟩
      exact congrArg₂ (fun a b ↦ FieldData.mk a b z') (ux x' hx') (uy y' hy') |>.trans
        (congrArg (FieldData.mk x y) (uz z' hz'))
  · rintro ⟨w, ⟨globalMetric, globalField, hx, hy, hz⟩, _⟩
    have match_of {a : I → I → A} {b : (u : U) → I → I → R u}
        (ha : ∀ u, pull (p u) (M u) a = b u) : Matching L H N b := by
      intro u v i j
      rw [← ha u, ← ha v, cancel_frame (ch u).jk, cancel_frame (ch v).jk]
      exact cover.comm _ _ _
    refine ⟨match_of hx, match_of hz, ?_⟩
    intro u
    rw [← hx u, ← hy u, ← hz u]
    exact field_covariance (ch u) (hd u) globalMetric two globalField

end GR
