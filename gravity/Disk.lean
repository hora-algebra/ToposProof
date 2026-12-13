import gravity.Line
import GR.SheafTuples

/-! The joint first-order disk. Different coordinates in a single block
annihilate each other. Coordinates in successive blocks need not do so. -/
namespace ToposProof.Gravity.Disk
open GR.Synthetic GR.Synthetic.Formal GR.Smooth
noncomputable section
variable (L : Block) {A B : Stage}

abbrev pts (A : Stage) := {t : L.Slot → A.ring // JointZero t}

abbrev raw : Space.{0} where
  obj := pts L
  map φ x := ⟨fun i => φ.hom (x.val i),
    fun i j => by rw [← map_mul, x.property i j, map_zero]⟩
  identity _ := rfl
  composition _ _ _ := rfl

theorem gluing : Gluing (raw L) := by
  intro T V k mem z hz
  have agree (i : L.Slot) (x y : Point T.dom) :=
    congrArg (fun s => s.val i) (hz x y)
  choose f hf uniq using fun i =>
    gluing_line T V k mem (fun x => (z x).val i) (agree i)
  have e (i : L.Slot) (x : Point T.dom) : (T.res (k x)).hom (f i) = (z x).val i := hf i x
  have joint : JointZero f := by
    intro i j
    apply gluing_line.local_eq T
    intro x
    refine ⟨V x,k x,mem x,?_⟩
    change (T.res (k x)).hom (f i * f j) = (T.res (k x)).hom 0
    rw [map_mul,e,e,(z x).property i j,map_zero]
  exact ⟨⟨f,joint⟩, fun x => Subtype.ext (funext fun i => hf i x),
    fun u hu => Subtype.ext (funext fun i =>
      uniq i (u.val i) fun x => congrArg (fun s => s.val i) (hu x))⟩

abbrev W : Sheaf := ⟨sampled (raw L), (gluing L).sheaf⟩

def coordinate (i : L.Slot) : Hom (W L) line where
  app x := ⟨fun T φ => (x.val T φ).val i,
    fun T U φ ψ => congrArg (fun p => p.val i) (x.natural T U φ ψ)⟩
  natural _ _ := rfl

abbrev Joint {K : Type} (t : K → R.obj A) := ∀ i j, t i * t j = 0

theorem orthogonal (x : (W L).space.obj A) : Joint (fun i => (coordinate L i).app x) :=
  fun i j => Sample.ext fun T φ => (x.val T φ).property i j

theorem ext {x y : (W L).space.obj A}
    (h : ∀ i, (coordinate L i).app x = (coordinate L i).app y) : x = y :=
  Sample.ext fun T φ => Subtype.ext (funext fun i => congrArg (read T φ) (h i))

def pack (x : L.Slot → R.obj A) (h : Joint x) : (W L).space.obj A where
  val T φ := ⟨fun i => read T φ (x i),
    fun i j => by rw [← map_mul, h i j, map_zero]⟩
  natural T U φ ψ := Subtype.ext (funext fun i => (x i).natural T U φ ψ)

theorem coord_pack (x : L.Slot → R.obj A) (h : Joint x) (i : L.Slot) :
    (coordinate L i).app (pack L x h) = x i := rfl

abbrev generic (A : Stage) : pts L (L.extend A) :=
  ⟨L.parameter A, fun i j => L.mixed_zero (L.base_param _ i) (L.base_param _ j)⟩

abbrev evaluate (x : pts L A) := L.evaluate (Arrow.id A) x.val x.property

theorem eval_base (x : pts L A) :
    (evaluate L x).comp (L.includeConst A) = Arrow.id A :=
  Arrow.ext (L.eval_const _ _ x.property)

theorem eval_generic (x : pts L A) :
    (raw L).map (evaluate L x) (generic L A) = x :=
  Subtype.ext (funext (L.eval_param _ _ _))

theorem generic_map (φ : Arrow A B) :
    (raw L).map (L.map φ) (generic L A) = generic L B :=
  Subtype.ext (funext (L.map_param φ))

theorem const_map (φ : Arrow A B) :
    (L.map φ).comp (L.includeConst A) = (L.includeConst B).comp φ :=
  Arrow.ext (L.map_const φ)

theorem eval_map (φ : Arrow A B) (t : pts L A) :
    φ.comp (evaluate L t) = (evaluate L ((raw L).map φ t)).comp (L.map φ) := by
  apply L.arrow_ext
  · apply Arrow.ext
    intro x
    change φ.hom (L.evalRing (Arrow.id A) _ t.property ((L.includeConst A).hom x)) =
      L.evalRing (Arrow.id B) _ ((raw L).map φ t).property ((L.map φ).hom ((L.includeConst A).hom x))
    rw [L.map_const, L.eval_const, L.eval_const]
    rfl
  · intro i
    change φ.hom ((evaluate L t).hom _) =
      (evaluate L ((raw L).map φ t)).hom ((L.map φ).hom _)
    rw [L.map_param]
    unfold evaluate
    rw [L.eval_param, L.eval_param]

end
end ToposProof.Gravity.Disk
