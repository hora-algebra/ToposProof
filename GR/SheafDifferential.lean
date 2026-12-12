import GR.SheafAtlasMap

/-!
# The internal differential on sheaves

Postcomposition on internal paths respects the projection and
recovers the original differential on every local representative.
The same statement holds simultaneously in every slot of a tuple.
-/
noncomputable section
namespace GR.Synthetic.Formal
universe u v w
variable {X : Space.{u}} {Y : Space.{v}} {Z : Space.{w}} {A : Stage} {K : Type}

def derivative (f : Morph X Y) : Morph (exponential Delta X) (exponential Delta Y) where
  app z := {
    app φ t := f.app (z.app φ t)
    natural φ ψ t := (f.natural _ _).trans (congrArg f.app (z.natural φ ψ t)) }
  natural _ _ := rfl

theorem derivative_base (f : Morph X Y) :
    (atZero Y).comp (derivative f) = f.comp (atZero X) := rfl

def along (K : Type) (f : Morph X Y) : Morph (based X K) (based Y K) :=
  Fibre.map K f (derivative f) (derivative_base f)

theorem pathRead_value (s : IsSheaf X) (W : Test) (z : (exponential Delta X).obj W.alg) :
    pathRead s W z = z.app (includeBase W.alg) ((sample D).app (genericInf W.alg)) :=
  X.identity _

theorem derivative_value (sx : IsSheaf X) (sy : IsSheaf Y) (f : Morph X Y)
    (W : Test) (z : (exponential Delta X).obj W.alg) :
    pathRead sy W ((derivative f).app z) = f.app (pathRead sx W z) := by
  rw [pathRead_value,pathRead_value]
  rfl

theorem derivative_on (f : Morph (complete X) (complete Y)) (p : Morph Z X) (q : Morph Z Y)
    (h : f.comp ((unitMap _).comp p) = (unitMap _).comp q) :
    (derivative f).comp ((pathUnit X).comp (T.map p)) = (pathUnit Y).comp (T.map q) := by
  apply formal_ext (path_sheaf Y)
  intro W z
  apply (pathRead (complete_sheaf Y) W).injective
  change pathRead _ _ ((derivative f).app ((pathUnit X).app (p.app z))) =
    pathRead _ _ ((pathUnit Y).app (q.app z))
  erw [derivative_value (complete_sheaf X),pathRead_unit,pathRead_unit]
  exact congrArg (fun t => t.app z) h

theorem along_on (f : Morph (complete X) (complete Y)) (p : Morph Z X) (q : Morph Z Y)
    (h : f.comp ((unitMap _).comp p) = (unitMap _).comp q) (z : PathTuple Z K A) :
    (along K f).app ((tupleUnit X K).app (z.along p)) = (tupleUnit Y K).app (z.along q) :=
  Fibre.ext (congrArg (fun t => t.app z.atPoint) h)
    (fun i => congrArg (fun t => t.app (z.paths i)) (derivative_on f p q h))

end GR.Synthetic.Formal
