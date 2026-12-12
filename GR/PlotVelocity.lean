import GR.PlotCurves

/-!
# Velocity, parallel fields and geodesics on the sheaf of plots

Velocity is an internal Delta-path. The connector equation is an
equality of maps into the internal path object. Restricting time
preserves this equation. The represented case is reflected as well
as preserved by passage to the sheaf.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth Formal Set
universe u v
variable {X : Space.{u}} {Y : Space.{v}} {J D : Set ℝ} {o : IsOpen J}

def asPath (sy : IsSheaf Y) : Morph (T Y) (exponential Delta Y) :=
  (sheafPaths sy).inv.comp (sample _)

def plotSpeed (sy : IsSheaf Y) (c : LineOf o Y) : LineOf o (exponential Delta Y) :=
  (asPath sy).comp (velocity o c)

def still (X : Space.{u}) : Morph X (T X) where
  app x := (zeroPath (X:=X) x).val
  natural {A B} φ x := by
    change X.map φ.tangent (X.map (includeBase A) x) = X.map (includeBase B) (X.map φ x)
    rw [← X.composition,← X.composition]
    exact congrArg (fun j => X.map j x) (Arrow.evaluate_base ((includeBase B).comp φ) (genericInf B))

def rest (sy : IsSheaf Y) := (asPath sy).comp (still Y)

theorem rest_value (X : Space.{u}) {A : Stage} (x : X.obj A) :
    (rest (complete_sheaf X)).app ((unitMap X).app x) =
      (pathUnit X).app (zeroPath (X:=X) x).val :=
  congrArg (asPath (complete_sheaf X)).app ((unitMap X).natural (includeBase A) x)

def PlotParallel (K : Connection X) (c : LineOf o (complete X)) (w : LineOf o (sheafT X)) :=
  (atZero _).comp w = c ∧
    K.map.comp (plotSpeed (path_sheaf X) w) = (rest (complete_sheaf X)).comp c

def PlotFall (K : Connection X) (c : LineOf o (complete X)) :=
  PlotParallel K c (plotSpeed (complete_sheaf X) c)

variable {K : Connector X} {c : LineOf o X}

theorem parallel_plot (s : Separated X) (w : Along c) :
    PlotParallel (connectionOf K) ((unitMap X).comp c) ((pathUnit X).comp w.val) ↔
      Horizontal K w := by
  let a := K.map.comp (velocity o w.val)
  let b := (still X).comp c
  have j : (connectionOf K).map.comp (plotSpeed (path_sheaf X) ((pathUnit X).comp w.val)) =
      (pathUnit X).comp a :=
    Morph.ext fun _ x => connector_value K ((velocity o w.val).app x)
  have r : (rest (complete_sheaf X)).comp ((unitMap X).comp c) = (pathUnit X).comp b :=
    Morph.ext fun _ x => rest_value X (c.app x)
  rw [PlotParallel,j,r]
  constructor
  · intro h
    have e : a = b := (sections _ _).injective (path_injective s (basic (time o))
      (congrArg (fun f => f.app (genericPoint (time o))) h.2))
    exact fun {_} x => congrArg (fun f => f.app x) e
  intro h
  refine ⟨Morph.ext fun A x => ?_,congrArg (pathUnit X).comp (show a = b from Morph.ext fun _ x => h x)⟩
  exact (path_base (X:=X) (A:=A) (w.val.app x)).trans (congrArg (unitMap X).app (w.property x))

theorem fall_plot (s : Separated X) :
    PlotFall (connectionOf K) ((unitMap X).comp c) ↔ FreeFall K c :=
  parallel_plot s (speed c)

theorem PlotParallel.cutTo {L : Connection X} {f : LineOf o (complete X)}
    {v : LineOf o (sheafT X)} (h : PlotParallel L f v) (l : IsOpen D) (i : D ⊆ J) :
    PlotParallel L (f.comp (Motion.cut o l i)) (v.comp (Motion.cut o l i)) :=
  ⟨congrArg (fun z => z.comp (Motion.cut o l i)) h.1,
    congrArg (fun z => z.comp (Motion.cut o l i)) h.2⟩

theorem PlotFall.cutTo {L : Connection X} {f : LineOf o (complete X)}
    (h : PlotFall L f) (l : IsOpen D) (i : D ⊆ J) :
    PlotFall L (f.comp (Motion.cut o l i)) := PlotParallel.cutTo h l i

end GR.Synthetic.Motion
