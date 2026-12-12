import GR.CurveLifting

/-!
# Restriction of the infinitesimal clock and local curve data

Open time inclusions preserve the unit tangent exactly. This permits
the use of arbitrary local representatives to define curves which
need more than one spacetime chart.
-/
noncomputable section
namespace GR.Synthetic.Motion
open GR.Smooth GR.Evolution Fan Set Filter
open scoped Topology
universe u
variable {X : Space.{u}} {J L : Set ℝ} {o : IsOpen J}
  {c : LineOf o X} {K : Connector X} {w : Along c} {a : ℝ}

def Along.cutTo (w : Along c) (l : IsOpen L) (sub : L ⊆ J) : Along (c.comp (cut o l sub)) :=
  ⟨w.val.comp (cut o l sub),fun _ => w.property _⟩

theorem Horizontal.cutTo (h : Horizontal K w) (l : IsOpen L) (sub : L ⊆ J) :
    Horizontal K (w.cutTo l sub) :=
  fun s => h ((cut o l sub).app s)

theorem FreeFall.cutTo (h : FreeFall K c) (l : IsOpen L) (sub : L ⊆ J) :
    FreeFall K (c.comp (cut o l sub)) :=
  Horizontal.cutTo h l sub

def Presents (c : LineOf o X) (x : ℝ → X.obj body) :=
  ∀ t, ∀ m : t ∈ J, c.app (instant o m) = x t

def Near (x : ℝ → X.obj body) (a : ℝ) :=
  ∃ D : Set ℝ, ∃ h : IsOpen D, a ∈ D ∧ ∃ c : LineOf h X, Presents c x

def SmoothPath (X : Space.{u}) (J : Set ℝ) (x : ℝ → X.obj body) :=
  ∀ t ∈ J, Near (X:=X) x t

theorem Presents.cutTo {x : ℝ → X.obj body} (h : Presents c x) (l : IsOpen L) (sub : L ⊆ J) :
    Presents (c.comp (cut o l sub)) x := fun _ m => h _ (sub m)

theorem Presents.unique {x : ℝ → X.obj body} {d : LineOf o X} (s : ProbeSeparated X)
    (h : Presents c x) (k : Presents d x) : c = d := by
  apply s
  intro p
  obtain ⟨t,m,e⟩ := all_instants o (bodyPoint p)
  rw [← e]
  exact (h t m).trans (k t m).symm

theorem interval_inside {a : ℝ} {S : Set ℝ} (h : S ∩ J ∈ 𝓝 a) :
    ∃ D : Interval J, a ∈ D.carrier ∧ D.carrier ⊆ S := by
  obtain ⟨b,d,m,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact ⟨⟨Ioo b d,isOpen_Ioo,isPreconnected_Ioo,fun _ ht => (k ht).2⟩,m,fun _ ht => (k ht).1⟩

theorem SmoothPath.around {x : ℝ → X.obj body} (s : SmoothPath X J x) (o : IsOpen J)
    (m : a ∈ J) :
    ∃ D : Interval J, a ∈ D.carrier ∧ ∃ c : LineOf D.opened X, Presents c x := by
  obtain ⟨V,op,b,c,h⟩ := s _ m
  obtain ⟨D,d,k⟩ := interval_inside (inter_mem (op.mem_nhds b) (o.mem_nhds m))
  exact ⟨D,d,_,h.cutTo D.opened k⟩

theorem constant_locally {E : ℝ → Type u} {v w : ∀ t, E t}
    (o : IsOpen J) (con : IsPreconnected J) (m : a ∈ J) (e : v a = w a)
    (h : ∀ t ∈ J, ∃ S ∈ 𝓝 t, ∀ b ∈ S, v b = w b → ∀ r ∈ S, v r = w r) :
    ∀ t ∈ J, v t = w t := by
  let D := {t ∈ J | v t = w t}
  have op : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨k,r⟩
    obtain ⟨S,p,j⟩ := h t k
    exact mem_of_superset (inter_mem (o.mem_nhds k) p) fun _ i =>
      ⟨i.1,j t (mem_of_mem_nhds p) r _ i.2⟩
  have cl : closure D ∩ J ⊆ D := by
    rintro t ⟨p,k⟩
    obtain ⟨S,b,r⟩ := h t k
    obtain ⟨q,j,i⟩ := ((mem_closure_iff_frequently.mp p).and_eventually
      (eventually_mem_set.mpr b)).exists
    exact ⟨k,r q i j.2 t (mem_of_mem_nhds b)⟩
  exact fun _ i => (con.subset_of_closure_inter_subset op ⟨a,m,m,e⟩ cl i).2

end GR.Synthetic.Motion
