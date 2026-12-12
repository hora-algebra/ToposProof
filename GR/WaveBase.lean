import GR.Infinitesimal

/-! Restricting a natural observable on all S-algebras to T-algebras along
a homomorphism S → T commutes with taking its infinitesimal derivatives. -/

namespace GR.SDG

variable {S T U I : Type} [CommRing S] [CommRing T] [CommRing U]

/-- Extension of the base ring on observables, by restriction of stages. -/
def baseChange (I : Type) (f : S →+* T) : Obs S I →+* Obs T I where
  toFun F := ⟨fun A => F.val (Stage.restrict ⟨T, f⟩ A),
    fun A B p hp x => F.property (Stage.restrict ⟨T, f⟩ A) (Stage.restrict ⟨T, f⟩ B)
      p (fun s => hp (f s)) x⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem baseChange_const (I : Type) (f : S →+* T) (s : S) :
    baseChange I f (const I s) = const I (f s) := rfl

theorem baseChange_coord (f : S →+* T) (i : I) :
    baseChange I f (coord S i) = coord T i := rfl

theorem baseChange_deriv [DecidableEq I] (f : S →+* T) (i : I) (F : Obs S I) :
    baseChange I f (deriv i F) = deriv i (baseChange I f F) := rfl

theorem baseChange_id (F : Obs S I) :
    baseChange I (RingHom.id S) F = F := rfl

theorem baseChange_comp (f : S →+* T) (g : T →+* U) (F : Obs S I) :
    baseChange I (g.comp f) F = baseChange I g (baseChange I f F) := rfl

end GR.SDG
