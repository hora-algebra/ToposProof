import representation.IsoFormula
import representation.PrimitiveFormula
import representation.MatrixCodes

/-! The two relations on codes are the interpretations of the formulas
`isomorphic` and `primitive`. Each is evaluated in the topos over the current
stage, on the spaces named by the codes. -/
namespace ToposProof.Representations.CodeFamily
open Presheaf Base Model FiniteSyntax
noncomputable section
variable {K : Type} [Field K] {C : Small.{0}} (F : CodeFamily K C) {i j : C.Obj}

theorem sameClass_formula (c d : F.codes.obj i) (u : C.Hom j i) :
    (F.sameClass.app (c, d)).mem u ↔ Holds (eval isomorphic
      (isoEnv ((F.decode c).pull (post u)) ((F.decode d).pull (post u)))) :=
  (iso_formula_slice j _ _).symm

theorem primitiveCode_formula (c : F.codes.obj i) (u : C.Hom j i) :
    (F.primitiveCode.app c).mem u ↔
      Holds (eval primitive ((F.decode c).pull (post u)).symbols.ops) :=
  (primitive_slice _).symm

#print axioms sameClass_formula
#print axioms primitiveCode_formula
end
end ToposProof.Representations.CodeFamily
