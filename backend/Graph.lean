import Lean.Elab.Command
import metatheory.Link

/-! A term elaborator for large generated witnesses. The only instructions
construct ordinary applications of a fixed list of constants. Lean checks the
result as a definition at the explicit `Witness` type. -/
/-- An explicit conclusion at a substitution boundary. Kernel conversion
checks the supplied type. The result is definitionally the original proof,
so its erasure contains exactly the same bytes. -/
def ToposProof.Deriv.ascribe {g : ToposProof.Ctx} {h : ToposProof.Hyps g}
    (p : ToposProof.Form g) (d : ToposProof.Deriv h p) : ToposProof.Deriv h p := d

namespace ToposProof.Graph
open Lean Elab Term

private def nodes : Array Name := #[
  ``Deriv.ascribe, ``Ty, ``Ty.atom, ``Ty.one, ``Ty.prop, ``Ty.prod, ``Ty.arr, ``Var.z, ``Var.s,
  ``Null.unit, ``Null.top, ``Null.bot, ``Unary.fst, ``Unary.snd,
  ``Binary.pair, ``Binary.app, ``Binary.eq, ``Binary.conj, ``Binary.disj, ``Binary.imp,
  ``Binder.lam, ``Binder.all, ``Binder.ex, ``Tm.var, ``Tm.lit, ``Tm.un, ``Tm.bin, ``Tm.bind,
  ``Form, ``shift, ``Deriv.hyp, ``Deriv.truth, ``Deriv.absurd, ``Deriv.intro, ``Deriv.mp,
  ``Deriv.both, ``Deriv.first, ``Deriv.second, ``Deriv.left, ``Deriv.right, ``Deriv.cases,
  ``Deriv.gen, ``Deriv.inst, ``Deriv.witness, ``Deriv.unpack, ``Deriv.refl,
  ``Deriv.rewrite, ``Deriv.beta, ``Deriv.projL, ``Deriv.projR, ``Deriv.eta,
  ``Deriv.unique, ``Deriv.ext, ``Deriv.iff]

private def symbol (tag : String) : TermElabM Expr := do
  match tag with
  | "List.nil" => return mkConst ``List.nil [.zero]
  | "List.cons" => return mkConst ``List.cons [.zero]
  | "Option" => return mkConst ``Option [.zero]
  | "Option.some" => return mkConst ``Option.some [.zero]
  | "Eq.refl" => return mkConst ``Eq.refl [.succ .zero]
  | _ =>
    if let some n := tag.toNat? then
      if n ≤ 255 then return mkRawNatLit n
    let name := `ToposProof ++ tag.toName
    unless nodes.contains name do throwError "Unknown constructor {tag}"
    return mkConst name

private def build (src : String) : TermElabM Expr := do
  let mut table : Array Expr := #[]
  for entry in src.splitOn " " do
    let head :: refs := entry.splitOn "," | throwError "Empty node"
    let mut e ← symbol head
    for ref in refs do
      let some i := ref.toNat? | throwError "Malformed index {ref}"
      let some arg := table[i]? | throwError "Undeclared node {i}"
      e := mkApp e arg
    table := table.push e
  let some result := table.back? | throwError "Empty graph"
  return result

elab "tpWitness% " code:str : term <= expected => do
  unless expected.isAppOfArity ``Wire.Witness 2 do throwError "Expected a TPW witness"
  let stmt := expected.appFn!.appArg!
  let bytes := expected.appArg!
  let deriv ← build code.getString
  let same := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Wire.Bytes) bytes
  return mkApp4 (mkConst ``Wire.Witness.mk) stmt bytes deriv same

elab "tpBytes% " code:str : term => do
  let mut result := mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat)
  for value in (code.getString.splitOn " ").reverse do
    let some n := value.toNat? | throwError "Malformed byte"
    unless n ≤ 255 do throwError "Byte out of range"
    result := mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit n) result
  return result
end ToposProof.Graph
