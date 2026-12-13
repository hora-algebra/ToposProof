import Lean

/-! Read the types and transitive axioms of the declarations in compiled modules.
Names and level arguments are retained. Local binder names and source metadata
are discarded. The wire representation uses backwards references to subterms. -/
namespace ToposProof.Inventory
open Lean

private def path : Name → Json
  | .anonymous => .null
  | .str p s => .arr #[path p, .str s]
  | .num p i => .arr #[path p, toJson i]

private def level : Level → Json
  | .zero => toJson 0
  | .param n => .arr #["param", path n]
  | .mvar i => .arr #["mvar", path i.name]
  | .succ a => .arr #["succ", level a]
  | .max a b => .arr #["max", level a, level b]
  | .imax a b => .arr #["imax", level a, level b]

private def binder : BinderInfo → Json
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit => "instance"

private structure Terms where
  refs : ExprStructMap Nat := {}
  index : Std.HashMap String Nat := {}
  nodes : Array Json := #[]

private partial def put (e : Expr) : StateT Terms (Except String) Nat := do
  if let some i := (← get).refs.get? e then return i
  if let .mdata _ b := e then return ← put b
  let node : Json ← match e with
    | .bvar i => pure (.arr #["bound", toJson i])
    | .sort l => pure (.arr #["sort", level l])
    | .const n u => pure (.arr #["const", path n, toJson (u.map level)])
    | .lit (.natVal n) => pure (.arr #["nat", toJson n])
    | .lit (.strVal s) => pure (.arr #["str", s])
    | .app f x => pure (.arr #["app", toJson (← put f), toJson (← put x)])
    | .lam _ t b c => pure (.arr #["lam", binder c, toJson (← put t), toJson (← put b)])
    | .forallE _ t b c => pure (.arr #["all", binder c, toJson (← put t), toJson (← put b)])
    | .letE _ t v b d => pure (.arr #["let", toJson (← put t), toJson (← put v),
                                       toJson (← put b), toJson d])
    | .proj n i x => pure (.arr #["proj", path n, toJson i, toJson (← put x)])
    | _ => throw "nonclosed expression"
  let key := node.compress
  let st ← get
  let i := st.index.getD key st.nodes.size
  if i == st.nodes.size then
    set { refs := st.refs.insert e i, index := st.index.insert key i, nodes := st.nodes.push node : Terms }
  else
    set { st with refs := st.refs.insert e i }
  return i

private def shape (c : ConstantInfo) : Except String Json := do
  if c.type.hasMVar || c.type.hasFVar || c.type.hasLooseBVars then throw "open statement"
  let (root, st) ← (put c.type).run {}
  return .arr #[toJson (c.levelParams.map path), toJson root, .arr st.nodes]

private def kind : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .opaqueInfo _ => "opaque"

def write (target : System.FilePath) (modules : Array Name) : CoreM Unit := do
  let env ← getEnv
  let out ← IO.FS.Handle.mk target .write
  for m in env.header.moduleNames, data in env.header.moduleData do
    if modules.contains m then
      for c in data.constants do
        let name := c.name
        let .ok ast := shape c | throwError "cannot record type of {name}"
        let axioms ← collectAxioms name
        let user := !name.isInternal && !isPrivateName name
        let row := Json.arr #[m.toString, name.toString, kind c, toJson user, toJson c.isUnsafe,
                              toJson (axioms.map Name.toString), ast]
        out.putStrLn row.compress
  out.flush

end ToposProof.Inventory
