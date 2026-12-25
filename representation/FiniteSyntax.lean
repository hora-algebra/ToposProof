import representation.Signature

/-! Formulas for finite dimension, isomorphism, indecomposability and
finiteness of a collection of classes. Each is a typed formula of the
internal language. The dimension and the number of classes are external
natural numbers, so the definitions are schemas. -/
namespace ToposProof.FiniteSyntax
open VectorSyntax (ctx)

abbrev R := Ty.atom 0
abbrev V := Ty.atom 1
abbrev W := Ty.atom 2
abbrev op (a b c : Ty) := Ty.arr a (.arr b c)
abbrev app₂ {g : Ctx} {a b c : Ty} (f : Tm g (op a b c)) (x : Tm g a) (y : Tm g b) : Tm g c :=
  .bin .app (.bin .app f x) y

/-- The n-fold product, associated to the left. -/
def pow (a : Ty) : Nat → Ty
  | 0 => .one
  | n + 1 => .prod (pow a n) a

/-! ## Finite dimension -/

/-- The linear combination of a tuple of vectors with a tuple of scalars. -/
def combination {g : Ctx} (zero : Tm g V) (plus : Tm g (op V V V)) (smul : Tm g (op R V V)) :
    (n : Nat) → Tm g (pow R n) → Tm g (pow V n) → Tm g V
  | 0, _, _ => zero
  | n + 1, a, v => app₂ plus (combination zero plus smul n (.un .fst a) (.un .fst v))
      (app₂ smul (.un .snd a) (.un .snd v))

-- Positions of the operations in the context of the vector space theory.
def plusV : Var ctx (op V V V) := .s (.s (.s (.s (.s .z))))
def smulV : Var ctx (op R V V) := .s (.s (.s (.s (.s (.s .z)))))
def zeroV : Var ctx V := .s (.s (.s (.s (.s (.s (.s (.s .z)))))))

/-- With `x : V` and `v : V^n` in context, `x` has exactly one tuple of coordinates. -/
def coordinates (n : Nat) : Form (V :: pow V n :: ctx) :=
  .bind (.ex (a := pow R n)) (.bin .conj
    (.bin .eq (.var (.s .z)) (combination (.var (.s (.s (.s zeroV)))) (.var (.s (.s (.s plusV))))
      (.var (.s (.s (.s smulV)))) n (.var .z) (.var (.s (.s .z)))))
    (.bind (.all (a := pow R n)) (.bin .imp
      (.bin .eq (.var (.s (.s .z))) (combination (.var (.s (.s (.s (.s zeroV)))))
        (.var (.s (.s (.s (.s plusV))))) (.var (.s (.s (.s (.s smulV)))))
        n (.var .z) (.var (.s (.s (.s .z))))))
      (.bin .eq (.var .z) (.var (.s .z))))))

/-- There is a basis with `n` elements. -/
def finiteFree (n : Nat) : Form ctx :=
  .bind (.ex (a := pow V n)) (.bind (.all (a := V)) (coordinates n))

/-! ## Indecomposability -/

/-- The variable is an additive and homogeneous endomorphism of `V`. -/
def linear : Form (.arr V V :: ctx) :=
  .bin .conj
    (.bind (.all (a := V)) (.bind (.all (a := V)) (.bin .eq
      (.bin .app (.var (.s (.s .z))) (app₂ (.var (.s (.s (.s plusV)))) (.var (.s .z)) (.var .z)))
      (app₂ (.var (.s (.s (.s plusV)))) (.bin .app (.var (.s (.s .z))) (.var (.s .z)))
        (.bin .app (.var (.s (.s .z))) (.var .z))))))
    (.bind (.all (a := R)) (.bind (.all (a := V)) (.bin .eq
      (.bin .app (.var (.s (.s .z))) (app₂ (.var (.s (.s (.s smulV)))) (.var (.s .z)) (.var .z)))
      (app₂ (.var (.s (.s (.s smulV)))) (.var (.s .z)) (.bin .app (.var (.s (.s .z))) (.var .z))))))

def idempotent : Form (.arr V V :: ctx) :=
  .bind (.all (a := V)) (.bin .eq
    (.bin .app (.var (.s .z)) (.bin .app (.var (.s .z)) (.var .z)))
    (.bin .app (.var (.s .z)) (.var .z)))

def isZero : Form (.arr V V :: ctx) :=
  .bind (.all (a := V)) (.bin .eq (.bin .app (.var (.s .z)) (.var .z)) (.var (.s (.s zeroV))))

def isIdentity : Form (.arr V V :: ctx) :=
  .bind (.all (a := V)) (.bin .eq (.bin .app (.var (.s .z)) (.var .z)) (.var .z))

/-- Every linear idempotent is zero or the identity. The zero space qualifies. -/
def primitive : Form ctx :=
  .bind (.all (a := .arr V V)) (.bin .imp (.bin .conj linear idempotent)
    (.bin .disj isZero isIdentity))

/-- The space is not the zero space. -/
def nonzero : Form ctx :=
  .bin .imp (.bind (.all (a := V)) (.bin .eq (.var .z) (.var (.s zeroV)))) (.lit .bot)

def indecomposable : Form ctx := .bin .conj nonzero primitive

/-! ## Internal isomorphism

The operations are addition and scaling on `V` and on `W`, over the same scalars. -/

abbrev isoCtx : Ctx := [op V V V, op R V V, op W W W, op R W W]

def respects {g : Ctx} {a b : Ty} (f : Tm g (.arr a b)) (plus : Tm g (op a a a))
    (smul : Tm g (op R a a)) (plus' : Tm g (op b b b)) (smul' : Tm g (op R b b)) : Form g :=
  .bin .conj
    (.bind (.all (a := a)) (.bind (.all (a := a)) (.bin .eq
      (.bin .app (wk (wk f)) (app₂ (wk (wk plus)) (.var (.s .z)) (.var .z)))
      (app₂ (wk (wk plus')) (.bin .app (wk (wk f)) (.var (.s .z)))
        (.bin .app (wk (wk f)) (.var .z))))))
    (.bind (.all (a := R)) (.bind (.all (a := a)) (.bin .eq
      (.bin .app (wk (wk f)) (app₂ (wk (wk smul)) (.var (.s .z)) (.var .z)))
      (app₂ (wk (wk smul')) (.var (.s .z)) (.bin .app (wk (wk f)) (.var .z))))))

def cancels {g : Ctx} {a b : Ty} (f : Tm g (.arr a b)) (h : Tm g (.arr b a)) : Form g :=
  .bind (.all (a := a)) (.bin .eq (.bin .app (wk h) (.bin .app (wk f) (.var .z))) (.var .z))

/-- `f : V → W` is linear and `h : W → V` is its inverse. Then `h` is linear as well. -/
def inversePair : Form (.arr W V :: .arr V W :: isoCtx) :=
  .bin .conj
    (respects (.var (.s .z)) (.var (.s (.s .z))) (.var (.s (.s (.s .z))))
      (.var (.s (.s (.s (.s .z))))) (.var (.s (.s (.s (.s (.s .z)))))))
    (.bin .conj (cancels (.var (.s .z)) (.var .z)) (cancels (.var .z) (.var (.s .z))))

/-- There is a linear isomorphism from `V` to `W`. -/
def isomorphic : Form isoCtx :=
  .bind (.ex (a := .arr V W)) (.bind (.ex (a := .arr W V)) inversePair)

/-! ## Finitely many classes

The sort `U` is a declared universe of codes. The context names two relations on it:
the decoded spaces are isomorphic, and the decoded space is primitive. -/

abbrev U := Ty.atom 3
abbrev codeCtx : Ctx := [op U U .prop, .arr U .prop]

/-- The code `x` is isomorphic to one of the entries of a tuple. -/
def listed {g : Ctx} (iso : Tm g (op U U .prop)) (x : Tm g U) :
    (n : Nat) → Tm g (pow U n) → Form g
  | 0, _ => .lit .bot
  | n + 1, c => .bin .disj (listed iso x n (.un .fst c)) (app₂ iso x (.un .snd c))

/-- Some list of `n` codes meets every class of primitive codes. -/
def finiteType (n : Nat) : Form codeCtx :=
  .bind (.ex (a := pow U n)) (.bind (.all (a := U)) (.bin .imp
    (.bin .app (.var (.s (.s (.s .z)))) (.var .z))
    (listed (.var (.s (.s .z))) (.var .z) n (.var (.s .z)))))

end ToposProof.FiniteSyntax
