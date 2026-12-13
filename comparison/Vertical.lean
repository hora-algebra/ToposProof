import gravity.Overlap
import gravity.Relative
import comparison.RelativeTerms
import comparison.Square
import comparison.SignTest

/-! Read the solution formula one spacetime point at a time. All eleven
clauses below are rebuilt independently of the existential's body. -/
namespace ToposProof.Gravity.Vertical
open Base Model Four Coordinates Koszul ChartProblem

abbrev inputs := aux :: args
abbrev site := vec :: inputs
abbrev nearTy := Ty.arr vec (.arr d ΓType)

def push {a : Ty} {g h : Ctx} (s : ToposProof.Sub g h) (t : Tm h a) :
    ToposProof.Sub (a :: g) h
  | _, .z => t
  | _, .s i => s i

def base : ToposProof.Sub ctx site := fun i => .var i.s.s.s.s.s.s
def sum : Tm site sumTy := .var (.s (.s (.s (.s (.s .z)))))
def x : Tm site vec := .var .z

def matrix : Tm site mat := .bin .app (.un .fst (.var (.s (.s .z)))) x
def velocity : Tm site vec := .bin .app (.un .snd (.var (.s (.s .z)))) x
def prescribed : Tm site datum := .var (.s (.s (.s .z)))
def cosmological : Tm site r := .bin .app (.un .fst prescribed) x
def coupling : Tm site r := .bin .app (.un .fst (.un .snd prescribed)) x
def source : Tm site pairTy := .bin .app (.un .snd (.un .snd prescribed)) x
def inferred : Tm site aux := .var (.s .z)
def metric : Tm site (.arr vec pairTy) := .un .fst inferred
def pairing : Tm site pairTy := .bin .app metric x
def connection : Tm site (.arr vec ΓType) := .un .fst (.un .snd inferred)
def symbol : Tm site ΓType := .bin .app connection x
def far : Tm site nearTy := sub (push (push base connection) x) Terms.along
def curve : Tm site rateTy := .bin .app (.un .fst (.un .snd (.un .snd inferred))) x
def ricci : Tm site pairTy := .bin .app (.un .fst (.un .snd (.un .snd (.un .snd inferred)))) x
def trace : Tm site r := .bin .app (.un .snd (.un .snd (.un .snd (.un .snd inferred)))) x

def standard : Form inputs := wk (wk (wk Conditions.standard))
def perfect := sub (push (push base sum) matrix) Conditions.perfect
def represents := Tm.bin .eq pairing (sub (push (push base sum) matrix) Components.pair)
def linear := sub (push base symbol) Jet.ConnectionLinear.term
def torsion := sub (push base symbol) Terms.symmetric
def parallel := sub (push (push (push (push base metric) x) symbol) pairing) Terms.parallel
def measured := sub (push (push (push base symbol) far) curve) Jet.Measured.term
-- The patch proof pairs the trace law with its uniqueness consequence.
def traceLaw := (Overlap.split Jet.RicciTrace.term).1
def contraction := sub (push (push (push base sum) curve) ricci) traceLaw
def scalar := sub (push (push (push (push base sum) pairing) ricci) trace) Terms.scalar
def signature := sub (push base pairing) Conditions.lorentz
def observer := sub (push (push base pairing) velocity) Order.observer
def bilinear := sub (push base source) Jet.RicciLinear.term
def field := sub (push (push (push (push (push (push base pairing) ricci)
    trace) cosmological) coupling) source) Terms.equation

def everywhere (t : Form site) : Form inputs := .bind .all t

def geometric : Form inputs :=
  .bin .conj standard (.bin .conj (everywhere perfect) (.bin .conj (everywhere represents)
    (.bin .conj (.bin .conj (everywhere linear) (.bin .conj (everywhere torsion)
      (everywhere parallel))) (.bin .conj (everywhere measured)
       (.bin .conj (everywhere contraction) (everywhere scalar))))))

def physical : Form inputs := .bin .conj (everywhere (.bin .conj signature observer))
  (.bin .conj (everywhere bilinear) (everywhere field))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem original : full = .bin .conj geometric physical := rfl

#print axioms original
end ToposProof.Gravity.Vertical
