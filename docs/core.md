# ToposProof/1

This is the pure fragment. A source file contains a closed theorem and a proof.
Try [symmetry](../examples/symmetry.json) for a proof that transports reflexivity
along an equality, or [existence](../examples/existence.json) for local reasoning.
From the root, with Python 3.11 or newer and no third-party packages, run

```sh
python3 -I -S toposproof.py compile examples/symmetry.json > symmetry.cert
python3 -I -S toposproof.py check symmetry.cert
python3 -B -m unittest -v
```

The second process sees only the certificate. It prints the accepted proposition
with numerical indices. Compare this output with the intended statement.
A certificate authenticates no author or file. Replacing both the proposition
and its proof with a different valid theorem can succeed.

## Judgments and notation

Write a node `op a b` as the JSON array `["op",a,b]`. Even nullary
operators take brackets. Types are the strings `"One"`, `"Prop"`, or nodes
`atom A`, `prod A B`, `arr A B`. An atom name is an uninterpreted object
symbol. Interpret repeated names identically. Names are ASCII identifiers
beginning with a letter or underscore. A context Γ is a list of types, newest
first. Its intended interpretation is a finite product, empty product 1.
Γ ⊢ t : A denotes a term in that context. The intended type of truth values
is the subobject classifier Ω. No assumption says every object has a point.

| Term | Typing under Γ |
|---|---|
| var i | Γ[i], starting at zero |
| unit | One |
| pair x y | prod A B for x : A and y : B |
| fst p, snd p | A, B respectively for p : prod A B |
| lam A t | arr A B when A,Γ ⊢ t : B |
| app f x | B for f : arr A B and x : A |
| top, bot | Prop |
| conj P Q, disj P Q, imp P Q | Prop for P,Q : Prop |
| eq x y | Prop for x,y of the same type |
| all A P, ex A P | Prop when A,Γ ⊢ P : Prop |

Comprehension {x : A | P} is the predicate `lam A P` in the power object
Ωᴬ. Membership is application. This version has no primitive subtype former.
Quantifiers may range over predicates. Negation abbreviates implication to bot.

A simultaneous substitution Γ → Δ supplies a Δ-term of type Γ[i] for each i.
It acts homomorphically and lifts under every binder by fixing index 0 and
weakening each image by one. Weakening increments free indices only.
P[t] replaces the newest variable with t and decrements the remaining free
indices. In [the Lean metatheory](../metatheory/Substitution.lean), indices
carry their types. The theorem `substitution` states that successive simultaneous
substitutions agree with pointwise composition. `weakening` commutes lifted
substitution with weakening. `capture` reduces λy.λz.x after substituting the
free y for x to a body at index 2. This proves syntactic facts for the typed
calculus. The [binary bridge](wire.md) rechecks individual derivations in Lean. The Python implementation itself has no correctness proof.

## Checking a derivation

A judgment Γ | H ⊢ G has a stack H of propositions in Γ. The initial stacks
are empty. The table specifies every proof constructor. Lowercase p,q,r
are subproofs. A new hypothesis goes at index zero. A fresh variable extends
Γ and weakens **all** existing hypotheses. An up arrow denotes weakening.

| Proof | Goal and premises |
|---|---|
| hyp i | G must equal H[i] |
| truth, absurd p | G is top, or p proves bot respectively |
| intro p | G is P ⇒ Q and p proves Q assuming P |
| mp P p q | p proves P ⇒ G and q proves P |
| both p q | G is P ∧ Q with proofs p,q |
| first Q p, second P p | p proves G ∧ Q or P ∧ G respectively |
| left p, right p | G is a disjunction and p proves the indicated side |
| cases D p q r | p proves D = (P ∨ Q) in the sense of syntactic shape. q and r prove G assuming P and Q respectively |
| gen p | G is ∀x:A.P and p proves P with fresh x |
| inst U t p | p proves U of shape ∀x:A.P, t:A and G is P[t] |
| witness t p | G is ∃x:A.P, t:A and p proves P[t] |
| unpack E p q | p proves E of shape ∃x:A.P and q proves ↑G with fresh x:A assuming P |
| refl | x = x |
| rewrite x y P p q | p proves x = y, P is a proposition under one extra variable of their type, q proves P[x] and G is P[y] |
| beta | (λx.t) u = t[u] |
| proj | either projection of a pair equals the corresponding component |
| eta | (fst p, snd p) = p |
| unique | equality of two terms of One |
| ext p | G is f = g at function type and p proves (↑f) x = (↑g) x with fresh x |
| iff p q | G is P = Q at Prop and p,q prove the two implications in order |

All matches use syntactic equality. Conversion requires explicit proof.
In particular unpack cannot select a section outside the scope of x.

## Source and certificate boundary

Source is a JSON object with exactly `goal` and `proof`. Write variable
occurrences as strings. Insert a name before the type in lam, all and ex.
Wrap the subproof binding a variable in gen, ext and unpack, and the predicate
body in rewrite, as `[name,body]`. The closest name wins. Hypothesis indices
remain numeric. Certificates add exactly `"format":"ToposProof/1"`, omit
binder names, and use `["var",i]` for variables. Indices are nonnegative JSON
integers, never booleans. Duplicate keys are invalid. The kernel infers term
types and checks every proof against its expected goal on replay.

The trusted executable includes CPython, JSON decoding, typing, substitution
and proof checking. Elaboration is unnecessary for replay. The checker has
no resource isolation for adversarially large inputs. The [soundness theorem](semantics.md)
covers the formal calculus and its Lean decoder.

## Optional extensions outside v1

Each future extension must be declared separately and reported in dependencies.
Unknown rules are rejected today.

* **NNO** adds N, zero, successor and parameterized recursion with the two
  computation equations and uniqueness. A model must supply a natural numbers object.
* **Excluded middle** adds ∀p:Ω. p ∨ ¬p.
* **Internal choice** adds, for specified A,B, the schema
  (∀x:A. ∃y:B. R(x,y)) ⇒ ∃f:Bᴬ. ∀x:A. R(x,f(x)).
  This formula supplies no external operation selecting global witnesses.
