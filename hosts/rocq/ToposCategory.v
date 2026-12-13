(* Elementary toposes presented by chosen finite limits, exponentials
   and classifier. All laws concern arrows in the given category. *)
Set Universe Polymorphism.
Set Primitive Projections.

Record Base := {
  Ob : Type;
  Hom : Ob -> Ob -> Type;
  ident : forall {X}, Hom X X;
  comp : forall {X Y Z}, Hom X Y -> Hom Y Z -> Hom X Z;
  idl : forall {X Y} (f : Hom X Y), comp ident f = f;
  idr : forall {X Y} (f : Hom X Y), comp f ident = f;
  assoc : forall {X Y Z W} (s : Hom X Y) (f : Hom Y Z) (g : Hom Z W),
    comp (comp s f) g = comp s (comp f g);
  One : Ob;
  bang : forall {X}, Hom X One;
  terminal : forall {X} (f : Hom X One), f = bang;
  product : Ob -> Ob -> Ob;
  pi1 : forall {X Y}, Hom (product X Y) X;
  pi2 : forall {X Y}, Hom (product X Y) Y;
  pair : forall {X A B}, Hom X A -> Hom X B -> Hom X (product A B);
  pair1 : forall {X A B} (x : Hom X A) (y : Hom X B), comp (pair x y) pi1 = x;
  pair2 : forall {X A B} (x : Hom X A) (y : Hom X B), comp (pair x y) pi2 = y;
  pairEta : forall {X A B} (z : Hom X (product A B)),
    pair (comp z pi1) (comp z pi2) = z;
  exponential : Ob -> Ob -> Ob;
  ev : forall {A B}, Hom (product (exponential A B) A) B;
  curry : forall {X A B}, Hom (product X A) B -> Hom X (exponential A B);
  curryBeta : forall {X A B} (f : Hom (product X A) B),
    comp (pair (comp pi1 (curry f)) pi2) ev = f;
  curryEta : forall {X A B} (g : Hom X (exponential A B)),
    curry (comp (pair (comp pi1 g) pi2) ev) = g;
  eqObj : forall {X Y}, Hom X Y -> Hom X Y -> Ob;
  inc : forall {X Y} (f g : Hom X Y), Hom (eqObj f g) X;
  condition : forall {X Y} (f g : Hom X Y), comp (inc f g) f = comp (inc f g) g;
  incMono : forall {X Y} (f g : Hom X Y) {U} (s t : Hom U (eqObj f g)),
    comp s (inc f g) = comp t (inc f g) -> s = t;
  factor : forall {X Y} (f g : Hom X Y) {U} (s : Hom U X), comp s f = comp s g ->
    exists t : Hom U (eqObj f g), comp t (inc f g) = s;
  Omega : Ob;
  truth : Hom One Omega
}.

Arguments Hom {_} _ _.
Arguments ident {_ X}.
Arguments comp {_ X Y Z} _ _.
Arguments idl {_ X Y} _.
Arguments idr {_ X Y} _.
Arguments assoc {_ X Y Z W} _ _ _.
Arguments bang {_ X}.
Arguments terminal {_ X} _.
Arguments product {_} _ _.
Arguments pi1 {_ X Y}.
Arguments pi2 {_ X Y}.
Arguments pair {_ X A B} _ _.
Arguments pair1 {_ X A B} _ _.
Arguments pair2 {_ X A B} _ _.
Arguments pairEta {_ X A B} _.
Arguments exponential {_} _ _.
Arguments ev {_ A B}.
Arguments curry {_ X A B} _.
Arguments curryBeta {_ X A B} _.
Arguments curryEta {_ X A B} _.
Arguments eqObj {_ X Y} _ _.
Arguments inc {_ X Y} _ _.
Arguments condition {_ X Y} _ _.
Arguments incMono {_ X Y} _ _ {U} _ _ _.
Arguments factor {_ X Y} _ _ {U} _ _.
Arguments truth {_}.

Infix ">>>" := comp (at level 45, right associativity).

Definition Mono {E : Base} {S X : Ob E} (m : Hom S X) :=
  forall Y (s t : Hom Y S), s >>> m = t >>> m -> s = t.
Definition Epi {E : Base} {X Y : Ob E} (e : Hom X Y) :=
  forall Z (s t : Hom Y Z), e >>> s = e >>> t -> s = t.
Definition Pred {E : Base} (X : Ob E) := Hom X (Omega E).
Definition trueAt {E : Base} {X : Ob E} : Pred X := bang >>> truth.
Definition Holds {E : Base} {X : Ob E} (p : Pred X) := p = trueAt.
Definition Classifies {E : Base} {S X : Ob E} (m : Hom S X) (p : Pred X) :=
  forall Y (s : Hom Y X), Holds (s >>> p) <-> exists t : Hom Y S, t >>> m = s.

Class Topos (E : Base) := {
  classify : forall {S X : Ob E} (m : Hom S X), Mono m -> Pred X;
  spec : forall {S X : Ob E} (m : Hom S X) (hm : Mono m), Classifies m (classify m hm);
  classifyUnique : forall {S X : Ob E} (m : Hom S X) (hm : Mono m) p,
    Classifies m p -> p = classify m hm
}.
