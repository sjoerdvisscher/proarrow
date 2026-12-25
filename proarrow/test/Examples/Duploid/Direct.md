# Direct-style terms and CBPV

[Direct.hs](Direct.hs) exercises both duploid cuts with the ordinary SMC
binder. Positive cuts bind computations. Negative cuts bind suspended
computations. Both use the same `Expr` type.

## One arrow, two programs

Take the state transformer `flipBit (s, ()) = (not s, s)`, writing out
the underlying function. These programs differ in what they bind.

~~~haskell
same = S.do
  x <- flipBit
  (x, x)

again = S.do
  m <- S.thunk flipBit
  x <- S.force m
  y <- S.force m
  (x, y)
~~~

| Program | What the binder supplies | Final state and result from `False` |
| --- | --- | --- |
| `same` | `x` at `Bit` | `(True, (False, False))` |
| `again` | `m` at `Dn (Up Bit)` | `(False, (False, True))` |

A positive cut runs the producer once and shares the returned bit. A
negative cut gives the body a suspended state transformer. Resuming it
uses the state at that particular call. This is call by name. Sharing
the variable does not memoize its result.

The arrow alone cannot tell us which cut to use. The choice lives at
the use site. A plain bind at `Up Bit` runs the flip. Adding `thunk`
passes a suspension to the body instead. `force` keeps the captured inputs
and takes its depth from the use site, so the second call can reuse `m`
after binding `x`.

## What lives in a term?

Write `L A = p %% A` and `R B = p % B` for the two object maps. This
keeps the functor names distinct from the formula constructors `F` and
`G`. For one input and one output, consider the representation
`p (Input x) (Output y)`, where the following table uses semantic objects.

| Formula | As an input | As an output |
| --- | --- | --- |
| Positive `a` | `V a` | `L (V a)` |
| Negative `b` | `R (C b)` | `C b` |

These are [the duploid's](../../../src/Proarrow/Category/Instance/Duploid.hs)
`Pos` and `Neg` projections. At the formula level the input translation
keeps positive formulas and applies `Dn` to negative ones. The output
translation applies `Up` to positive formulas and keeps negative ones.

The output in either case is a negative CBPV formula. For a direct
positive result `a` use `Monadic d g a`, which is `Expr d g (Up a)`.
For a direct negative result `b` use `Expr d g b`. Their representations
can coincide. The syntax of the cut retains the distinction.

[Internal.Term](../../../src/Proarrow/Tools/SMC/Internal/Term.hs) stores
all three kinds of arrows in `Judgement`. Each interface has a
single polarity. The two polarities select the homs of the
[collage](../../../src/Proarrow/Category/Instance/Collage.hs) of `p :: Model c v`.

| Inputs | Outputs | Stored arrow | Single-port form |
| --- | --- | --- | --- |
| P | P | `v (ObjectOf x) (ObjectOf y)` | Value with one output |
| P | N | `Restricted p (ObjectOf x) (ObjectOf y)` | Computation with one output |
| N | N | `c (ObjectOf x) (ObjectOf y)` | Stack with one input |
| N | P | `InitialProfunctor (ObjectOf x) (ObjectOf y)` | No inhabitants |

A judgement records the focus separately from the named ports.
An expression has value inputs and one focused output. A coexpression
has one focused input and any number of computation outputs.

~~~haskell
type Single a = Focused a '[]
type Sequent p d g delta = Judgement p d (Open g) (Open delta)
type Expr   @p d g a     = Judgement p d (Open g) (Single a)
type Coexpr @p d delta a = Judgement p d (Single a) (Open delta)
~~~

`NoInputs` fixes an empty context to P and `NoOutputs` fixes it to N.
With both contexts empty, `Sequent preone` is the unit for pairing commands.
A computation can go directly into a cut. Values and stacks
can be used independently of either representation of `p`.

Values and stacks are arbitrary arrows in their categories. For example,
`thunk` at `Stacks (KleisliFree q)` produces the value arrow `f` from
`Restricted (OnC (KleisliFree f))`. Dually, at `Values (KleisliForget q)`
the computation `Restricted (OnV (KleisliForget g))` has the stack
arrow `g` as its cotranspose. Both retain the original effects. The [logged cut tests](../../Props/Kleisli.hs)
check that plugging these arrows agrees with cutting the commands.
Port permutations and the wiring for sharing are structural. We can
build them in the base category and lift them with `arr`.

### Ordinary composition in the collage

[Internal.Collage](../../../src/Proarrow/Tools/SMC/Internal/Collage.hs)
provides a view of a sequent as an arrow of the collage
category `COLLAGE p`. The constructors `InL`, `L2R` and
`InR` correspond to values, commands and stacks. The view lets us use
the existing category's composition.

~~~haskell
plug f k = fromCollage (toCollage k . toCollage f)
~~~

The output interface of the first judgement must match the input
interface of the second. For a single focus this checks the formula.
For open interfaces it checks the whole list of named ports.

Both `plug x m |> k` and `plug m k <| x` compose the same three arrows.
For a value `x`, command `m` and stack `k`, this computes
`dimap (Kleisli x) (Kleisli k) (unRestricted m)` on the underlying arrows.
In [Jermaine](Jermaine.hs), `liftCoexpr` extends the stack and the final
`<|` applies it to the stream producer. SMC exports `mu`, `<|` and `|>`.
Import `plug` from `Internal.Collage` for composition at a general interface.
Use `cut k x` to supply a value to a dialogue consumer.

A value can feed a value or a command. A command can feed a stack,
and two stacks can compose. In each case `plug` requires only
`Profunctor p`. A stack can still be constructed and abstracted
without that constraint because `Sequent` stores its original arrow.

In the Boolean state example, the following commands agree.

~~~haskell
plug (plug v m) k
cutPositive (S.give v) (plug m k)
cutNegative (plug v m) (receive k)
~~~

### Encoding values and stacks as commands

The duploid projections from the first table let us encode all four
formula combinations as P-to-N sequents. The shifts are visible in
the following table, where `A, A'` are value objects and `B, B'` are
computation objects.

| From | To | Command after shifting | Interpretation |
| --- | --- | --- | --- |
| P | P | `p A (L A')` | `Induced p A A'` with object evidence |
| P | N | `p A B` | An ordinary CBPV computation |
| N | N | `p (R B) B'` | `Coinduced p B B'` with object evidence |
| N | P | `p (R B) (L A)` | A computation consuming a suspension and returning a value |

For representable `p`, `receive` embeds a stack `k :: B ~> B'` in the
third row by `rmap k repUniv`. With Boolean state this gives
`\(s, m) -> k (m s)`. An arbitrary command in that row can run `m` at
several different states. Dually, for corepresentable `p`, `give`
embeds a value morphism in the first row by `lmap f corepUniv`.

## The two cuts

For a single intermediate object and no additional free variables the
operations on the underlying arrows are

~~~haskell
positive f g = rmap (coindex g) f
negative f g = lmap (index f) g
~~~

For the first line the producer ends at `L A` and the body expects
`A`. For the second the producer ends at `B` and the body expects
`R B`. These are respectively `g • f` and `g ◦ f` in the existing
duploid implementation. The identity at a positive atom is
`corepUniv`, and the one at a negative atom is `repUniv`.

The [SMC bind instances](../../../src/Proarrow/Tools/SMC/Internal/Do.hs) handle both open cuts.

| Cut | Right-hand side passed to `S.>>=` | Mechanism |
| --- | --- | --- |
| Positive | The underlying `Up a` term | Existing computation bind |
| Negative | `S.thunk` of the underlying term | Existing value substitution |

For a captured environment `X`, a producer context `G`, and an output
object `Y`, the positive cut starts with `p G (L A)` and
`p (X ** A) Y`. Strength carries `X` through the producer, giving
`p (X ** G) (L (X ** A))`. Now the closed positive cut applies.
For a negative cut, `index f :: G ~> R B` can be tensored with
`id @X` directly and used to precompose `p (X ** R B) Y`. In either
case SMC's `Merge` supplies the two contexts and handles sharing.

This explains the asymmetry in constraints. Open positive cuts need
corepresentability and strength for `Induced p`. Negative cuts use
representability and the value tensor. Both need the usual evidence
for the particular patterns and contexts. The tests exercise each
half independently with `KleisliForget (HaskValue [String])` and
`Writer [String]`. Using both rules for the same interpretation
requires both halves.

### Binding both sides of a sequent

In `Proarrow.Tools.SMC.Internal.Pattern`, `muTilde` exposes one fresh
input. It uses the same `Match` and `boundSequent` as ordinary SMC
abstraction. The pattern supplies pure values to the body, which can
have any number of positive or negative outputs of one polarity.
For instance, this swaps two values and matches a unit.

~~~haskell
swap = muTilde \(x, (), y) -> S.toExpr @(Plain Log) (y, x)
~~~

The body can use a value directly, as in `ask g x` below, or return it
as a computation with `S.give x`. Only the latter needs a corepresentable
interpretation. Dually, `mu` in the same module exposes one fresh
output. Its pattern supplies pure stacks. The same `Match` class
handles both patterns, with the wiring reversed for outputs.

~~~haskell
swapStacks = mu \(k, (), l) -> l ** k
~~~

For an output of formula `(G Bool :## Bottom) :## G Bool`, this
takes a pair of bits and returns `((secondBit, ()), firstBit)`.
The unit takes no id. The stacks can be used in either order when
the computation category supports exchange. `(**)` tensors
the stacks and uses `Unmerge` to collect their outputs. If the stacks
share a covariable, its commutative monoid combines the contributions.
In the opposite of Hask, `mu \k -> k ** k` therefore denotes
the diagonal function on the underlying object.

In [`checkout`](Direct.hs), two purchases each produce a receipt
and a price. The receipt stacks are distinct, but both prices go to
the same covariable. The public `runCoexpr` binds all three outputs.
The body is just the pair of stacks that will receive the purchases.

~~~haskell
route = S.runCoexpr @(Plain (->)) @(Purchase :** Purchase) @((G String :** G String) :** G Cents)
  \(first, second, till) -> ((first, till), (second, till))
~~~

`checkoutCut` checks the same wiring by connecting a producer explicitly.

~~~haskell
program = mu \(first, second, till) ->
  ((first, till), (second, till)) <| purchases
~~~

The sequent operators build tuples with the same `(**)` used for terms.
For terms, `(**)` merges the inputs. For stacks, it collects the outputs.
Here the tuple expands to `(first ** till) ** (second ** till)`.

Inside the binder, the left stack writes ports 2 and 0, the right stack
writes ports 1 and 0. The outer pair therefore has three outputs.

~~~haskell
'[ '(2, G String), '(1, G String), '(0, G Cents)]
~~~

Only port 0 needs a commutative monoid. `Cents` uses integer addition.
The two strings have the same type and different port ids, so they
remain separate. The binder packages the outputs as
`((firstReceipt, secondReceipt), total)`. Exchanging tea at 250 cents
and cake at 375 cents swaps the receipts and leaves 625 in the till.

### Folding into a single destination

The same till can receive a runtime list of prices. `runCoexpr` binds
one destination `k` for the whole list, including the empty list.

~~~haskell
fold :: forall m. (CommutativeMonoid m) => [m] -> m
fold xs = unId (S.runCoexpr @(Plain (->)) @S.Bottom @(G m) (go xs)) ()
  where
    go [] k = S.empty @(G m) k
    go (y : ys) k = S.liftCoexpr @S.Bottom (y,) (k, go ys k)
~~~

`S.empty k` sends the monoid unit to `k`. That keeps the output in the
cocontext, so both branches of `go` have the same type. Each nonempty
step sends `y` to `k` and passes the unit input on to the recursive
stack. The two uses of `k` in `(k, go ys k)` require commutativity.

What if the order matters? For a list of strings we can use the
monoid multiplication explicitly. `S.append k` accepts a pair, combines
its two inputs in order and sends one result to `k`.

~~~haskell
foldOrdered :: forall m. (Monoid m) => [m] -> m
foldOrdered xs = unId (S.runCoexpr @(Plain (->)) @S.Bottom @(G m) (go xs)) ()
  where
    go [] k = S.empty k
    go (y : ys) k = go ys (S.liftCoexpr @(G m) (y,) (S.append k))
~~~

Here each step uses its stack once. For `["a","b","c"]`, the first
step builds a stack that prefixes `"a"` to its input, then the next
step prefixes `"b"` before passing the result to that stack. The last
step supplies `""`, producing `"abc"`. Both versions use Haskell
recursion over the list.

We can also recurse directly inside a sequent program.

~~~haskell
foldDo :: forall m. (CommutativeMonoid m) => [m] -> m
foldDo xs = S.runClosed (go xs) ()
  where
    go :: [m] -> S.Monadic @(Plain (->)) d '[] (F m)
    go [] = mu \_ -> () <| S.operation (S.plain P.id)
    go (y : ys) = mu \k -> S.do
      rest <- S.output (go ys)
      (k <| S.give (const y)) S.** (k <| S.give rest)
~~~

Each call to `go` introduces its own destination. The empty branch
leaves it unused. In the nonempty branch, `S.output` binds the value
returned by the recursive call while keeping the surrounding output
open. Both commands send to `k`, so `(**)` combines their results.
For three elements the wiring computes `x <> (y <> (z <> mempty))`.

We can also bind the destination once and pass it down the list.
The empty case uses the monoid unit and the recursive case shares
the covariable between the two commands.

~~~haskell
foldShared xs = S.runClosed @(Plain (->)) @(Up (F m)) (mu (go xs)) ()
  where
    go [] k = S.empty @(Up (F m)) k <| S.operation (S.plain P.id)
    go (y : ys) k = (k <| S.give (const y)) S.** go ys k
~~~

Use `receive` to feed a suspended computation to a stack. This step
requires representability. Neither abstraction requires a cut instance.

The binders `muTilde S.give` and `mu receive` each have two single
foci. The first takes `a` to `Up a` and the second takes `Dn b` to `b`.
Neither focus consumes a port id.

For an open command, `S.output` and `S.input` mark the focus for a cut.
The pattern introduces the other end of the cut.

~~~haskell
S.output f S.>>= body = cutPositive f (muTilde body)
S.input  k S.>>= body = cutNegative (mu body) k
~~~

Here is the same three-stage computation with each possible outer cut.

~~~haskell
boundCuts f g h = (observeResult outer, observeResult inner)
  where
    outer = mu \done -> S.do
      k <- S.input (S.liftCoexpr @(Dn Query) (S.plain (Costar h)) done)
      x <- S.output (produceBit f)
      ask g x |> k

    inner = mu \done -> S.do
      x <- S.output (produceBit f)
      k <- S.input (S.liftCoexpr @(Dn Query) (S.plain (Costar h)) done)
      ask g x |> k

    observeResult :: Expr 0 '[] Query -> [Bool]
    observeResult m = [S.runClosed m () s | s <- bits]
~~~

Both bodies pass the value to `ask g` and send its result directly
to the stack `k`. The outer binder determines which cut encloses the
other. In `outer`, the consumer can
choose the state in which to run the whole positive cut. In `inner`,
the producer has already returned its bit when the consumer chooses
a state. The exhaustive test compares both orders with `outside` and
`inside` and with the duploid compositions.

A cut connects the focused output of the first judgement to the focused input of the second.
The depth in `Sequent p depth gamma delta` supplies the fresh id.
Each variable or covariable advances the depth by one. Input patterns
count from the left and output patterns from the right. A unit pattern uses no ids. In the example above, `mu` binds
`done` at depth 0. The first cut is at depth 1 and the second at depth 2.

Two nested binders can have the same formula. The fresh variables
remain distinct, so the body can still refer to the first value.

~~~haskell
inputs = mu \done -> S.do
  x <- S.output (start True)
  _ <- S.output (start False)
  S.give x |> done
~~~

As in SMC patterns, `BindVar` looks only at the newest entry on that
side. It removes the entry if present. An unused input requires a
comonoid to discard the value, and an unused output requires a monoid
to supply its unit. The cut still runs. Sharing goes through the usual
`Merge` and `Unmerge` constraints.

When constructing raw sequents, choose the initial depth above the
free ids in scope. The internal constructor does not enforce that
condition. Keep the same depth through cuts and let binders advance it.

## What changes if we restrict the whole interpretation?

Suppose `p :: KLEISLI c +-> KLEISLI v`. In the collage of `p`, even the
arrows between values can carry effects from `v`, and stacks can carry
effects from `c`. To keep both pure, use `Sequent (Plain (Restricted p))`. This changes which profunctor interprets the shifts.

| Part of the collage | Stored arrow |
| --- | --- |
| Value | `x ~> y` in the input base category |
| Command | `p (KL x) (KL y)` |
| Stack | `x ~> y` in the output base category |

This is the co-Yoneda reduction of `KleisliForget v :.: p :.: KleisliFree c`.
The outer arrows can be absorbed into the command by `dimap`. Conversely,
we can insert identities at both ends. Plugging in a pure value or stack
lifts its arrow with `arr` on the corresponding side.

For example, restricting the identity on the Kleisli category of a writer
recovers the writer itself. Only the command logs anything.

* If `p` and `v` are representable, `index` first indexes the command and
  then the resulting input Kleisli arrow.
* If `p` and `c` are corepresentable, `coindex` first coindexes the command
  and then the resulting output Kleisli arrow.

Cutting with residual ports still needs a way to carry those ports through
the command.

### Why the old cuts cannot simply be reused

Take `E = Reader (OP Bool)`, `P = Id :: CAT (KLEISLI E)` and
`Q = Restricted P`. Ignoring `KL`, the focus changes as follows.

| Cut | `P` | `Q` |
| --- | --- | --- |
| Positive | `a` | `(Bool, a)` |
| Negative | `b` | `Bool -> b` |

Even with no residual ports, adapting the focus to call the old cut
breaks the [identity laws](../../../src/Proarrow/Category/Monoidal/Cut.hs).

* **Positive right identity.** A producer returns `(not s, ())` in
  environment `s`. Cut it against `corepUniv @Q`, which pairs its input
  with the environment it receives. Projecting the focus with
  `coindex @E id` loses the new environment. The Kleisli cut runs the
  identity in the original environment and returns `(s, ())`.
* **Negative left identity.** Pass `id :: Bool -> Bool` to
  `repUniv @Q` and let the consumer query the function at `False`.
  The Kleisli cut evaluates the function at the ambient `s`. Lifting
  that result with `index @E id` gives `const s`, so the consumer gets
  `True` when `s = True`.

The [cuts for `Costar ((,) Bool)`](../../../src/Proarrow/Category/Monoidal/Cut.hs)
work on exactly the same underlying functions. Positive cut passes the
producer's chosen environment to the consumer. Negative cut lets the
consumer choose the environment in which to observe the producer.
With no residual ports, `rmap (coindex g) f` and `lmap (index f) g`
already do this when interpreted at `Q`. The open question is how to
carry residual ports while preserving those choices.

### Restricting only the wiring

We can keep the original shifts while using base arrows for wiring.
In the [cut classes](../../../src/Proarrow/Category/Monoidal/Cut.hs),
both endpoints of `p` have the form `KLEISLI q`.
An ordinary category `k` enters as `KLEISLI (Hom k)`. Its arrows are
just `Kleisli f` for `f :: a ~> b` in `k`.

Write `Values p` for wrapping the input endpoint of `p` this way,
and `Stacks p` for wrapping its output endpoint. Each adapter stores
one arrow of `p`. The implementation uses an endpoint parameter `h` and
an instance constraint `h ~ Hom k` because GHC rejects the type family
`Hom k` in an instance head.

| Interpretation | Input promonad | Output promonad |
| --- | --- | --- |
| `Values (KleisliForget q)` | `Hom k` | `q` |
| `Stacks (KleisliFree q)` | `q` | `Hom k` |
| `Plain (Pole @k)` | `Hom k` | `Hom (OPPOSITE k)` |

For `p :: KLEISLI c +-> KLEISLI v` the cut signatures, omitting
object constraints, are

~~~haskell
type UpAt p a = UN KL (p %% KL a)
type DnAt p b = UN KL (p % KL b)

cutP :: Restricted p x (UpAt p a ** y) -> Restricted p (z ** a) w
     -> Restricted p (z ** x) (w ** y)
cutN :: Restricted p x (b ** y) -> Restricted p (z ** DnAt p b) w
     -> Restricted p (z ** x) (w ** y)
~~~

Here `Restricted` supplies the base-category `dimap` for wiring. We
take both shifts on `p` before stripping the object wrapper. This
preserves the original `Up` and `Dn` even when an endpoint has effects.
For example, `UpAt (Values (KleisliForget q)) a` is just `a`, and
`DnAt (Stacks (KleisliFree q)) b` is just `b`. Both cuts in these
respective directions use `orderedCut` with only `Freyd q`. For `Pole`
both shifts still use `Dual`, and the ordinary cuts apply unchanged
inside the wrappers.

### Strength and laws at the base categories

The order of operations matters. Form the induced promonad using the
original shifts, then restrict its endpoints. Up to object evidence,
the arrows are

~~~haskell
Restricted (Induced p)   a b  ≅ Restricted p a (UpAt p b)
Restricted (Coinduced p) a b  ≅ Restricted p (DnAt p a) b
~~~

For positive strength, start with `f :: Restricted p a (UpAt p b)`.
Introduce an empty residual output and cut against the variable for
`z ** b`. For negative strength use the covariable for `a ** y` and
introduce an empty residual input on the consumer. Suppressing object
evidence and the constructors for induced arrows, the implementations compute

~~~haskell
carryLeft z f =
  rmap rightUnitor
    (cutP (rmap rightUnitorInv f) (Restricted (corepUniv @p @(KL (z ** b)))))

carryRight y g =
  lmap leftUnitorInv
    (cutN (Restricted (repUniv @p @(KL (a ** y)))) (lmap leftUnitor g))
~~~

Positive cut gives `Strong Tensor` directly. Moving `z` to the right
requires swaps in the base category. Negative cut already carries `y`
on the right and gives `Strong RightTensor`. Both implementations
typecheck without a tensor on Kleisli morphisms. In the logged examples,
both satisfy the unit, tensor, naturality and dinaturality checks for
`Strong Tensor`, preserve identity and composition, and pair left to right.

The cut laws need three kinds of maps.

* **Variables and covariables** use `corepUniv @p` and `repUniv @p`.
  With no residual ports, require agreement with `rmap (coindex g) f`
  and `lmap (index f) g` on the underlying commands. This connects cut
  to the actual composition of the two induced promonads.
* **Structural maps** use `dimap` on `Restricted p`. Both identity
  laws, reassociation of three commands, and naturality in base maps
  use only these maps around the commands. Test both same-polarity
  chains and the negative-then-positive chain. The [CPS regression
  test](../../Props/Cps.hs) compares both bracketings of the latter
  with the two continuations supplied directly to the middle command.
* **Outer effects** need a separate check. In an ordered cut an input
  map before the producer or an output map after the consumer can be
  effectful. Moving either to the outside needs a way to carry it beside
  an untouched port, such as Freyd strength. The base `dimap` tests
  alone cannot establish this. The [port table](#ordered-cuts) explains
  why generalising the two other ports to arbitrary effects fails.

There is a simple reason to check agreement at empty contexts. Keep
the value result of the logged cut and concatenate the two logs in
reverse order. The empty log is still an identity, both bracketings
give `h, g, f`, and base maps never contribute a log. All those
structural checks pass. Yet with no residual ports the cut gives
`g, f` where ordinary composition gives `f, g`.

These checks on concrete interpretations do not establish that the
structural cut laws alone imply all the strength laws.

### Wiring a sequent

Both [sequent cuts](../../../src/Proarrow/Tools/SMC/Internal/Term.hs)
use the same `connect` operation. Choose a profunctor between Kleisli
categories when building a sequent for a cut or an applied binder.
For example, use `Plain BitState` to present both categories by their
hom promonads. For `Values (KleisliForget q)`, only the input category
needs this treatment. The output category already uses `q`.

The cut checks the two focused formulas. Shared ids must agree on
their formulas even when two formulas denote the same object. For
example, `F Bool` and `Dn (G Bool)` both denote `Bool` at `Plain (->)`,
but cannot name the same variable in two branches.

Let `v :: CAT j`, `c :: CAT k` and `p :: KLEISLI c +-> KLEISLI v`.
The syntax records `p` so it knows which shifts to use. The objects of
`V` and `C` live in `j` and `k`. Thus the atoms are `F Bool` and
`G Bool`, even at an effectful endpoint. `Env` tensors these objects in
the base category. With two open interfaces the three inhabited cases store

| Input | Output | Arrow on plain objects |
| --- | --- | --- |
| P | P | `v (Env g) (Env h)` |
| P | N | `Restricted p (Env g) (Env delta)` |
| N | N | `c (Env delta) (Env epsilon)` |

The value and stack arrows can still have effects. The wrapper inside
`Restricted p x y` supplies `p (KL x) (KL y)`. Entering the collage
wraps the other two arrows with `Kleisli`. Structural operations such as
`merge`, `unmerge` and pattern wiring use ordinary base morphisms.

Apply the original profunctor to wrapped objects when computing shifts.
In the notation of [Cut](../../../src/Proarrow/Category/Monoidal/Cut.hs),

~~~haskell
C (Up a) = UpAt p (V a)
V (Dn b) = DnAt p (C b)
~~~

Using the representation of `Restricted p` here could introduce an
additional endpoint effect. In particular, if `p = Plain q` the shifts
above recover the shifts of `q`.

The focus sits to the left of the producer's remaining outputs and
to the right of the consumer's remaining inputs. When either context
is empty, `connect` inserts the corresponding unitor. Only the two
residual contexts on each side need wiring.

~~~haskell
type Wiring p g d h e = (Merge @p h g, Unmerge @p e d)
~~~

The [Jermaine example](Jermaine.hs) uses `runClosed @(Plain Pole)` and
stacks of type `Coexpr @(Plain Pole) d delta b`. The [logged cut tests](../../Props/Kleisli.hs)
use `Log` without a monoidal profunctor instance. A value pattern
discards an unused input and a stack pattern supplies the empty list
for an unused output. In each case the remaining effect runs exactly
once. Pairing two arrows on either side uses `premon` and preserves
left-to-right order.

## Which way does Kleisli composition cut?

For any promonad `p`, erase the `KL` wrappers and suppress unitors.
The [two Kleisli presentations](../../../src/Proarrow/Category/Instance/Kleisli.hs)
give the same composition `g . f` in different places.

| Presentation | Cut with no residual ports | Arrows being composed |
| --- | --- | --- |
| `KleisliForget p` | Positive, via `coindex g` | `Induced (KleisliForget p) a b ≅ p a b` |
| `KleisliFree p` | Negative, via `index f` | `Coinduced (KleisliFree p) a b ≅ p a b` |

Both presentations inherit both strengths directly from `p`. When `p`
is `Id` on an abstract monoidal category, both carry
a wire by tensoring with its identity and pair arrows by tensor.
For a Freyd promonad, both pair arrows with `premon`. The
[Kleisli tests](../../Props/Kleisli.hs) check the abstract hom case
and compare the inherited strengths with `rightFromCutP`, `actFromCutP`
and `actFromCutN` on a writer.

Representability of `p` writes the first as monadic bind on arrows
`a -> m b`. Corepresentability writes the second as co-Kleisli
composition on arrows `w a -> b`. Neither is needed to compose.
They also provide the *other* transpose in their respective presentations.

With a lawful symmetric monoidal Kleisli category and the canonical
tensor-preserving embedding, both rows extend to the
[full cut laws](../../../src/Proarrow/Category/Monoidal/Cut.hs).
Inside that category both use `first g . associatorInv . second f`.
For noncommuting effects this expression still gives an evaluation order.
External naturality can change it. For example, take all ports to be
units and start with identity commands. A writer on each residual
output of a positive cut can be applied in either order by naturality
in the two outputs. The logs `["j","l"]` and `["l","j"]` disagree.
The negative case has the same problem on the two inputs. The existing
`MonoidalProfunctor` constraint alone admits such writers.

Even a lawful Kleisli tensor does not guarantee the opposite cuts.
Two examples use only identity and external naturality.

* **Negative cut for `KleisliForget` of Maybe.** With unit ports the
  producer is a suspended `Maybe ()`. The consumer ignores it and
  returns `Just ()`. Left identity makes the result `Just ()` even
  for a suspended `Nothing`. Now start with `Just ()` and postcompose
  the residual unit output with an always-failing Kleisli map.
  This gives the same failed producer. Naturality moves the failure
  after the cut, forcing the result to be `Nothing`.
* **Positive cut for `KleisliFree` of a Boolean reader.** The producer
  sends the flipped environment to the focus. The consumer returns
  its extra Boolean input. Supply that input with the reader map
  `ask` from unit. Before the cut, the consumer now reads its own
  environment, so right identity followed by projection gives `not r`.
  By naturality we can instead supply `ask` to the composite. It reads
  the original `r`, and naturality for constant inputs forces the
  composite to return that supplied bit.

The one-sided SMC bind above avoids this interchange requirement.
Its captured variables are carried by strength, with no arbitrary
Kleisli map on a residual output.

### The Freyd category behind an ordered cut

Use the monoidal-base definition of a Freyd category in
[Heunen and Sigal, Definition 4](https://homepages.inf.ed.ac.uk/cheunen/publications/2023/duoidal/duoidal.pdf#page=3).
The base is `k`. The computation category has the same objects up to
the `KL` wrapper and arrows `p a b`. The functor from the base is `arr`.

A `Freyd p` has two actions. The untouched object acts on the left in
`second'` and on the right in `first'`. The latter uses `REV k` to put
the carried objects in the correct order. Each action preserves identity
and composition. Their compatibility and the evaluation order of
`premon` are checked by `testFreyd` along with the right strength laws.

~~~haskell
second' @x id      = id
first' @y id       = id
second' @x (g . f) = second' @x g . second' @x f
first' @y (g . f)  = first' @y g . first' @y f
first' @y (second' @x f)
  = dimap associator associatorInv (second' @x (first' @y f))
premon f g         = second' g . first' f
~~~

Both ways of carrying `x` and `y` leave the wires in the order
`x, input, y`. In a symmetric category, `firstViaSwap` supplies one
possible right strength from the left one. The unit and tensor laws of
strength supply the coherent unitors and associators. Naturality
and preservation of identity give `second' (arr h) = arr (second h)`.
Dinaturality in the carried object then says exactly that a base map
can slide past an independent command. Thus every `arr h` is central.
The centre may contain more arrows.

Conversely, take the computation hom-sets as the profunctor, use
pre- and postcomposition with lifted base maps for `dimap`, and take
tensoring on either side by a fixed object as the two strengths. Centrality gives the
dinaturality law back. This construction needs no way to tensor two
effectful arrows functorially.

Preservation of identity and composition are independent. Take a discrete base
with objects `U` and `T`, unit `U` and `T ** T = T`. Give every pair
of objects the same three arrow labels 0, 1, 2. Carrying `U` leaves
labels alone. For `T`, any idempotent function on labels obeys the
strength laws.

* With addition modulo 3 as composition, truncating labels to 1
  preserves identity. Carrying the composite of two 1s gives 1,
  while composing the carried arrows gives 2.
* With maximum as composition, always returning 2 preserves composition
  but sends the identity 0 to 2.

### Ordered cuts

Erase the wrappers in either of the two supported directions. The
`orderedCut` implementation uses the base tensor and strength
compatible with promonad identity and composition.

~~~haskell
orderedCut :: Freyd p
           => p x (a ** y) -> p (z ** a) w -> p (z ** x) (w ** y)
orderedCut f g = first' g . rmap associatorInv (second' f)
~~~

Object constraints and type applications are omitted. The only change
of grouping is pure. A chain runs `f`, `g`, `h` in order under either
bracketing. The strength laws let us carry the untouched wires past
each step. With `a = Unit` the producer runs first on the right, followed
by the consumer on the left. In a symmetric base, exchanging both
inputs and outputs gives `premon f g` up to unitors.
With `y = Unit` it gives open positive bind up to input order.

Consider moving one map from a command to the outside of the cut.

| Port | Inside | Outside | Condition |
| --- | --- | --- | --- |
| Producer input `x` | `i f g` | `i f g` | Any map |
| Producer output `y` | `f j g` | `f g j` | `j` commutes with `g` |
| Consumer input `z` | `f k g` | `k f g` | `k` commutes with `f` |
| Consumer output `w` | `f g l` | `f g l` | Any map |

For `KleisliForget`, input maps already come from the base, so only
`j` needs a restriction. For `KleisliFree`, output maps already come
from the base, so only `k` needs one. A central map commutes with every
independent command. Lifting a base map with `arr` suffices in both
cases. The writer test exercises each move. The Kleisli tests compare unit cuts
with `premon` after exchanging the residuals.

### Actions on the residual ports

Write `b ◁ y` for the
action of an output context on a computation object, and `z ▷ a`
for the action of an input context on a value object. The [action interfaces](../../../src/Proarrow/Category/Monoidal/Cut.hs)
use the following signatures, omitting object constraints.

~~~haskell
cutWithP :: p x ((p %% a) ◁ y) -> p (z ** a) w       -> p (z ** x) (w ◁ y)
cutWithN :: p x (b ** y)       -> p (z ▷ (p % b)) w  -> p (z ▷ x) (w ** y)
~~~

For `p :: c +-> v`, positive cut keeps the tensor of `v` and uses
`Act out (R y) b` for `b ◁ y`. Negative cut keeps the tensor of `c` and
uses `Act inp z a` for `z ▷ a`. The existing
[`MonoidalAction`](../../../src/Proarrow/Category/Monoidal/Action.hs)
is a left action. [`REV`](../../../src/Proarrow/Category/Monoidal/Rev.hs)
lets it express a right action while keeping the output order.

| Interpretation | Action on objects | Action on maps |
| --- | --- | --- |
| Ordinary positive cut | `b ** y` | `g ** j` |
| Ordinary negative cut | `z ** a` | `k ** f` |
| Positive cut for `KleisliForget q` | `KL (b ** y)` | `Kleisli (premon g (arr j))` |
| Negative cut for `KleisliFree q` | `KL (z ** a)` | `Kleisli (premon (arr k) f)` |

The last two rows use [`FreydRight q` and `FreydLeft q`](../../../src/Proarrow/Category/Instance/Kleisli.hs).
Here `arr` is the lift into `q` from `Proarrow.Core`.
Both actions use the base of `q` for the residual context. The map
crossing the other command is pure by construction. The other
argument of the action can still be an arbitrary Kleisli arrow.
This needs only `Freyd q` and works without `Monoidal (KLEISLI q)`.
For `Pole` and `PairingP` the first two rows keep the original formulas.

The identity laws use the action unitor on the affected side.
Associativity uses the action multiplicator there, with its direction
reversed for the right action. Naturality uses `actHom` for the pair
of maps on that side. The existing `ProLaw` runner draws arrows from
the two endpoint categories. A general action can have a third
acting category, so a generic test needs a source of residual maps.
The `ProLaws` instances use `RightTensor` and `Tensor`. The
[Kleisli tests](../../Props/Kleisli.hs) generate pure base maps and
logged commands separately.

### Pairing through the unit

To combine two commands without connecting any of their existing
ports, introduce a fresh port at the unit and cut it away. With the
ordinary tensor actions the required maps are

| Cut | Extra output of the first command | Extra input of the second command |
| --- | --- | --- |
| Positive | `y → F I ** y` | `z ** I → z` |
| Negative | `y → I ** y` | `z ** U I → z` |

For positive cut the second map is a unitor. For negative cut the
first map is an inverse unitor. The other map needs some information
about the interpretation. For example, with the dialogue pole, supplying
`I → F I` in the opposite category and consuming `U I → I` in the base
both amount to a map `Dual Unit → Unit`. IsoMix supplies one.

For `KleisliForget`, `unitCutP` takes the lifted inverse left unitor.
For `KleisliFree`, `unitCutN` takes the lifted right unitor. Exchanging
the residuals at both ends recovers `premon` in a symmetric base. The two
`PremonoidalProfunctor` instances use that operation directly so a specialised
implementation remains available. The [Kleisli tests](../../Props/Kleisli.hs)
compare both computations with their respective cuts.

For `BitState`, the negative cut can discard the suspended unit
`Bool → ()` with `fst` on the extra input pair. Each command sees the
incoming state and returns its own state. The [direct tests](Direct.hs)
check that the ordinary profunctor tensor gives this same pair.
A positive cut at the unit would need to supply a state.

SMC pairs the commands with `premon` and precomposes with the input wiring. The collage tells
us which hom or profunctor to use. It gives no guarantee that a map
inside a Kleisli category commutes with an independent command. The
actions above still restrict the maps that cross a command.

### Binding one output in SMC

The `withOutput` example binds the last port of a producer. Its first
output bypasses the body, while the body captures an input from outside.

~~~text
x ──► producePair ──┬── x ─────────────────► x
                    └── a ──► compareBits ─► a == z
z ────────────────────────────▲
~~~

In the Writer interpretation, a single returned pair can carry both
outputs. Bind the pair and retain the first value across the next action.

~~~haskell
withOutputDo = S.proc @(VBit :** VBit) @(VBit :** VBit) \(x, z) -> S.do
  (kept, a) <- producePair S.-< x
  result <- compareBits S.-< (a, z)
  (kept, result)
~~~

The test compares both the result and the log on all four inputs with
the open command below. The cut keeps the first output in the cocontext.
The program above carries it as a value, which works here because the
two outputs are ordinary returned bits. An arbitrary open sequent need
not package its remaining ports as returned values.

~~~haskell
withOutput :: Writer [String] (Bool, Bool) (Bool, Bool)
withOutput = case program of S.ViaForget f -> f
  where
    program = S.runExpr @(Values W) @(VBit :** VBit) @(Up VBit :** Up VBit) \(x, z) ->
      mu \(kept, result) -> S.do
        a <- S.produce \next -> (kept, next) <| S.liftExpr @(Up VBit :** Up VBit) (S.ViaForget producePair) x
        result <| S.liftExpr @(Up VBit) (S.ViaForget compareBits) (a, z)
~~~

The outer `mu` introduces two destinations. `S.produce` introduces
`next` while retaining `kept`. The two destinations consume the tensor
`Up VBit :** Up VBit`. The Writer interpretation lets us give
`producePair` this formula directly. In general, `Up (a :** b)` and
`Up a :** Up b` can denote different objects.

`S.produce` binds the value sent to `next`, so the body gets
`a = not x` and compares it with the captured `z`. The original `x`
travels directly to `kept`. The two log entries record the order of effects.

### Binding both fresh ports

`S.consume` introduces a suspended input with `muTilde` and binds its stack.
Here the producer has an extra output `kept`, and the consumer uses
another input `z`. Each binder introduces its own focus.

~~~haskell
through :: (Bool, Bool) -> (Bool, Bool)
through = S.unPlain $ S.runExpr @(Plain (->)) @(VBit :** VBit) @(Up VBit :** Reply Bool) \(x, z) ->
  mu \(kept, done) -> S.do
    a <- S.produce \next ->
      (kept, next) <| S.liftExpr @(Up VBit :** Up VBit) (S.plain (\b -> (b, not b))) x
    k <- S.consume \q ->
      done <| S.liftExpr @(Reply Bool) (S.plain (\(b, c) -> b && not c)) (q, z)
    S.give a |> k
~~~

The test compares `through` with the explicit port routing on all four
Boolean inputs. Both give `(x, not x && not z)`.

## Mixed inputs and the two tensors

A direct context containing `x : a` positive and `k : b` negative can use
the existing positive context with entries `x : a` and `k : Dn b`.
Its environment is `V a ** R (C b)` in binding order. A negative variable
is available as a suspension. Its identity as a negative term is recovered
by forcing that variable, since `tabulate id = repUniv`. The SMC
variable itself has formula `Dn b`. This encoding makes no distinction
between a named negative input and an explicitly supplied thunk after
that translation.

This answers the grouping question for the **positive context tensor**.
Equation (15) in [Mangel, Melliès and Munch-Maccagnoni, §5](https://arxiv.org/pdf/2502.13033#page=16)
shifts each argument positively before combining them. Our
[DUPLOID tensor](../../../src/Proarrow/Category/Instance/Duploid.hs)
already does this. A separate cocontext would be relevant for *naming
stacks*, as in [Levy, §§3.3 and 4.8](https://www.cs.bham.ac.uk/~pbl/papers/siglogcbpv2.pdf#page=13).
There are no named stacks in this experiment.

By contrast, `Dn (b :** c)` denotes a suspension of one negative tensor.
Compare it with `Dn b :** Dn c`, which stores two suspensions. When the
profunctor has a tensor, we can combine the separate suspensions by
tensoring the two universal arrows and applying `index`.

~~~haskell
R B ** R C  ~>  R (B ** C)
~~~

There need not be an inverse. In the Writer example a single log entry
can belong to either slot. The two separate results differ, but both
combined results are `(["tick"], (True, True))`. The combination has
lost which component logged the entry.

Both the positive duploid tensor and the negative SMC tensor for
`KleisliForget (Writer [String])` sequence the left computation first
and produce `["left", "right"]`. Writer's profunctor tensor appends
the logs in the same order as sequencing via strength.

Bound variables form ordinary SMC tuples. Combining two effectful
expressions needs a choice of evaluation order or evidence that the order
is irrelevant. The [Freyd structure in §4](https://arxiv.org/pdf/2502.13033#page=15)
explains why strength supplies action on one side at a time and why
arbitrary interchange is too strong.

## Which optimisations survive?

The critical case is a positive intermediate followed by a negative
one. The test interprets three total functions in the state adjunction
`(Bool, -) ⊣ (Bool -> -)`.

~~~haskell
f :: Bool -> (Bool, Bool)
g :: (Bool, Bool) -> Bool
h :: (Bool, Bool -> Bool) -> Bool
~~~

Compare these two legal blocks.

~~~haskell
outside f g h = S.do
  k <- S.thunk (S.do { x <- produceBit f; ask g x })
  consumeBit h k

inside f g h = S.do
  x <- produceBit f
  k <- S.thunk (ask g x)
  consumeBit h k
~~~

At state `s` they reduce to

~~~haskell
outside s = h (s, \t -> g (f t))
inside  s = let (s', x) = f s in h (s', \t -> g (t, x))
~~~

For example, let `f` flip the state and return its old value, let
`g = fst` and let `h (_, k) = k False`. The first block always returns
`True`, since the requested state is flipped. The second always returns
`False`, since the consumer supplies a fresh state after the flip.
Flattening the nested block changes the program.

The exhaustive test varies all 16 producers, 16 middle arrows and 256
consumers. For each of the 65,536 triples it checks both initial states
against the corresponding parenthesised compositions using `D.•` and
`D.◦`. Both translations agree with their duploid counterparts. For
35,072 triples the two bracketings differ on at least one initial state.

The classifications below are also checked exhaustively for these finite
types, excluding bottoms.

* The two producers that allow reassociation for **every** middle and
  consumer are `f s = (s, x)` for a fixed bit `x`. These come from values.
* The four consumers that allow reassociation for **every** producer and
  middle are `h (s, k) = q (k s)` for a unary Boolean function `q`.
  These come from computation morphisms.

Substitution into the two formulas proves sufficiency in both cases.
These are finite examples of the thunkable and linear boundaries in
[Models of a Non-Associative Composition](https://guillaume.munch-maccagnoni.fr/files/duploids.pdf).
The converse identification with the original categories in general
requires additional hypotheses, discussed in Proposition 24. A particular
triple can agree for many other reasons.

For a compiler, preserve the cut tree at this boundary. A producer
known to come from a pure value or a consumer known to come from a
computation morphism gives a useful local justification for moving
the cut. Keep that information before lowering. The test does not
establish a decision procedure for equivalence of arbitrary programs.

## Which operations become free?

* A **returned value** is already at `Up a`. The existing `give`, applied
  to a CBPV value, still has to embed the value in the profunctor.
* **Suspending** an ordinary negative term uses `index`. **Forcing**
  the resulting value uses `tabulate`. The representation laws
  still apply to this pair of CBPV operations.
* A **direct positive expression** returning `Dn b` can perform effects
  before returning its thunk. Forcing it sequences those effects, then
  runs the returned thunk. Suspending the whole result can move those
  effects under the thunk.

For the last case, `saved` flips the bit and returns a suspended read.
`resaved` suspends the computation that runs `saved` and resumes its
result. Observing the state immediately and subsequently calling the
returned function at each possible state shows the difference.

| Starting at `False` | Immediate state | Call at `False` | Call at `True` |
| --- | --- | --- | --- |
| `saved` | True | False | True |
| `resaved` | False | True | False |

This is why the CBPV cancellation law cannot simply be lifted to all
direct expressions. It is also an example of a forbidden reassociation.

## Which operations need a value arrow?

A positive term stores a value arrow directly in `Sequent`. The
operation `give` embeds this arrow into `p`. Pattern matching
cannot reconstruct that arrow from an arbitrary effectful result. For
example, `x -> IO a` need not supply an `x -> a`. A positive term retains its value arrow until it enters a computation.

| Operation | How the value arrow is used |
| --- | --- |
| `runExpr` with a positive result | The caller receives a value morphism. |
| Positive substitution | Carry the remaining inputs with `first'` or `second'`, then compose in the value category or precompose a command. |
| `liftExpr` on a pure input | A bound variable can be supplied by precomposition. An effectful argument must be sequenced or suspended first. |
| Tuples and `with` | Tuples pair value arrows in order. `with` pairs alternatives when the value arrow is corepresentable and its target has products. |
| `proc` and Kleisli binds | A final negative term can finish `proc`. Bind an `Up a` directly to sequence it, or use `thunk` to suspend it. |

No additional cut instances are needed. The tests cover open variable
cuts. They do not establish a feedback law for arbitrary mixed cut trees.

The next useful experiment would be a **consumer with a free variable**
in the [Jermaine example](Jermaine.hs). Start with `nowS` or `laterS`,
which are computation morphisms and therefore give linear consumers.
Compare one with a consumer that captures a value and chooses how to
resume its input. Check against the current `mu` and `<|` implementation
before deciding whether explicit stack variables would improve the
example. This tests the missing direction without requiring all of SMC
to assume a dialogue structure.

Run the executable comparisons from the repository root with

~~~sh
cabal run test --offline -- -p '/Duploid.Direct/'
~~~
