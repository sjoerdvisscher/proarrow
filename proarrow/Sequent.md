# Sequent on one page

A Sequent expression describes an arrow from the variables it uses to its result.
The most useful question when reading one is **what happens at a bind?**

```haskell
twice choose = Sqt.runExpr @p @Sqt.I \() -> Sqt.do
  x <- choose
  y <- choose
  (x, y)
```

Here `choose` produces a Boolean. The first bind makes its result available
as a pure variable. The second runs the operation again, carrying `x` along.
The final line returns both values. After a computation bind, Sequent supplies
`give` for a value (including a tuple of values) and passes a computation through unchanged.
Binding once and writing `(x, x)` would share the first result wherever
copying is available.

The [same program](src/Proarrow/Tools/Sequent/Examples.hs) has three
[tested interpretations](test/Examples/Cbpv.hs).

| Operation | What you observe |
| --- | --- |
| Return `True` | `(True, True)` |
| Read and flip a bit, starting at `False` | `(False, True)`, with final state `False` |
| Try both Booleans | All four pairs |

## Which type do I need?

| What you want to express | Start with |
| --- | --- |
| Compose ordinary morphisms | `Term` and `runSqt` |
| Return a value from a dialogue program | `toPole` |
| Return a dialogue command | `runExpr @Pole` |
| Use `rec` or `loop` in a traced category | `procId` |
| Specify the positive result of a computation | `lift @(F b)` |
| Apply a pure morphism to values | `liftExpr @(F _)` |
| Sequence promonad arrows with `-<` | `TermP p` and `proc` |
| Sequence computations returning values under a chosen adjunction | `Monadic @p` |
| Treat a promonad action as a computation | `TermP p` |
| Make the distinction between values and computations part of the program | `Expr @p` and `runExpr` |

The depth `d` determines fresh variable ids and the context `g` lists the
free variables. The formula `a` describes the result.

```haskell
type Monadic sc d g a = Expr sc d g (Up a)
type TermP p sc d g a = Monadic @(KleisliForget p) sc d g a
type Term sc d g (a :: POS k) = Expr sc d g a
```

Each runner chooses a fresh scope `sc`. Binding advances the numeric depth
`d` within that scope. A nested runner can reuse the same port numbers
safely because it cannot refer to an outer term. Pass that term to the
compiled arrow instead. A closed helper can be polymorphic in both
indices.

At a runner boundary a variable binds the whole tensor as one port.
For `a :** b :** c`, both `(x, y, z)` and `((x, y), z)` introduce three
ports. This matters when you use a variable twice. Reusing the whole
input copies the tensor, while reusing `x` copies just its first component.
The unit `I` supplies `()`. Split an embedded pair in a local bind.

The kind `Form p s` records the interpretation `p` and polarity `s`. Both the
context and the result formula determine `p`. In particular,

```haskell
p :: Model c v    -- c +-> v
P :: SIDE p v     -- L, the left collage injection
N :: SIDE p c     -- R, the right collage injection
```

For `s :: SIDE p u`, `u` is the category on that side. For example,
`a :-> b` denotes `Interp a ~~> Interp b` at either polarity.
`Mirror s` follows the original category into the rotated model as `REV (OPPOSITE u)`.

A port uses `Form p s`, an alias for `SYN Direct p s`. Inside a formula,
`ToOp` moves to `SYN Opposite p s`, where the category is `OPPOSITE u`.
`FromOp` brings the result back. The model and polarity stay fixed.
For example, the product of two values is a coproduct in the opposite
of the value category. It works even when the computation category
has no coproducts.

```haskell
type Top :: Form p s
type Top @p @s = FromOp Zero
type a :&& b = FromOp (ToOp a :|| ToOp b)
type a :<- b = FromOp (ToOp b :-> ToOp a)
type a :<<- b = FromOp (ToOp b :->> ToOp a)
```

The opposite category preserves tensor order. Its right internal hom
therefore gives right coclosure. Rotating a whole sequent with `OpModel`
reverses tensor order too, so right closure becomes left coclosure.
Import the derived connectives separately from `SYN (..)`.

When a signature abstracts over both the model and the polarity, name
the polarity on the formula. For example, GHC can infer the endpoint
in `Expr @p sc d g (a :: Form p s)` even when it cannot generalise
`Expr @p sc d g a`. One annotation suffices for repeated uses of `a`.

When the polarity is known, write `Atom a`. Otherwise use `F a` for `a :: v` or `G b` for `b :: c`.
The same plain objects appear in `V`, `C` and `Env`.
Both contexts list ports by descending id. The newest input is on the right
of the tensor, the newest output on the left. Input patterns allocate ids
from left to right and output patterns from right to left, so both preserve
the order of the tuple. This lets `muTilde` and `mu` expose the newest
port without exchanging it with the captured ports.

Polarity and variance are independent. Shifts preserve variance. Logical
negation follows the equivalence between the value category and the
opposite computation category.

```haskell
Up     :: SYN dir p P      -> SYN dir p N
Dn     :: SYN dir p N      -> SYN dir p P
Neg    :: SYN Direct p P   -> SYN Opposite p N
CoNeg  :: SYN Opposite p N -> SYN Direct p P
ToOp   :: SYN Direct p s   -> SYN Opposite p s
FromOp :: SYN Opposite p s -> SYN Direct p s
```

Sequent ports use direct variance. The two port aliases make the conversion explicit.

```haskell
type Consumer a = FromOp (Neg a)
type Covalue b  = CoNeg (ToOp b)
```

For a positive `a`, shifting twice gives `Dn (Up a)`, also called
`Thunk a`. For a negative `b`, it gives `Up (Dn b)`. All four
constructors can be passed unapplied. For example, binding uses
`Returns Up` for expressions and `Returns Dn` for coexpressions internally.

Both sides use `I` and `:**`. In dialogue models the negative tensor
is par. A formula like `Consumer a :** Up b` already fixes the side. When
the unit appears alone, use `I :: Form p N` to specify the negative unit.

Connectives that stay on one side work even when the side is abstract.
For example, `Interp (a :** b)` reduces to `Interp a ** Interp b`
for any `a` and `b` of kind `Form p s`. This lets the same pairing code
handle both polarities. Use `V` and `C` when you want to specify the
positive or negative side explicitly.

| Interpretation | Value arrows | Stack arrows |
| --- | --- | --- |
| `q` | Ordinary morphisms | Ordinary morphisms |
| `KleisliForget q` | Ordinary morphisms | Arrows of `q` |
| `KleisliFree q` | Arrows of `q` | Ordinary morphisms |

A positive term stores a value arrow. A negative term at `G b` stores
`p (Env g) b`. Apply a command directly using `liftExpr @(G _) f x`.
Neither shift is required. The runners return ordinary arrows or commands.

Import `proc` and `TermP` from `Proarrow.Tools.Kleisli`. For a promonad `q`,
`KleisliForget q` puts the Kleisli category on the stack side and
`KleisliFree q` puts it on the value side. Write `Kleisli f` for the
morphism corresponding to `f :: q a b` between `KL a` and `KL b`.

In [Jermaine](test/Examples/Duploid/Jermaine.hs), `liftExpr @(G _) fromS (give seed)`
maps a returned seed to a stream. The destructor `nowS` goes from a
stream to a returned number. Given a stack `j` expecting that number,
`liftCoexpr @(G _) nowS j` builds a stack expecting a stream.

A positive bind substitutes a value. Binding a `Monadic sc d g a`
sequences the computation and gives its continuation a value of type `a`.
This uses corepresentability and strength to carry the remaining inputs.

Use `mu` to bind a stack and `k <| m` to send a computation to it.
A tuple pattern exposes the components of a par. For example, this
exchanges the two outputs of a suspended computation `p`.

```haskell
mu \(kb, ka) -> (ka, kb) <| force p
```

The computation can use inputs from the surrounding scope. Neither
binding the stacks nor connecting them requires `Chirality`.

An open command can have several inputs and outputs. A binder can
distinguish one of them as the focus. Use `x <- Sqt.output f` to bind
the value returned at a focused `Up a` output or `k <- Sqt.input g`
to bind the stack at a focused `Dn b` input. The other ports stay in scope.
In [the two cut orders](test/Examples/Duploid/Direct.md#binding-both-sides-of-a-sequent),
the first statement surrounds the rest of the block. Swapping them
changes which computations the stack can influence.

To introduce and bind a port in one step, write
`x <- Sqt.produce \next -> ...` or `k <- Sqt.consume \q -> ...`.
The producer sends a result to the stack `next` and binds its value as
`x`. The consumer receives a suspension `q` and binds the stack that
uses it as `k`. See [binding both fresh ports](test/Examples/Duploid/Direct.md#binding-both-fresh-ports)
for a program that keeps an output and captures an input across two cuts.

In the Kleisli interpretation, the same negative result can finish `proc`
or supply a value to `<-`. Every Kleisli object wraps a value object.
The formula determines how much structure is available for pattern matching.

| Output in `KleisliForget` | Bound value | Input in `KleisliFree` | Bound stack |
| --- | --- | --- | --- |
| `Up a` | `a` | `Dn b` | `b` |
| `G (KL Bool)` | `F Bool` | `F (KL Bool)` | `G Bool` |
| `G (KL Bool) :** Up a` | `F Bool :** a` | `F (KL Bool) :** Dn b` | `G Bool :** b` |
| Other negative formula denoting `KL x` | `F x` | Other positive formula denoting `KL x` | `G x` |

Both directions preserve nested tensor patterns. For a general model
the inferred pattern is valid only when shifting it back gives the same
object as the original formula. In particular, a shift need not preserve
tensor.

For example, the [Reader example](test/Examples/Duploid/Transform.hs)
builds a negative product with `with`. In this interpretation the
underlying value is a Haskell pair, so the bind can unpack it directly.

```haskell
swappedProduct = proc @I @(F (Bool, Bool)) \() -> Sqt.do
  (x, y) <- with (readBit id) (readBit not)
  (y, x)
```

For example, `liftExpr @(F Bool) not x` in a stateful program negates the value of
`x` without touching the state. Index notation uses the same operation
in `delta (liftExpr f i) j`. The cartesian interface in
[CCC](src/Proarrow/Tools/CCC.hs) uses the positive fragment of `runSqt` over
`PROD k`. Its tensor is the product even when the original tensor is different.
`toCCC` unwraps the resulting `Prod` arrow. This requires no dialogue structure.

The continuation may produce any negative formula. For example,
[`alternatives`](src/Proarrow/Tools/Sequent/Examples.hs) binds a
`Monadic @p sc 0 '[] Bit` and offers two results with `:&&`. Each branch
returns a value. The whole body has a negative product as its result,
so its type uses the more general `Expr`.

Use `runExpr @p @a @b` to bind an input pattern at `a` or
`runCoexpr @p @a @b` to bind an output pattern at `b`. Both yield an
arrow from the interpretation of `a` to that of `b`. For example, a swap
on stacks names the destinations and supplies them in reverse order.

```haskell
swapStacks = runCoexpr @(->) @(G Bool :** G Bool) @(G Bool :** G Bool)
  \(k, l) -> (l, k)
```

When `p` is representable, use `Sqt.runClosed @p @b m` to interpret a closed
computation `m` at `b`. This gives a base arrow from the tensor unit to
`p % C b`. At an ordinary value endpoint this is `V (Dn b)`.
In Hask, supply `()` to get the result. For example,
`Sqt.runClosed flipBit () False` returns `(True, False)`.

With an input pattern, use `thunk` in the body to obtain a value
morphism. At the dialogue pole the following sends a value to its
double negation.

```haskell
toPole @(F a) @(Thunk (F a)) \x -> thunk (give x)
```

Input patterns only split values. Suppose the first input is a suspended
computation returning a pair and the second is a suspended unit computation.
Write `Thunk a` for `Dn (Up a)`. It stores a computation that returns a
value of formula `a`. Use `Dn b` for a general negative result `b`.
Name both inputs, then choose when to run each one.

```haskell
import Proarrow.Category.Instance.Cps qualified as K

type A = F (K.C Int :: K.CPS Int)
type B = F (K.C Bool :: K.CPS Int)

swapAfterTick = runExpr @Pole @(Thunk (A :** B) :** Thunk I) @(Up (B :** A)) \(pair, tick) -> Sqt.do
  (x, y) <- force pair
  () <- force tick
  give (y, x)
```

Swapping the two binds changes which computation gets control first.
If `tick` runs first and discards its continuation, `pair` never runs.
For a stored computation at `Dn b`, `force` uses `KnownObj b` to obtain
`Ob (C b)`. For example, at `Pole` the formula `Up (F a)` denotes
`OP (Dual a)`. Given `Ob a`, the `Up` instance derives the object evidence
through corepresentability. This also works for an abstract dialogue
category.
See the [unit bind tests](test/Props/Sequent.hs) and the
[three-way par example](test/Examples/LinearLogic.hs).

A reader can return the object representing a dialogue computation.
[The reader test](test/Props/Sequent.hs) checks that the continuation sees
the result of the action. The final `liftExpr` applies double negation
introduction in the value category.

```haskell
proc @(F (C Int)) @(F (C ((Int -> Int) -> Int))) \n -> Sqt.do
  m <- bump -< n
  liftExpr @(F (C ((Int -> Int) -> Int))) (doubleNegInv @_ @(C Int)) m
```

### Turning a command around

`opSequent` makes the outputs of an open command its inputs and vice versa.

```haskell
opSequent
  :: (KnownCtx g, KnownCtx delta)
  => Sequent p sc d g delta
  -> Sequent (OpModel p) sc d (Mirrored delta) (Mirrored g)
```

If `p` has an effectful stack category, those effects now live on the
value side. The [state example](test/Props/Sequent/Dual.hs) checks that the
two cuts exchange roles and still run the state updates in the same order.

Each port keeps its id. Rotation reverses the variance of a formula and
the order of its tensor factors. Additive branches keep their order.

```haskell
OpSyn :: SYN dir p s -> SYN (Flip dir) (OpModel p) (Mirror s)
OpSyn (Up a)     = Dn (OpSyn a)
OpSyn (Dn b)     = Up (OpSyn b)
OpSyn (Neg a)    = CoNeg (OpSyn a)
OpSyn (CoNeg b)  = Neg (OpSyn b)
OpSyn (ToOp a)   = FromOp (OpSyn a)
OpSyn (FromOp b) = ToOp (OpSyn b)
OpSyn Zero      = Zero
OpSyn (a :|| b) = OpSyn a :|| OpSyn b
OpSyn (a :** b) = OpSyn b :** OpSyn a
OpSyn (a :-> b) = OpSyn a :->> OpSyn b
OpSyn (a :->> b) = OpSyn a :-> OpSyn b
```

A port needs a direct formula. `Mirrored` views each formula in its local
opposite before rotating it. This keeps the port direct because `OpSyn`
flips variance.

```haskell
OpSyn (ToOp a)          = FromOp (OpSyn a)
OpSyn (ToOp Zero)       = Top
OpSyn (ToOp (Up a))     = FromOp (Dn (OpSyn a))
OpSyn (ToOp (a :|| b))  = FromOp (OpSyn a :|| OpSyn b)
```

The syntax records the variance conversion. A binder like `mu` can use
the rotated formula directly. An operation that matches a particular
constructor may need the internal `reindexTerm` helper to expose it. The
[duality tests](test/Props/Sequent/Dual.hs) do this for `Dn` before `force`
and for `:&&` before `exl`. In each case GHC checks that the stored
arrow type stays the same.

Rotation changes the model. Logical negation operates within a model.

## When does a function run its effects?

`lam` captures its context in the value category. Applying the resulting function with `(!)` evaluates its body. In the reader model the value category is Hask.
To abstract over a computation there, use `lam` with `thunk` in the body
and `force` on the application. The resulting function has formula
`F Bool :-> Thunk (F Bool)`.

## What can a program do with just one shift?

**Storing a computation and sequencing it are separate capabilities.**
When designing an interpretation, ask what the program needs to do
with a computation. The answer determines which structure to request.

The closest familiar starting point is Haskell’s `Arrow` notation.
In `proc`, a later step can consume an earlier result while the program
retains a fixed set of steps. Proarrow splits the work of `Arrow` between
`Promonad` (identity, composition and lifting pure maps) and strength
(carrying another input alongside a step). The [`Arr` adapter](src/Proarrow/Profunctor/Instance/Arrow.hs)
uses `second` for that strength.

Sequent also lets us choose separate categories for values and computations.
For the ordinary interpretation `p` with `p :: c +-> v`, a computation with inputs `x` and result `b` denotes
`p x b`. The two categories can differ. The two ways to express this
arrow inside one of them give different programming operations.

| Structure | View of `p x b` | What it buys us |
| --- | --- | --- |
| `Representable p` | `x ~> p % b` in `v` | Store a computation as a value with `thunk`, resume it with `force`, or copair computation branches in `caseOf`. |
| `Corepresentable p` | `p %% x ~> b` in `c` | Return a value with `give`, sequence a computation with a continuation, or pair alternatives with `with`. |

Both together give an adjunction. Now `thunk (give x)` embeds a value
into the induced monad, whose object map is `a ↦ p % (p %% a)`.

The examples below share these imports and use the project’s language extensions.

```haskell
{-# LANGUAGE QualifiedDo #-}
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent (SYN (..), type F, type G)
import Proarrow.Category.Monoidal (Tensor)
import Proarrow.Category.Monoidal.Rev (REV (R), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, PremonoidalProfunctor, Strong (..), firstViaSwap)
import Proarrow.Core (Profunctor (..), Promonad (..))
import Proarrow.Profunctor.Instance.Star (Star, pattern Star)
import Prelude hiding ((.), id)
```

### Collect results as values

With `Star []`, an arrow from `a` to `b` is a function `a -> [b]`.
Each supplier offers several prices for a stock item. We want to compare
all the offers, including the case where one supplier has none.

```haskell
type Offers = G Int

prices :: (String -> [Int]) -> (String -> [Int]) -> String -> Maybe Int
prices a b = Sqt.runExpr @((Star [])) @(F String) @(F (Maybe Int)) \sku -> Sqt.do
  xs <- Sqt.thunk (Sqt.liftExpr @Offers ((Star a)) sku)
  ys <- Sqt.thunk (Sqt.liftExpr @Offers ((Star b)) sku)
  Sqt.liftExpr @(F (Maybe Int)) cheapest (xs, ys)
  where
    cheapest (xs, ys) = case xs ++ ys of
      [] -> Nothing
      zs -> Just (minimum zs)
```

Both binds are value substitutions. Each variable denotes a whole list.
Offers `[125,99]` and `[110]` give `Just 99`. Two empty lists give
`Nothing`. The example needs no monad operations on lists.

### Compose through a thunk

Suppose `f :: p (p % a) b` and `g :: p (p % b) c`. Starting with a
variable `x` of formula `Dn (G a)`, we can write

```haskell
Sqt.do
  y <- thunk (liftExpr @(G b) f x)
  liftExpr @(G c) g y
```

Here `thunk` turns `f` into `index f`, and the positive bind substitutes
that value into `g`. The resulting arrow is `lmap (index f) g`, exactly
the composition in [`Coinduced p`](src/Proarrow/Profunctor/Instance/Induced.hs).

### Bind from the output end

In the [Reader example](test/Examples/Cbpv.hs), `bump` and `scale` both
read the same Boolean environment. We can build their composition from
the final output `k` using cobinding.

```haskell
runCoexpr @(KleisliFree (Reader (OP Bool))) @(Dn (G Int)) @(G Int) \k -> Sqt.do
  j <- k >- Kleisli scale
  j >- Kleisli bump
```

The first line builds a stack `j` that scales its input and sends the
result to `k`. The second feeds the result of `bump` to `j`. So the
input still goes through `bump` first. With input 5, the true branch
computes `2 * (5 + 1)` and the false branch computes `3 * 5`.

Binding a coexpression at `Dn b` introduces a stack pattern at `b`.
If the body ends in a stack or a tuple of stacks, Sequent inserts `receive`,
just as it inserts `give` for a value after a computation bind. A command
passes through unchanged. Binding an ordinary stack leaves the body’s
polarity alone. In both cases other outputs pass on the right, and the
usual rules for sharing and discarding outputs apply.

### Sequence steps and inspect the plan

Suppose an arrow records the names of its steps alongside a function.
Composition concatenates the names in execution order and composes the
functions. Strength carries an extra input through each step unchanged.

```haskell
data Plan a b = Plan [String] (a -> b)

instance Profunctor Plan where
  dimap f g (Plan ns h) = Plan ns (g . h . f)
  r \\ Plan{} = r

instance Promonad Plan where
  id = Plan [] id
  Plan bs g . Plan as f = Plan (as ++ bs) (g . f)

instance Strong Tensor Plan where
  act (Plan ns f) = Plan ns (\(x, a) -> (x, f a))

instance Strong RightTensor Plan where
  act @(R x) = firstViaSwap @x

instance PremonoidalProfunctor Plan
instance Freyd Plan

invoice :: Plan Int (Int, Int)
invoice = Sqt.proc @(F Int) @(F Int :** F Int) \amount -> Sqt.do
  net <- Plan ["discount"] (\x -> x - 10) Sqt.-< amount
  tax <- Plan ["tax"] (\x -> x `div` 5) Sqt.-< net
  (net, tax)
```

We can read `["discount","tax"]` before supplying an amount. Applying
the function to `110` gives `(100,20)`. Here `proc` uses the corepresentable
`KleisliForget Plan`. A representation in ordinary Haskell values would
lose the static distinction between plans on an empty input type, where
all total functions agree.

### Where do Applicative and Monad fit?

An applicative functor can combine two computations whose inputs are
already available. A monad can also use one result to choose the next
computation. In Sequent we can ask more specific questions.

* Can we combine arrows side by side? In `proc`, `(**)` sequences
  computations left to right using strength. Other CBPV interpretations
  use the tensor supplied by `MonoidalProfunctor`.
* Can a continuation keep other inputs in scope? The open computation
  bind uses `Strong Tensor (Induced p)` to carry them.
  In `invoice`, this keeps `net` available after computing `tax`.
* Can we choose the next arrow at run time? The steps of `invoice` are
  fixed even though the second step consumes the first result.
  Haskell’s `ArrowApply` adds dynamic application. For an arrow `arr`
  with `ArrowApply`, Proarrow can represent `Arr arr a b` by
  `a -> arr () b`. This is the extra step that lets an arrow itself
  be supplied as a value and applied at run time.

Logical negation is a further choice. For a model `p`, the
[chirality interface](src/Proarrow/Category/Monoidal/Chirality.hs) acts on
`p`, the commands between plain objects. The shifts `Up` and
`Dn` still use the original model. This lets `CoNeg (Neg a)` cancel even
when `Dn (Up a)` carries effects.

In the [two-reader example](test/Examples/Duploid/Chirality.hs), a command
observes one Boolean environment at each endpoint. Turning the command
exchanges its two arguments while each reader stays at its own endpoint.
Applying an abstracted command allows the argument to read the value-side
environment before the command runs.

## How do `runSqt` and `proc` choose an interpretation?

`runSqt @a @b` checks the body against the positive formula `b` and produces
a base arrow `V a ~> V b`. It uses `Id`, so both sides live in `k` and
both shifts act as identities. Swapping two wires needs symmetry.

```haskell
swapT = runSqt @(F a :** F b) @(F b :** F a) \(a, b) -> (b, a)
```

Use `runSqt1` for embedded endpoints. If the result object is known
but its formula is ambiguous, `@(F _)` picks the embedded formula.
The [hom example](test/Examples/Duploid/Contexts.hs) carries a free
input across two computations in an arbitrary symmetric monoidal category.

Use `toPole` or `toPole1` for compact-closed operations such as `create`.
More generally, `runExpr1 @p` abbreviates
`runExpr @p @(F _) @(F _)` for a value morphism. Applying a base arrow to
a wire with `(-$)` preserves its interpretation. For a closed wire write `f -$ unit`.
With `f -$ ()`, the result must determine the model.

`proc @a @b` runs `runExpr @(KleisliForget p)` and unwraps the resulting
arrow of `p`. Both endpoints are positive. The body can return a value,
which gets an implicit `give`, or any computation whose result object
is `KL (V b)`. In the reader example above the output
is the object of a dialogue computation. Writing `Up` in the Kleisli
interpretation would instead describe a reader action.

Choose the operator by the result you want.

| | Expression | Coexpression |
| --- | --- | --- |
| Pure | `f -$ x` produces `F b` | `k $- f` expects `G a` |
| Shifted | `f -< x` produces `Up (F b)` | `k >- f` expects `Dn (G a)` |

Inside `proc`, use `Kleisli f -< x` to apply a promonad arrow.
In `procId` the corresponding arrow is an ordinary morphism. For example,
`(+ 1) -$ x` is a value and `(+ 1) -< x` is a computation returning that value.

A helper on embedded inputs can be polymorphic in the interpretation
by taking an `Expr @(p :: Model c v) sc d g (F a)`.
For example, the same suspended reader can be run in either interface.

```haskell
resumeProc :: ReadBit (Bool -> Bool) Bool
resumeProc = Sqt.proc @(Sqt.Thunk Bit) @Bit Sqt.force
```

## Consumers and commands

The two common forms of suspended computation are

```haskell
type Thunk a    = Dn (Up a)
type Receiver a = Dn (Consumer a)
```

Forcing a `Thunk a` gives a computation that produces an `a`. Forcing
a `Receiver a` gives a consumer that accepts an `a`. The [broker](test/Examples/Sessions.hs)
binds both in one pattern at `Thunk Buy :** Receiver Buy`.

With `Chirality p`, a consumer binds a value and runs a command. For
example, this consumer takes a pair containing a value and a stored
consumer, then sends the value to it.

```haskell
cont @(a :** Receiver a) \(x, k) -> cut (force k) x
```

The body is a command of type `Expr sc d g (I :: Form p N)`. It carries the same arrow
as a sequent with no outputs. A consumer `k` has type `Expr sc d g (Consumer a)`.
Chirality lets us expose its argument as a focused input in
`In p sc d g '[] a`, keeping the captured inputs `g`.
Write `cut k x` to supply that argument. To pass the consumer in a pair, store it with
`thunk` first. The resulting value has formula `Receiver a`.

A continuation can also be a value at `Covalue b`. This lets an inner
consumer capture it. Write `doubleNegC (cont @(Covalue b) body)` to bind
that value and `cutN m k` to supply it to a computation. See the
[relay example](test/Examples/Duploid/Dialogue.hs).
At `Pole`, `Covalue (Up a)` and
`Receiver a` denote the same object. Their formulas record how to use them.

For a stack `k`, write `f -< x |> k` or `k <| f -< x`. Arrow application
binds more tightly than both operators. These expressions compose the
same arrows in the same order. For a stored dialogue consumer, use
`cut (force toBuyer) (annotate -$ receipt)` as in the broker example.

## What changes with the interpretation?

A wire has type `Expr sc d g (a :: POS k)`. The kind `POS k` fixes the
interpretation to `Id`. For a dialogue formula `b :: DialogueForm k N`, use
`Expr @Pole sc d g b` for the computation. Store it explicitly with
`thunk` at `Dn b`. To apply a pure arrow to the stored computation,
write `liftExpr @result f (thunk t)`. Use `force` to resume it.

A generic `Expr @p` helper can leave the interpretation open. For instance, `Thunk (F Bool)` denotes `Bool`
under the identity interpretation and `Bool -> (Bool, Bool)` under Boolean
state. To reuse a pure helper across models, keep its argument polymorphic
in `p`, for example `Expr @p sc d g (F Bool)`.

Ordinary bind takes a computation that returns `a` and a continuation
that uses `a` alongside some captured inputs `z`.
With the contexts already in order, the types are

```haskell
m      :: p x (p %% a)
k      :: p (z ** a) w
result :: p (z ** x) w
```

`PositiveBind q` combines corepresentability with `Strong Tensor (Induced q)`
to carry inputs. Dually, `NegativeBind q` combines representability with
`Strong RightTensor (Coinduced q)` to carry outputs.
For `KleisliForget p` and `KleisliFree p` these strengths come from `p`.
An open cut carries ports on both sides and requires
`PositiveCut q` or `NegativeCut q`. Each entails the corresponding bind. When the producer has no other
outputs, positive cut must agree with bind. Dually, when the consumer
has no other inputs, negative cut must agree with cobind. This also
applies when a model supplies its own strength.
If the computation endpoint itself lacks a structural tensor,
`proc` can still sequence arrows of `Induced q` when it is Freyd.

For example, [`wireTrace`](test/Examples/Cbpv.hs) uses `Induced BitState`.

```haskell
wireTrace = proc @Bit @(Bit :** Bit :** Bit :** Bit) \input -> Sqt.do
  old <- inducedBit flipBit
  new <- inducedBit readBit
  (input, old, old, new)
```

The flip runs once. The read observes the updated bit and the input
survives both binds. The test compares this with the direct state
adjunction and its Kleisli interpretation for every input and state.

### Binding a tuple of stacks

The same tuple syntax works on either side of a bind. Given two stacks
`left` and `right`, these blocks bind the same tensor and exchange its inputs.

```haskell
Sqt.do
  (x, y) <- (left, right)
  (y, x)

Sqt.do
  (x, y) <- left ** right
  (y, x)
```

An expression in the tuple selects value constants of type `Unit ~> a`.
A coexpression selects stack constants of type `a ~> Unit`. If every
component is a constant, an expected `Expr` or `Coexpr` result supplies
the direction.

### Two computations or one computation returning a pair?

For terms of the same polarity, `(x, y)` denotes `x ** y`. Both preserve
the two formulas and use the same tensor. For [Boolean state](test/Examples/Cbpv.hs),
compare the two ways to flip a bit twice, starting with `False`.

| Program body | Formula | Result |
| --- | --- | --- |
| `flipBit ** flipBit` | `Up Bit :** Up Bit` | `((True, False), (True, False))` |
| `Sqt.do { x <- flipBit; y <- flipBit; (x, y) }` | `Up (Bit :** Bit)` | `(False, (False, True))` |

The tensor of `BitState` supplies the same initial state to both flips.
Each returns its own final state and the old bit. With binds, the second
flip receives the first flip's final state.

For `KleisliForget p`, both formulas denote the same object
because `C (Up a)` reduces to `V a`. A Kleisli bind can therefore
unpack a tensor of `Up` terms as one returned tuple. Sequent uses `premon`
to run the left computation first. In the [Writer example](test/Examples/Duploid/Transform.hs)
the log is `["left", "right"]` even after swapping the results.

```haskell
pairAction :: Expr @(KleisliForget (Writer [String])) sc d '[] (Up Bit :** Up I :** Up Bit)
pairAction = assemble (Kleisli (tick "left" False) -< (), give (), Kleisli (tick "right" True) -< ())

swapAction :: Writer [String] () (Bool, Bool)
swapAction = proc @I @(F (Bool, Bool)) \() -> Sqt.do
  (x, (), y) <- pairAction
  (y, x)
```

This example only needs ordered pairing. A tensor on `KLEISLI p` requires
`CommutativePromonad p` because interchange can change the order of effects.
For `Writer m`, composing within each branch before pairing produces
`f <> h <> g <> k`. Pairing before composing produces `f <> g <> h <> k`.
A commutative log monoid makes these agree. A list of messages records
the difference.

Rotating a pair reverses the tensor factors. In the original model,
`premon (rotate f) (rotate g)` therefore runs `g` before `f`. With
Writer this reverses the log as well as the result ports. Taking the
opposite alone preserves the order.

[The reader example](test/Examples/Duploid/Contexts.hs)
expresses the same operation with `proc` and with `Expr @(KleisliForget p)`.
With `Sqt.runExpr @(KleisliForget ReadBit)`, the result formula determines the arrow.

```haskell
swapBits :: (Bool, Bool) -> (Bool, Bool)
swapBits = Sqt.runExpr @(KleisliForget ReadBit) @(Bit :** Bit) \(x, y) -> (y, x)

resume :: KleisliForget ReadBit (Bool -> Bool) (KL Bool)
resume = Sqt.runExpr @(KleisliForget ReadBit) @(Sqt.Thunk Bit) Sqt.force
```

A tuple of values builds a tensor. Returning `(y, x)` swaps the values and
`give (y, x)` returns the swap as a computation. On the right of `<-`,
Sequent assembles the whole tuple before binding it. Both
`(c, x)` and `(x, c)` interpret a pure constant `c` in the semantics of `x`.
Dually, a stack tuple `(k, f)` can use a constant `f :: a ~> Unit` in the
computation category. The second input goes to `f` and contributes no
output port. The first input still goes to `k`.

A bare bind `x <- f` abbreviates `x <- f -< ()` when `f` is already an
arrow of the computation endpoint `c`. Its input is the shifted unit
`C (Up I)`. In `proc` this is `KL Unit`. In `BitState`
it is `(Bool, ())`, so the action can read and update the bit.
Use `x <- Kleisli f` for a promonad action in `proc` or `x <- f -$ unit`
for a pure constant in `runSqt`.

Application and binding have different requirements. For example, in
`KleisliFree (Reader (OP Bool))`, an arrow `(Bool, ()) -> (Bool, Bool)` can
produce a computation with `f -< ()`. The ordinary computation bind
needs strength on the induced promonad. This model provides
strength on the coinduced promonad for cobinding, so `x <- f -< ()` is unavailable here.

A tuple cannot mix values and computations. Bind a computation before
pairing its result with a value. For example, the [audio echo](tools/smc-audio/SmcAudio.hs)
feeds the delayed output back into the mixer.

```haskell
rec output <- Sqt.do
      wet <- delay -< output
      mix -< (input, wet)
```

The model's two shifts give these arrows, omitting object evidence.

```haskell
Induced p x y     -- p x (p %% y)
Coinduced p x y   -- p (p % x) y
```

With both residuals empty, positive cut agrees with composition in
`Induced p` and negative cut with composition in `Coinduced p`.
Their identities are `corepUniv` and `repUniv`. Leaving one residual
open gives strength on the left for `Induced p` and on the right for
`Coinduced p`. Feedback additionally needs costrength.

To see why the laws hold, write `f ; g` for composition in execution
order and omit structural isomorphisms. For a positive arrow `f`
returning `a`, define `carry z f` by cutting it against the variable
at `z ** a`. For any positive continuation `k` with that input,

```haskell
carry z f ; k = bindP @p @a @z f k
```

Reassociate the two cuts and the intermediate variable disappears by
the unit law. With the residual input empty, this gives ordinary
composition, whose units and associativity are precisely those of cut.
Taking `k` to carry another wire gives the tensor law for strength.
Taking it to carry a second computation gives preservation of composition.
Naturality of cut in the residual input lets a map on the carried wire
slide from one end to the other. The negative argument exchanges inputs
with outputs and carries the residual on the right.

The feedback wire of `loop` lives in the value
category. It closes the right wire with `Costrong RightTensor (Induced p)`.
A value `rec` block groups feedback on the left, so it uses `Costrong Tensor`
and the same strength as ordinary binding to pass the remaining outputs
to the continuation alongside any captured inputs. For `KleisliForget p`,
both operations come from `p`. For `(->)`, they give ordinary lazy
feedback, as in the [feedback tests](test/Props/Sequent.hs).

In a coexpression, `rec` binds destinations. The block below names
the input of a circuit and connects its second output back to its second
input. The external destination `k` receives the first output.

```haskell
step :: (Bool, Int) -> (Int, Int)
step (flag, u) = (2 * u, if flag then 6 else 3)

route = Sqt.runCoexpr @(KleisliFree (->)) @(Dn (G Bool)) @(G Int) \k -> Sqt.do
  rec (input, j) <- (k, j) Sqt.>- Kleisli step
  input
```

With `True`, the circuit sends 6 to `j` and 12 to `k`. Rotation through
`OpModel` reuses the value implementation and puts feedback on the
right. This requires `Strong RightTensor (Coinduced p)` and
`Costrong RightTensor (Coinduced p)` along with representability and
a monoidal computation category. If both the block and its continuation
use a destination, its commutative monoid combines the contributions.
See the [shared payment example](test/Examples/Duploid/Direct.hs).

For explicit feedback on the left, `coLoop @u @a` binds a feedback output of formula `u` and
leaves an input of formula `Dn a`. The body expects the feedback wire
first and the external input second. Other outputs remain in scope.

```haskell
step :: (Int, Bool) -> (Int, Int)
step (u, flag) = (if flag then 6 else 3, 2 * u)

feedback = runCoexpr @(KleisliFree (->)) @(Dn (G Bool)) @(G Int) \k ->
  coLoop @(G Int) @(G Bool) \j -> (j, k) >- Kleisli step
```

The first output of `step` goes to `j`, which feeds it back as `u`.
The second goes to `k`, giving 12 for `True` and 6 for `False`.
`coLoop` closes the left wire with `Costrong Tensor (Coinduced p)`.
Neither explicit loop requires symmetry. The body can still require it if it permutes ports.
A stack body gets an implicit `receive`, as in the [feedback examples](test/Examples/Cbpv.hs).

For a pure arrow, `f -$ x` abbreviates `liftExpr @(F _) f x`. For an action, `f -< x`
abbreviates `lift @(F _) f x`. For a command, give `liftExpr` the result formula. For example, the
[broker](test/Examples/Sessions.hs) receives a command
`sell :: p (Name ** Credit) (p %% Receipt)`. With `Result = F Receipt`,
the broker binds the receipt with

```haskell
receipt <- liftExpr @(Up Result) sell (name, credit)
```

The input and result of `lift` or `liftExpr` share a model. When the input consists
only of constants, the surrounding expression may leave the model
ambiguous. For example, `liftExpr @(F Function :: POS (INT Net)) openPackage identityPackage`
selects the dialogue model in [InteractionCombinators](test/Examples/InteractionCombinators.hs).
The same applies to `f -< ()`. For a closed Kleisli computation, bind
`x <- f` directly or give `f -< ()` a result type such as `TermP p sc d '[] (F b)`.

In `liftExpr @b f x`, the input and result formulas determine how to read
`f`. A value can feed a value morphism or a profunctor arrow. A computation
can feed a computation morphism. Given the same arrow from `a` to `b`,
`liftCoexpr @a f k` takes a coexpression expecting `b` and makes it expect
`a`. Both lifts take the new formula first. Use `contraLiftAs` to act on a
consumer or covalue through negation. See [Applying one arrow](Sequent-API.md#applying-one-arrow).

A shift lets you express a command as an arrow in one of the two categories.
For example, `BitState` has the following two ways to ask a question about a
value `x` in state `s`. A stack arrow takes `(s, x)` together. A value arrow
takes `x` and returns a function waiting for `s`.

```haskell
liftUp @Query (Id (uncurry choose)) x
liftDn @Bit (Id (flip choose)) k
```

The first expression produces an answer. The second builds a coexpression
that sends the answer to `k`. In `KleisliFree p`, write `k >- Kleisli f` to precompose
a stack with an arrow of `p`. This abbreviates `liftDn @(Dn (G _)) f k`.

Because `(**)` need not determine its factors, [traceT](src/Proarrow/Tools/Sequent/Examples.hs)
gives the tensor formula directly to `lift`. This keeps the feedback pattern simple.

```haskell
rec (b, u) <- lift @(F b :** F u) h (a, u)
```

In `pairAction`, `give ()` is a computation alongside the two log actions.
A bare `()` is a value. To pass a computation as a value without running
it, use `thunk`.

```haskell
(first, later, ()) <- (x, thunk flipBit, ())
```

Here `later` stays suspended until `force later`.

[Public API inventory and design decisions](Sequent-API.md)
