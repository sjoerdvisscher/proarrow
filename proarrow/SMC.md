# SMC on one page

An SMC expression describes an arrow from the variables it uses to its result.
The most useful question when reading one is **what happens at a bind?**

```haskell
twice choose = S.runExpr @p @S.I \() -> S.do
  x <- choose
  y <- choose
  (x, y)
```

Here `choose` produces a Boolean. The first bind makes its result available
as a pure variable. The second runs the operation again, carrying `x` along.
The final line returns both values. After a computation bind, SMC supplies
`give` for a value (including a tuple of values) and passes a computation through unchanged.
Binding once and writing `(x, x)` would share the first result wherever
copying is available.

The [same program](src/Proarrow/Tools/SMC/Examples.hs) has three
[tested interpretations](test/Examples/Cbpv.hs).

| Operation | What you observe |
| --- | --- |
| Return `True` | `(True, True)` |
| Read and flip a bit, starting at `False` | `(False, True)`, with final state `False` |
| Try both Booleans | All four pairs |

## Which type do I need?

| What you want to express | Start with |
| --- | --- |
| Compose ordinary morphisms and dialogue wires | `Term` and `toSMC` |
| Return a dialogue command | `runExpr @(Plain Pole)` |
| Use `rec` or `loop` in a traced category | `procId` |
| Apply an arrow with a specified positive result formula | `lift @(F b)` |
| Apply a pure morphism to values | `liftExpr @(F _)` |
| Sequence promonad arrows with `-<` | `TermP p` and `proc` |
| Sequence computations returning values under a chosen adjunction | `Monadic @p` |
| Treat a promonad action as a computation | `TermP p` |
| Make the distinction between values and computations part of the program | `Expr @p` and `runExpr` |

The depth `d` determines fresh variable ids and the context `g` lists the
free variables. The formula `a` describes the result.

```haskell
type Monadic d g a = Expr d g (Up a)
type TermP p d g a = Monadic @(ViaForget p) d g a
type Term d g (a :: POS k) = Expr d g a
```

The kind `SYN p s` records the interpretation `p` and polarity `s`. Both the
context and the result formula determine `p`. In particular,

```haskell
v :: CAT j
c :: CAT k
p :: Model c v    -- KLEISLI c +-> KLEISLI v
```

The two promonads determine the object kinds. When the surrounding formula
fixes the polarity, write `Atom a`. To choose the polarity explicitly, use
the positive alias `F a` for `a :: j` or the negative alias `G b` for `b :: k`.
The same plain objects appear in `V`, `C` and `Env`.
Both contexts list ports by descending id. The newest input is on the right
of the tensor, the newest output on the left. Input patterns allocate ids
from left to right and output patterns from right to left, so both preserve
the order of the tuple. This lets `muTilde` and `mu` expose the newest
port without exchanging it with the captured ports.
A pattern can therefore rearrange ports even when an effectful category
has no monoidal tensor on arrows.

Two constructors change polarity. GHC can infer the direction from either side.

| Constructor | From `P` to `N` | From `N` to `P` |
| --- | --- | --- |
| `Shift` | `Up` | `Dn` |
| `Negate` | `Neg` | `CoNeg` |

For a positive `a`, `Shift (Shift a)` is `Dn (Up a)`, also called
`Thunk a`. For a negative `b`, `Shift (Shift b)` is `Up (Dn b)`.
GHC reduces `Flip (Flip s)` to `s` when the polarity is known.
If `s` is abstract, specialise to `P` or `N` before nesting shifts.
Adding `Flip (Flip s) ~ s` to the same signature doesn't help GHC
kind-check the nested formula.

Connectives that stay on one side work even when the side is abstract.
For example, `Interp (a :** b)` reduces to `Interp a ** Interp b`
for any `a` and `b` of kind `SYN p s`. This lets the same pairing code
handle both polarities. Use `V` and `C` when you want to specify the
positive or negative side explicitly.

| Interpretation | Value arrows | Stack arrows |
| --- | --- | --- |
| `Plain q` | Ordinary morphisms | Ordinary morphisms |
| `ViaForget q` | Ordinary morphisms | Arrows of `q` |
| `ViaFree q` | Arrows of `q` | Ordinary morphisms |

`ViaForget q` abbreviates `Values (KleisliForget q)`, and `ViaFree q`
abbreviates `Stacks (KleisliFree q)`. Use the matching patterns
`ViaForget f` and `ViaFree f` to wrap or extract a command `f :: q a b`.

Ordinary arrows at these endpoints are wrapped in `Id` from
`Proarrow.Profunctor.Instance.Identity`. For a positive result at `Plain q`
or `Values q`, use `unId` to extract the base arrow from `runExpr` or `runExpr1`.
At `Plain Pole`, `toSMC` and `toSMC1` do this for you.

A positive term stores a value arrow. A negative term at `G b` stores
`Restricted p (Env g) b`, which wraps one `p (KL (Env g)) (KL b)`.
For an ordinary profunctor `q`, choose `Plain q`. Use `plain f` to embed
a command of `q` and `unPlain` to extract it. For example, you can use
`liftExpr @(G _) (plain f) x` without either shift.

In [Jermaine](test/Examples/Duploid/Jermaine.hs), `liftExpr @(G _) fromS (give seed)`
maps a returned seed to a stream. The destructor `nowS` goes from a
stream to a returned number. Given a stack `j` expecting that number,
`liftCoexpr @(G _) nowS j` builds a stack expecting a stream.

A positive bind substitutes a value. Binding a `Monadic d g a`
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
distinguish one of them as the focus. Use `x <- SMC.output f` to bind
the value returned at a focused `Up a` output or `k <- SMC.input g`
to bind the stack at a focused `Dn b` input. The other ports stay in scope.
In [the two cut orders](test/Examples/Duploid/Direct.md#binding-both-sides-of-a-sequent),
the first statement surrounds the rest of the block. Swapping them
changes which computations the stack can influence.

To introduce and bind a port in one step, write
`x <- SMC.produce \next -> ...` or `k <- SMC.consume \q -> ...`.
The producer sends a result to the stack `next` and binds its value as
`x`. The consumer receives a suspension `q` and binds the stack that
uses it as `k`. See [binding both fresh ports](test/Examples/Duploid/Direct.md#binding-both-fresh-ports)
for a program that keeps an output and captures an input across two cuts.

In the Kleisli interpretation, the same negative result can finish `proc`
or supply a value to `<-`. Every Kleisli object wraps a value object.
The formula determines how much structure is available for pattern matching.

| Computation formula | Value bound by `<-` |
| --- | --- |
| `Up a` | `a` |
| `G Bool` | `F Bool` |
| `G Bool :** Up a` | `F Bool :** a` |
| Other negative formula denoting `x` | `F x` |

For example, the [Reader example](test/Examples/Duploid/Transform.hs)
builds a negative product with `with`. In this interpretation the
underlying value is a Haskell pair, so the bind can unpack it directly.

```haskell
swappedProduct = proc @I @(F (Bool, Bool)) \() -> SMC.do
  (x, y) <- with (readBit id) (readBit not)
  (y, x)
```

For example, `liftExpr @(F Bool) not x` in a stateful program negates the value of
`x` without touching the state. Index notation uses the same operation
in `delta (liftExpr f i) j`. The cartesian interface in
[CCC](src/Proarrow/Tools/CCC.hs) uses the positive fragment of `toSMC` over
`PROD k`. Its tensor is the product even when the original tensor is different.
`toCCC` unwraps the resulting `Prod` arrow. This requires no dialogue structure.

The continuation may produce any negative formula. For example,
[`alternatives`](src/Proarrow/Tools/SMC/Examples.hs) binds a
`Monadic @(Plain p) 0 '[] Bit` and offers two results with `:&&`. Each branch
returns a value. The whole body has a negative product as its result,
so its type uses the more general `Expr`.

Use `runExpr @p @a @b` to bind an input pattern at `a` or
`runCoexpr @p @a @b` to bind an output pattern at `b`. Both yield an
arrow from the interpretation of `a` to that of `b`. For example, a swap
on stacks names the destinations and supplies them in reverse order.

```haskell
swapStacks = unId $ runCoexpr @(Plain (->)) @(G Bool :## G Bool) @(G Bool :## G Bool)
  \(k, l) -> (l, k)
```

When `Restricted p` is representable, use `SMC.runClosed @p @b m` to interpret a closed
computation `m` at `b`. This gives a base arrow from the tensor unit to
`Restricted p % C b`. At an ordinary value endpoint this is `V (Dn b)`.
In Hask, supply `()` to get the result. For example,
`SMC.runClosed flipBit () False` returns `(True, False)`.

With an input pattern, use `thunk` in the body to obtain a value
morphism. At the dialogue pole the following sends a value to its
double negation.

```haskell
toSMC @(F a) @(Thunk (F a)) \x -> thunk (give x)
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

swapAfterTick = runExpr @(Plain Pole) @(Thunk (A :** B) :** Thunk I) @(Up (B :** A)) \(pair, tick) -> SMC.do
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
See the [unit bind tests](test/Props/SMC.hs) and the
[three-way par example](test/Examples/LinearLogic.hs).

A reader can return the object representing a dialogue computation.
[The reader test](test/Props/SMC.hs) checks that the continuation sees
the result of the action. The final `liftExpr` applies double negation
introduction in the value category.

```haskell
proc @(F (C Int)) @(F (C ((Int -> Int) -> Int))) \n -> SMC.do
  m <- bump -< n
  liftExpr @(F (C ((Int -> Int) -> Int))) (doubleNegInv @_ @(C Int)) m
```

### Turning a command around

`opSequent` makes the outputs of an open command its inputs and vice versa.

```haskell
opSequent
  :: (KnownCtx g, KnownCtx delta)
  => Sequent p d g delta
  -> Sequent (OpModel p) d (Mirrored delta) (Mirrored g)
```

If `p` has an effectful stack category, those effects now live on the
value side. The [state example](test/Props/SMC/Dual.hs) checks that the
two cuts exchange roles and still run the state updates in the same order.

Each port keeps its id. `Mirrored` applies `OpSyn` to its formula. For example,
a stack accepting a coproduct becomes a value offering a product. The
rotated formula exposes the product directly, so `exl` can select its first
branch. Tensor reverses its arguments while the additive branches stay in order.

```haskell
OpSyn (a :|| b) = OpSyn a :&& OpSyn b
OpSyn (a :** b) = OpSyn b :** OpSyn a
OpSyn (a :-> b) = OpSyn b :<<- OpSyn a
OpSyn (a :->> b) = OpSyn b :<- OpSyn a
OpSyn (a :<- b) = OpSyn b :->> OpSyn a
OpSyn (a :<<- b) = OpSyn b :-> OpSyn a
OpSyn (Up a)    = Dn (OpSyn a)
OpSyn (Neg a)   = CoNeg (OpSyn a)
```

Rotation changes the model. Logical negation operates within a model.

## When does a function run its effects?

`lam` captures the inputs in scope. Applying the resulting function with
`(!)` runs the body. For example, with `ViaFree (Writer [String])`, a
positive `F Bool :-> F Bool` denotes `Bool -> ([String], Bool)`. Creating
the function writes nothing. Calling it can write to the log. An ordinary
Haskell function can still be embedded as `F (Bool -> Bool)`.

The choice of endpoint matters. In `ViaForget q` the value endpoint is
`Id`, so a positive `F Bool :-> F Bool` denotes `Bool -> Bool`.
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

SMC also lets us choose separate categories for values and computations.
For the ordinary interpretation `Plain p` with `p :: c +-> v`, a computation with inputs `x` and result `b` denotes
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
import Proarrow.Tools.SMC qualified as S
import Proarrow.Tools.SMC (SYN (..), type F, type G, Dn, Up, Neg, CoNeg)
import Proarrow.Category.Monoidal (Tensor)
import Proarrow.Category.Monoidal.Strength (Strong (..))
import Proarrow.Core (Profunctor (..), Promonad (..))
import Proarrow.Profunctor.Instance.Identity (unId)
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
prices a b = unId $ S.runExpr @(S.Plain (Star [])) @(F String) @(F (Maybe Int)) \sku -> S.do
  xs <- S.thunk (S.liftExpr @Offers (S.plain (Star a)) sku)
  ys <- S.thunk (S.liftExpr @Offers (S.plain (Star b)) sku)
  S.liftExpr @(F (Maybe Int)) cheapest (xs, ys)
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
SMC.do
  y <- thunk (liftExpr @(G b) (plain f) x)
  liftExpr @(G c) (plain g) y
```

Here `thunk` turns `f` into `index f`, and the positive bind substitutes
that value into `g`. The resulting arrow is `lmap (index f) g`, exactly
the composition in [`Coinduced p`](src/Proarrow/Profunctor/Instance/Induced.hs).
In the related interpretation `ViaFree (Reader (OP Bool))`, both steps can read the same
Boolean environment. See the [Reader example](test/Examples/Cbpv.hs).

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

invoice :: Plan Int (Int, Int)
invoice = S.proc @(F Int) @(F Int :** F Int) \amount -> S.do
  net <- Plan ["discount"] (\x -> x - 10) S.-< amount
  tax <- Plan ["tax"] (\x -> x `div` 5) S.-< net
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
computation. In SMC we can ask more specific questions.

* Can we combine arrows side by side? In `proc`, `(**)` sequences
  computations left to right using strength. Other CBPV interpretations
  use the tensor supplied by `MonoidalProfunctor`.
* Can a continuation keep other inputs in scope? The open computation
  bind uses `Strong Tensor (Induced p)` alongside corepresentability.
  In `invoice`, this keeps `net` available after computing `tax`.
* Can we choose the next arrow at run time? The steps of `invoice` are
  fixed even though the second step consumes the first result.
  Haskell’s `ArrowApply` adds dynamic application. For an arrow `arr`
  with `ArrowApply`, Proarrow can represent `Arr arr a b` by
  `a -> arr () b`. This is the extra step that lets an arrow itself
  be supplied as a value and applied at run time.

Logical negation is a further choice. For a model `p`, the
[chirality interface](src/Proarrow/Category/Monoidal/Chirality.hs) acts on
`Restricted p`, the commands between plain objects. The shifts `Up` and
`Dn` still use the original model. This lets `CoNeg (Neg a)` cancel even
when `Dn (Up a)` carries effects.

In the [two-reader example](test/Examples/Duploid/Chirality.hs), a command
observes one Boolean environment at each endpoint. Turning the command
exchanges its two arguments while each reader stays at its own endpoint.
Applying an abstracted command allows the argument to read the value-side
environment before the command runs.

## How do `toSMC` and `proc` choose an interpretation?

`toSMC @a @b` checks the body against the positive formula `b` and produces
a base arrow `V a ~> V b`. It uses `Plain Pole`. Ordinary diagrams only need
the structure they use. For example, swapping two wires needs symmetry.

```haskell
swapT = toSMC @(F a :** F b) @(F b :** F a) \(a, b) -> (b, a)
```

Use `toSMC1` for embedded endpoints. If the result object is known
but its formula is ambiguous, `@(F _)` picks the embedded formula.
The [hom example](test/Examples/Duploid/Contexts.hs) carries a free
input across two computations in an arbitrary symmetric monoidal category.

The same runner supports compact-closed operations such as `create`.
More generally, `runExpr1 @p` abbreviates
`runExpr @p @(F _) @(F _)` for a value morphism. Applying a base arrow to
a wire with `(-<)` gives a positive `Expr @(Plain Pole)` term. For a closed wire write `f -< unit`.
The form `f -< ()` produces a Kleisli computation.

`proc @a @b` runs `runExpr @(ViaForget p)` and unwraps the resulting
arrow of `p`. Both endpoints are positive. The body can return a value,
which gets an implicit `give`, or any computation whose result object
is `V b`. In the reader example above the output
is the object of a dialogue computation. Writing `Up` in the Kleisli
interpretation would instead describe a reader action.

Inside `proc`, `f -< x` expects an arrow of the chosen promonad. For a base
arrow `f`, write `liftExpr @(F _) f x` to obtain a value. To embed the arrow as
an action, write `arr f -< x` using `arr` from `Proarrow.Core`.

`procId` runs `proc` at `Id` and unwraps the resulting base arrow. This lets
`rec` and `loop` trace a computation using the trace of the base category.
In `procId`, `f -< x` treats an ordinary morphism as a computation. In
`toSMC` the same application produces a value.

A helper on embedded inputs can be polymorphic in the interpretation
by taking a `Expr @(Values p) d g (F a)`. Both `proc` and `runExpr @(Plain Pole)` can use it.
For example, the same suspended reader can be run in either interface.

```haskell
resumeProc :: ReadBit (Bool -> Bool) Bool
resumeProc = S.proc @(S.Thunk Bit) @Bit S.force
```

## Consumers and commands

The two common forms of suspended computation are

```haskell
type Thunk a    = Dn (Up a)
type Receiver a = Dn (Neg a)
```

Forcing a `Thunk a` gives a computation that produces an `a`. Forcing
a `Receiver a` gives a consumer that accepts an `a`. The [broker](test/Examples/Sessions.hs)
binds both in one pattern at `Thunk Buy :** Receiver Buy`.

With `Chirality (Restricted p)`, a consumer binds a value and runs a command. For
example, this consumer takes a pair containing a value and a stored
consumer, then sends the value to it.

```haskell
cont @(a :** Receiver a) \(x, k) -> cut (force k) x
```

The body is a command of type `Expr d g Bottom`. It carries the same arrow
as a sequent with no outputs. A consumer `k` has type `Expr d g (Neg a)`.
Chirality lets us expose its argument as a focused input in
`In p d g '[] a`, keeping the captured inputs `g`.
Write `cut k x` to supply that argument. To pass the consumer in a pair, store it with
`thunk` first. The resulting value has formula `Receiver a`.

A continuation can also be a value at `CoNeg b`. This lets an inner
consumer capture it. Write `doubleNegC (cont @(CoNeg b) body)` to bind
that value and `cutN m k` to supply it to a computation. See the
[relay example](test/Examples/Duploid/Dialogue.hs).
At `Pole`, `CoNeg (Up a)` and
`Receiver a` denote the same object. Their formulas record how to use them.

For a stack `k`, write `f -< x |> k` or `k <| f -< x`. Arrow application
binds more tightly than both operators. These expressions compose the
same arrows in the same order. For a stored dialogue consumer, use
`cut (force toBuyer) (annotate -< receipt)` as in the broker example.

## What changes with the interpretation?

A wire has type `Expr d g (a :: POS k)`. The kind `POS k` fixes the
interpretation to `Plain Pole`. For a negative formula `b`, use
`Expr @(Plain Pole) d g b` for the computation. Store it explicitly with
`thunk` at `Dn b`. To apply a pure arrow to the stored computation,
write `liftExpr @result f (thunk t)`. Use `force` to resume it.

A generic `Expr @p` helper can leave the interpretation open. For instance, `Thunk (F Bool)` denotes `Bool`
under the identity interpretation and `Bool -> (Bool, Bool)` under Boolean
state. Use `value` to move a wire at `F` to another interpretation when
the interpreted contexts agree.

Ordinary `proc` and CBPV use `thenOpen` to sequence computations.
The continuation receives the result on the right and the captured inputs
on the left.
For `proc`, `Strong Tensor p` supplies the strength of `Induced (KleisliForget p)`.
A strong promonad can sequence computations even when it has no tensor
of computations. Base morphisms carry the other variables by tensoring
with their identity.

For example, [`wireTrace`](test/Examples/Cbpv.hs) uses `Induced BitState`.

```haskell
wireTrace = SMC.proc @Bit @(Bit :** Bit :** Bit :** Bit) \input -> SMC.do
  old <- inducedBit flipBit -< ()
  new <- inducedBit readBit -< ()
  (input, old, old, new)
```

The flip runs once. The read observes the updated bit and the input
survives both binds. The test compares this with the direct state
adjunction and its Kleisli interpretation for every input and state.

### Two computations or one computation returning a pair?

For terms of the same polarity, `(x, y)` denotes `x ** y`. Both preserve
the two formulas and use the same tensor. For [Boolean state](test/Examples/Cbpv.hs),
compare the two ways to flip a bit twice, starting with `False`.

| Program body | Formula | Result |
| --- | --- | --- |
| `flipBit ** flipBit` | `Up Bit :** Up Bit` | `((True, False), (True, False))` |
| `SMC.do { x <- flipBit; y <- flipBit; (x, y) }` | `Up (Bit :** Bit)` | `(False, (False, True))` |

The tensor of `BitState` supplies the same initial state to both flips.
Each returns its own final state and the old bit. With binds, the second
flip receives the first flip's final state.

For `ViaForget p`, both formulas denote the same object
because `C (Up a)` reduces to `V a`. A Kleisli bind can therefore
unpack a tensor of `Up` terms as one returned tuple. SMC uses `premon`
to run the left computation first. In the [Writer example](test/Examples/Duploid/Transform.hs)
the log is `["left", "right"]` even after swapping the results.

```haskell
pairAction :: Expr @(ViaForget (Writer [String])) d '[] (Up Bit :** Up I :** Up Bit)
pairAction = toExpr (tick "left" False -< (), give (), tick "right" True -< ())

swapAction :: Writer [String] () (Bool, Bool)
swapAction = proc @I @(F (Bool, Bool)) \() -> SMC.do
  (x, (), y) <- pairAction
  (y, x)
```

[The reader example](test/Examples/Duploid/Contexts.hs)
expresses the same operation with `proc` and with `Expr @(ViaForget p)`.
With `S.runExpr @(S.ViaForget ReadBit)`, the result formula determines the arrow.

```haskell
swapBits :: (Bool, Bool) -> (Bool, Bool)
swapBits = unId $ S.runExpr @(S.ViaForget ReadBit) @(Bit :** Bit) \(x, y) -> (y, x)

resume :: S.Restricted (S.ViaForget ReadBit) (Bool -> Bool) Bool
resume = S.runExpr @(S.ViaForget ReadBit) @(S.Thunk Bit) S.force
```

A tuple of values builds a tensor. Returning `(y, x)` swaps the values and
`give (y, x)` returns the swap as a computation. On the right of `<-`,
SMC converts the whole tuple with `toExpr` before binding it. Both
`(c, x)` and `(x, c)` interpret a pure constant `c` in the semantics of `x`.
A bare bind `x <- c` uses the Kleisli interpretation of `c`. For a standalone
constant, write `x <- c -< unit` in `toSMC` or `x <- Id c` in `procId`.

A tuple cannot mix values and computations. Bind a computation before
pairing its result with a value. For example, the [audio echo](tools/smc-audio/SmcAudio.hs)
feeds the delayed output back into the mixer.

```haskell
rec output <- SMC.do
      wet <- delay -< output
      mix -< (input, wet)
```

Feedback works in `runExpr` too. At `Values q`, a computation from `a` returning
`b` stores an arrow of `Induced q`. The feedback wire lives in the value
category. `loop` uses `Costrong Tensor (Induced q)` to close it. A `rec`
block also uses `Strong Tensor (Induced q)` to pass the remaining outputs
to the continuation alongside any captured inputs. For `ViaForget p`,
both operations come from `p`. For `Plain (->)`, they give ordinary lazy
feedback, as in the [feedback tests](test/Props/SMC.hs).

Use `f -< x` when the result object is inferred. For example, the
[broker](test/Examples/Sessions.hs) writes

```haskell
receipt <- sell -< (name, credit)
```

`f -< x` abbreviates `lift @(F _) f x`. To specify the result, write
`lift @(F Receipt) sell (name, credit)`. This selects `Receipt` even though
the target of `sell` is `p %% Receipt`.

The input and result of `lift` share a model. When the input consists
only of constants, the surrounding expression may leave the model
ambiguous. For example, `lift @(F Function :: POS (INT Net)) openPackage identityPackage`
selects the dialogue model in [InteractionCombinators](test/Examples/InteractionCombinators.hs).
The empty input `f -< ()` selects the Kleisli model of `f`.

In `liftExpr @b f x`, the input and result formulas determine how to read
`f`. A value can feed a value morphism or a profunctor arrow. A computation
can feed a computation morphism. Given the same arrow from `a` to `b`,
`liftCoexpr @a f k` takes a coexpression expecting `b` and makes it expect
`a`. Both lifts take the new formula first. Use `contraLiftAs` to act on a
consumer or covalue through negation. See [Applying one arrow](SMC-API.md#applying-one-arrow).

Because `(**)` need not determine its factors, [traceT](src/Proarrow/Tools/SMC/Examples.hs)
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

[Public API inventory and design decisions](SMC-API.md)
