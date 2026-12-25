# What each SMC name is for

[Overview](SMC.md) · [Public module](src/Proarrow/Tools/SMC.hs) · [Examples](src/Proarrow/Tools/SMC/Examples.hs)

This is a design inventory. **Core** means a choice the semantics must make.
**Derived** means a spelling, specialisation or construction in terms of other
operations. **Evidence** means a constraint or index GHC uses to infer or
check the program. **Syntax** means support for Haskell notation. A derived
operation may still be the best public entry point.

For the connection to Haskell arrows and the two directions of an adjunction,
see [What can a program do with just one shift?](SMC.md#what-can-a-program-do-with-just-one-shift).

## Formulas and interpretations

[Syntax.hs](src/Proarrow/Tools/SMC/Internal/Syntax.hs)

| Names | Role | What they express |
| --- | --- | --- |
| `Model c v` | Core | The kind `KLEISLI c +-> KLEISLI v`. The kinds of the two promonads determine the plain objects used in formulas and contexts. |
| `OpModel p` | Derived | Exchange the endpoint promonads and reverse arrows and tensor order on both sides. Positive and negative cuts exchange roles. |
| `Plain q` | Core | Present a command of `q` with ordinary value and stack categories, each represented by `KLEISLI Id`. |
| `Restricted`, `plain`, `unPlain` | Derived | A command on plain objects. Embed and recover ordinary commands at `Plain p`. |
| `SIDE`, `P`, `N`, `SYN` | Core | Formulas indexed by the interpreting profunctor and polarity, as in `SYN p P` and `SYN p N`. |
| `Atom` | Core | Embed a plain object of the category selected by the formula's polarity. |
| `F`, `G` | Derived | Fix the polarity of `Atom` to positive or negative, respectively. |
| `Flip` | Core | Exchange `P` and `N`. |
| `Shift` | Core | Change polarity using the model's corepresenting or representing object. |
| `Up`, `Dn` | Derived | Shift a value into a computation or store a computation as a value. |
| `Thunk` | Derived | `Thunk a = Dn (Up a)` stores a computation returning a value of formula `a`. |
| `Receiver` | Derived | `Receiver a = Dn (Neg a)` stores a consumer of a value of formula `a`. |
| `I`, `:**`, `:->`, `:->>`, `:<-`, `:<<-` | Core | Tensor unit, tensor, internal hom and coexponential on the selected side. |
| `Zero`, `:\|\|`, `Top`, `:&&` | Core | Initial object, coproduct, terminal object and product on that side. In an opposite category the universal properties reverse. |
| `Negate` | Core | Change polarity using the contravariant equivalence supplied by `Chirality`. |
| `Neg`, `CoNeg` | Derived | Negate a positive or negative formula, respectively. At `Plain Pole` these just change sides. |
| `Interp`, `V`, `C` | Core | `Interp` interprets a formula in the category selected by its polarity. `V` and `C` specialise it to positive and negative formulas. |
| `POS`, `NEG` | Derived | Specialise both sides to the same category with `Plain Id`. |
| `DialogueForm k s` | Derived | Use `Plain Pole` with values in `k` and stacks in `OPPOSITE k`. |
| `Bottom`, `:##` | Derived | The negative tensor unit and negative tensor, also called par. |
| `KnownObj` | Evidence | Derive `Ob (V a)` for a positive formula or `Ob (C b)` for a negative one. |

### Changing endpoints

For a model `q :: Model cc vv` and an ordinary profunctor `p`, the
Kleisli adjunctions give two operations on profunctors.

```haskell
Restricted q   ≅ KleisliForget vv :.: q :.: KleisliFree cc
Extend vv cc p = KleisliFree vv :.: p :.: KleisliForget cc
```

With `Promonad vv` and `Promonad cc`, the adjunction is
`Adjunction (Star Restricted)` in the categories of profunctors.

```haskell
Star Restricted %  q = Restricted q
Star Restricted %% p = Extend vv cc p
```

Given a natural transformation `p :~> Restricted q`,
`rightAdjunct @(Star Restricted)` takes it wrapped in `Prof` and
returns a transformation `Extend vv cc p :~> q` by absorbing both
Kleisli arrows into the result. Its inverse, `leftAdjunct`, evaluates
the transformation at identity arrows on both sides.

At base objects, the payload of `Extend vv cc p` is an arrow of
`vv :.: p :.: cc`. Co-Yoneda eliminates each `Id` factor. When both
endpoints use `Id`, this adjunction is an equivalence. In each of the
following models two factors are `Id`, so a single arrow suffices.

| Model | Equivalent extension |
| --- | --- |
| `Plain p` | `Extend Id Id p` |
| `ViaForget q` | `Extend Id q Id` |
| `ViaFree q` | `Extend q Id Id` |

These are isomorphisms. Keeping the three types distinct lets GHC
select their cut and strength instances even when all three arguments
of `Extend` are `Id`.

For a promonad `q`, the hom of its Kleisli category has both endpoints
effectful. The counit `KleisliFree q :.: KleisliForget q :~> Kleisli`
composes two arrows of `q` and need not be invertible.

## Arrows, terms and computations

[Sequent.hs](src/Proarrow/Tools/SMC/Internal/Sequent.hs) · [Term.hs](src/Proarrow/Tools/SMC/Internal/Term.hs) · [Pattern.hs](src/Proarrow/Tools/SMC/Internal/Pattern.hs)

### Which lift should I use?

Fix an ordinary profunctor `p :: c +-> v` and use `Plain p`. Let `a, b` be positive formulas and `m, n` negative
formulas. Write `A = V a`, `B = V b`, `M = C m` and `N = C n`.
In a value context `Γ`, a term of formula `a` denotes `Γ ~> A` and a term
of formula `m` denotes `p Γ M` under `unPlain`. We keep the context fixed below.

#### Applying one arrow

The forward column uses ordinary composition and the two actions of
`p`. The last column shows what happens to the opposite end of the
same interaction when the interpretation also has chirality.

| Arrow `f` | Forward on terms | Backward on consumers or covalues |
| --- | --- | --- |
| `A ~> B` | `a → b` | `Neg b → Neg a` |
| `p A N` | `a → n` | `CoNeg n → Neg a` |
| `M ~> N` | `m → n` | `CoNeg n → CoNeg m` |

There is no general fourth action `m → a` for a bare profunctor.
For instance, `thunk` needs representability and produces the specific
positive formula `Dn m`.

For an arrow from `a` to `b`, `liftExpr @b f x` changes the output of an
expression from `a` to `b`. Dually, `liftCoexpr @a f k` changes the input
of a coexpression from `b` to `a`. Both compose directly, without negation.
Omit the new formula when the surrounding term determines it.

On the value side both lifts accept an arrow of `vv` directly or
embed a base map with `arr`. The same holds for `cc` on the stack side.
A lift across polarities takes a command of `Restricted p` directly.
Only the endpoint used for same-side composition or embedding needs
to be a promonad.

| Arrow | Expression | Coexpression | Negated expression |
| --- | --- | --- | --- |
| `A ~> B` | `liftExpr @b f x` | `liftCoexpr @a f k` | `contraLiftAs @(Neg a) f k` |
| `p A N` | `liftExpr @n (plain f) x` | `liftCoexpr @a (plain f) k` | `contraLiftAs @(Neg a) (plain f) k` |
| `M ~> N` | `liftExpr @n f t` | `liftCoexpr @m f k` | `contraLiftAs @(CoNeg m) f k` |

A command from positive `a` to negative `b` also has two shifted presentations.
Here `cc` and `vv` are the arrows of the computation and value categories.

| Arrow | Application | Requires |
| --- | --- | --- |
| `cc (C (Up a)) (C b)` | `liftUp @b f x` | `Corepresentable p` |
| `vv (V a) (V (Dn b))` | `liftDn @a f k` | `Representable p` |

For `ViaForget q`, the first arrow reduces to `q (V a) (C b)`.
For `ViaFree q`, the second reduces to the same shape. In that case
`k >- f` accepts `f :: q x (C b)` and expects `Dn (G x)` as its new input.

The negated expressions use corepresentable negation, [`turn`](src/Proarrow/Category/Monoidal/Chirality.hs)
under chirality, and representable negation, respectively.
For a value map, `contraLiftAs` reverses the map and then uses `arr`
in the stack promonad `cc`. Dually, a stack map is reversed before
lifting into the value promonad `vv`. A command passes directly through
`turn`. None of these cases requires reversing endpoint effects.
The input distinguishes a consumer `Neg b` from a covalue `CoNeg n`.

Use `@(G _)` to embed the target object when no other formula is needed.
Use `@(Up a)` to keep the result available for a computation bind.
See [Jermaine](test/Examples/Duploid/Jermaine.hs) for both directions
and [Chirality](test/Examples/Duploid/Chirality.hs) for all six cases.

#### Shifts and negation

The same arrows can also act under a shift. A value arrow induces
`Up a → Up b` via `corepMap @p`. A computation arrow induces
`Dn m → Dn n` via `repMap @p`. For `f :: p A N`, `index f` gives
`A ~> V (Dn n)` and `coindex f` gives `C (Up a) ~> N` when the
corresponding representation exists.

The negation profunctor is a separate source of arrows. For
`h :: Negation p A (OP N)`, `index h` gives `A ~> V (CoNeg n)`
and `unOp (coindex h)` gives `N ~> C (Neg a)`. These use the value
and computation rows above after conversion.

For a general model `m`, negation uses `Negation (Restricted m)`. At
`m = Plain p` this reduces to `Negation p`. Keep using `m` itself for
shifts. Restricting before shifting can introduce an extra endpoint effect.

#### Special cases and notation

* `liftExpr` accepts a single term, a tuple of terms of the same polarity or a value constant.
* `assemble` embeds `Unit ~> A` as a value of formula `F A` with no inputs.
  Dually it embeds `B ~> Unit` as a stack of formula `G B` with no outputs.
  A constant can also fill one position in a tuple on either side.
* `operation (plain f)` embeds `f :: p Unit N` at the chosen formula `n`.

For pure arrows, `f -$ t` abbreviates `liftExpr @(F _) f t` and
`k $- f` abbreviates `liftCoexpr @(G _) f k`.

For shifted arrows, `f -< t` abbreviates `lift @(F _) f t`.
Given an input of formula `a`, `lift @b` takes an arrow
`cc (C (Up a)) (C (Up b))` and uses `liftUp @(Up b)`. Dually, given
a stack of formula `b`, `k >- f` takes an arrow
`vv (V (Dn (G a))) (V (Dn b))` and uses `liftDn @(Dn (G a))`.
Both accept base arrows via `arr`. If the shift hides the underlying
object, specify the formula with `lift`, `liftUp` or `liftDn`.

For a command `f :: p (V a) (p %% V b)` in `Plain p`, use
`liftExpr @(Up b) (plain f) t` to specify the shifted result.

In `OpModel p`, the stack arrow case lets `Rev (Op f) -< opStack k` express
the rotation of `k >- f`. The [duality tests](test/Props/SMC/Dual.hs)
give the derivation. The direct `>-` implementation needs fewer constraints
because it can leave the output context in place.

### Operation inventory

| Names | Role | What they express |
| --- | --- | --- |
| `Term` | Derived | A positive expression in `Plain Id`, used by `toSMC`. |
| `Expr` | Core | Retain the context and result formulas under a chosen interpretation. A negative result at `G b` stores `Restricted p (Env g) b`. |
| `Coexpr` | Core | One input and a computation context of outputs. A positive input gives a command. A negative input gives a stack. |
| `toSMC`, `toSMC1` | Derived | Compile a positive input and result at `Plain Id` directly to a base arrow. `toSMC1` embeds both endpoints with `F`. |
| `toPole`, `toPole1` | Derived | The corresponding runners at `Plain Pole` for dialogue programs. |
| `runExpr1` | Derived | Compile a value morphism with both endpoints embedded by `F`. |
| `runExpr` | Derived | Compile a positive input pattern. A positive body gives a value morphism and a negative body gives an arrow of `Restricted p`. |
| `runCoexpr` | Derived | Bind a negative output pattern. A positive input gives a command of `Restricted p` and a negative input gives a stack arrow. |
| `procId` | Derived | Run `proc` at `Id` and unwrap the base arrow. Use this for feedback in a traced category. |
| `proc` | Derived | Compile with `runExpr @(ViaForget p)`, insert `give` for a value result and unwrap the arrow of `p`. |
| `-$`, `$-` | Derived | Apply a pure value or stack arrow. Use `f -$ unit` for a closed wire. |
| `-<`, `returnA` | Derived | Apply a stack arrow between shifted values. Use `x <- f` for a closed action in `cc`, or `x <- f -< ()` to embed a base arrow. `returnA` is identity. |
| `recast` | Evidence | Change depth or formula when the interpreted wire agrees. Keeps variable ids and the arrow. |
| `unit`, `**` | Core | Introduce the wire unit or tensor two terms of the same polarity. The result is always `a :** b`. A Kleisli bind can unpack a tensor of returned values. |
| `TensorTerms` | Evidence | Merge contexts. Pair values by tensor, Kleisli computations left to right by strength, and other computations by the profunctor tensor. |
| `##` | Derived | Combine two covalues as the covalue of par. |
| `value`, `operation` | Derived | Bring an embedded pure term or a closed primitive computation into the polarised syntax. |
| `lift` | Derived | Specify the positive result formula, e.g. `lift @(F b :** F c) f x`. The shorthand `f -< x` uses `lift @(F _)`. |
| `liftExpr` | Core | Apply a value morphism, profunctor arrow or computation morphism according to the input and result formulas. |
| `liftCoexpr` | Core | Precompose a coexpression with any of the same three kinds of arrows. |
| `liftUp`, `liftDn` | Derived | Convert a shifted arrow into a command and apply it to an expression or coexpression. |
| `>-` | Derived | `k >- f` abbreviates `liftDn @(Dn (G _)) f k`. |
| `contraLiftAs` | Derived | Reverse the arrow and compose it with a consumer or covalue using `compose`. |
| `give`, `thunk`, `force` | Core | Return a value through corepresentability. Store and resume computations through representability. |
| `ToExpr`, `Assemble`, `assemble` | Evidence | Assemble a tuple of expressions, coexpressions or open commands using `(**)`. The side selects the unit for `()` and the direction of constant arrows. If ambiguous, use `assemble @_ @P` for values or `assemble @_ @N` for stacks. |
| `unitV` | Derived | The tensor unit as a positive term. |
| `runClosed` | Derived | Interpret a closed computation as a morphism from the tensor unit when `Restricted p` is representable. In Hask, supply `()` to obtain the result. |
| `Judgement p d x y` | Core | An arrow between two interfaces at depth `d`. Each interface is `Open g` or `Focused a g`. A `Single a` is a focus with no remaining ports. |
| `Sequent p d g delta` | Core | Both interfaces are open. Pair commands with `(**)` to combine both contexts. |
| `OpSyn`, `withOpSyn` | Derived | Rotate one formula into the opposite polarity of `OpModel p`. |
| `opSequent`, `Mirrored` | Derived | Turn an open command around, retaining port ids and applying `OpSyn` to each formula. |
| `Out p d g delta b`, `In p d g delta a` | Core | A command with a focused output or input alongside the named ports `g` and `delta`. |
| `mu` | Core | Bind a stack pattern and focus the corresponding output. The body can use other inputs and outputs. |
| `\|>`, `<\|` | Derived | Connect an expression and a coexpression at a shared formula. Write `m \|> k` or `k <\| m` to send a computation to a stack. Both sides accept tuples. |
| `output`, `input` | Derived | Bind the returned value at a focused `Up a` output or the stack at a focused `Dn b` input in `SMC.do`. |
| `produce @a`, `consume @b` | Derived | Introduce a fresh `Up a` output or `Dn b` input in `SMC.do` and bind the returned value or stack. |
| `receive` | Derived | Feed a suspended computation to a stack or tuple of stacks. The resulting `Coexpr d delta (Dn b)` focuses on the suspension and keeps the stack’s outputs. |
| `Monadic` | Derived | `Monadic d g a` abbreviates `Expr d g (Up a)`. Bind it to get a value of formula `a`. |
| `TermP` | Derived | A `Monadic` interpreted by `ViaForget p`. Use `proc` to compile the body to a promonad arrow. |

## Contexts and sequencing

[Context.hs](src/Proarrow/Tools/SMC/Internal/Context.hs) · [Do.hs](src/Proarrow/Tools/SMC/Internal/Do.hs)

| Names | Role | What they express |
| --- | --- | --- |
| `Context`, `Local` | Evidence | Free positive variables in descending id order and a singleton context. |
| `Reindex` | Derived | Carry a positive context to a model with the same value category. Each port keeps its id and replaces its formula `a` with `F (V a)`. |
| `Env` | Derived | Tensor ports with the newest input last and newest output first. |
| `KnownCtx` | Evidence | Recover the head and tail of a nonempty context, its tensor, and the equality relating that tensor to the rotated one. |
| `Union` | Core | Compute the joint context by variable id. |
| `Merge`, `Thin`, `BindVar` | Core | Supply two inputs from one context, adapt a branch to its surrounding ports, or bind a fresh port. `Thin` uses `BindVar` at each port. |
| `Next` | Evidence | Compute the next free id after a pattern. Units and tuple constructors allocate no ids. |
| `Match` | Evidence | Obtain the bound variables and a pure arrow supplying the body’s inputs. To run a suspended computation and bind its result, write `x <- force m`. |
| `Bind`, `>>=` | Core | Substitute values or sequence computations. In `ViaForget`, `<-` can bind `G a` as a value at `F a`. Dually, in `ViaFree` it can bind `F a` as a stack at `G a`. Both preserve tensor patterns. A positive continuation result gets an implicit `give` after a computation bind. On coexpressions, bind an ordinary stack or bind a command at `Dn b` to a stack pattern at `b`. The latter inserts `receive` for a stack or tuple of stacks. |
| `>>` | Syntax | Sequence a statement, closing commands or consuming ignored results as appropriate. |
| `return`, `mfix`, `fail` | Syntax | GHC's recursive-do translation collects variables and exposes feedback. `fail` is an error fallback for failed patterns. Use `give` to explicitly turn a value into a computation. |
| `thenClosed`, `thenOpen` | Derived | Sequence by corepresentability alone or carry captured inputs on the left using `Strong Tensor (Restricted (Induced p))`. Positive cut supplies this strength at an empty cocontext. |

## Optional structure

[Closed](src/Proarrow/Tools/SMC/Internal/Closed.hs) · [Dialogue](src/Proarrow/Tools/SMC/Internal/Dialogue.hs) · [Additive](src/Proarrow/Tools/SMC/Internal/Additive.hs) · [Frobenius](src/Proarrow/Tools/SMC/Internal/Frobenius.hs)

| Names | Role | What they express |
| --- | --- | --- |
| `lam` | Core | Curry a value pattern in `runExpr`, `proc` or `toSMC` with `RightClosed v`, `Promonad vv` and `Representable vv`. |
| `!`, `Apply` | Core and evidence | Apply a function to a value. An explicit `:->` determines the result formula. An embedded function takes it from context. |
| `dup`, `drop` | Core | Explicit comultiplication and counit on a value. |
| `append`, `empty` | Core | Precompose a stack with ordered multiplication or the unit of a monoid. |
| `loop`, `coLoop` | Core | Bind a feedback input on an expression or a feedback output on a coexpression. |
| `cont`, `cut` | Core | Bind the input of a command and supply a value to the resulting consumer. |
| `cutN`, `(##)` | Derived | Supply a first-class covalue with `cutN m k`. Pair two covalues with `(##)` to form the covalue of par. |
| `mix`, `unmix`, `annihilate` | Derived | Use IsoMix to convert commands to unit results and back, or consume a dual pair. |
| `classical`, `create` | Core | Eliminate double negation under star-autonomy or create a dual pair under compact closure. |
| `inl`, `inr`, `caseOf`, `absurd` | Core | Inject into a coproduct or eliminate an initial input at either polarity. `caseOf` runs the scrutinee once before the selected branch and uses representability to copair the branches. |
| `Sum`, `ifThenElse` | Evidence and syntax | Recognise explicit and embedded sums and provide rebindable conditional syntax. |
| `with`, `exl`, `exr`, `absorb` | Core | Use corepresentability to form a product at either polarity. Project or discard a result of either polarity while preserving its effects. |
| `copair` | Core | Use representability to accept a coproduct at either polarity. Only the selected coexpression runs. |
| `sumOver`, `delta`, `*^`, `^*` | Derived | Bind a Frobenius index in the value category, compare indices via the cap and multiply by a scalar on either side. |

## Which operations work on both sides?

Here **dual** means turning a sequent around. Inputs become outputs,
expressions become coexpressions, and the order of tensor factors reverses.
The [dual model tests](test/Props/SMC/Dual.hs) exercise `OpModel`, which
uses `Rev (Op ...)` at both endpoints. A port keeps its id. The newest input on
the right becomes the newest output on the left. This operation is separate
from logical negation within a model.

Opposition exchanges closure and coclosure. Reversing the tensor exchanges
left and right. Neither step needs symmetry.

In this table `q` is the endpoint promonad, `vv` for positive formulas and
`cc` for negative ones. The middle columns use interpreted objects.

| Formula | Interpretation | Required structure | Rotation |
| --- | --- | --- | --- |
| `a :-> b` | `a ~~> (q % b)` | `RightClosed`, `Representable q` | `OpSyn b :<<- OpSyn a` |
| `a :->> b` | `a ~>> (q % b)` | `LeftClosed`, `Representable q` | `OpSyn b :<- OpSyn a` |
| `a :<- b` | `(q %% a) <~~ b` | `RightCoclosed`, `Corepresentable q` | `OpSyn b :->> OpSyn a` |
| `a :<<- b` | `(q %% a) <<~ b` | `LeftCoclosed`, `Corepresentable q` | `OpSyn b :-> OpSyn a` |

For either polarity, `withOpSyn @p @a` supplies `KnownObj (OpSyn a)` from
`KnownObj a`. This works for abstract formulas too. For example, rotating
a coproduct and projecting its first branch only needs evidence for the
original branches. `unmerge` uses the same `Mirrored` context as `opSequent`.

For shifts, `KnownObj` requires both endpoint promonads. For negation,
it requires an adjoint equivalence because the rotated model uses the
inverse equivalence.

[Rotation](src/Proarrow/Tools/SMC/Internal/Model.hs) also transports
`Chirality (Restricted p)` to `Chirality (Restricted (OpModel p))` when
`p` is an adjunction between the Kleisli categories, `cc` is corepresentable
and `vv` is representable. The rotated model uses the inverse negation
equivalence. Its `move` is the original model's `moveOutput`, which takes
the first output to the last input. Its `restore` uses `restoreOutput`.
An induced arrow in the rotated model is a coinduced arrow going the
other way in the original, so carrying a port on the left becomes carrying
one on the right.

### Which definitions can we share?

The table includes internal functions that explain how the public ones
work. Only `mu` is publicly exported from the binder pair. “Rotate” describes a derivation in the opposite model. It does
not imply that the original model supports both operations.

| Operations | How much can be shared? |
| --- | --- |
| `runExpr` ↔ `runCoexpr` | Both assemble the body and abstract a pattern at depth zero. They already use the same `Assemble` and `Match`. Rotating the entire Haskell callback would also require translating its tuple pattern. |
| `muTilde` (internal) ↔ `mu` | The test derives input abstraction from output abstraction with a captured input. The direct implementations share `patternWiring` and use opposite unitors when the residual context is empty. |
| `output` ↔ `input` | Both are `Selected`. They mark different foci for `(>>=)`. |
| `produce` ↔ `consume` | Already derived as `output (mu body)` and `input (muTilde body)` at the corresponding shifts. |
| `cutPositive` ↔ `cutNegative` (internal) | Both use `connect`. Rotating the model exchanges the two cuts and reverses the arguments. Requiring both cuts in one model would exclude the one-sided Kleisli examples. |
| `var` ↔ `covar` (internal) | The positive and negative cut identities exchange under rotation. Both definitions use the identity at `Restricted p`. |
| `give` ↔ `receive` | At arrow level, `lmap f corepUniv` turns into `rmap k repUniv` under `Op`. Deriving `receive` through `OpModel` adds endpoint promonad constraints. Both use `Assemble` for tuples. |
| `-$` ↔ `$-` | Apply a base arrow to a value or a stack with `liftExpr` or `liftCoexpr`. |
| `-<` ↔ `>-` | Both use `AsArrow` to accept endpoint arrows directly and embed base arrows with `arr` before applying `liftUp` or `liftDn`. |
| `liftUp` ↔ `liftDn` | Cotabulate a stack arrow or tabulate a value arrow. The assembled argument supplies object evidence for the shift. |
| `liftExpr` ↔ `liftCoexpr` | Both use `AsArrow` to embed base maps when needed, then `IsArrow` to inject the native morphism into the collage for composition. |
| `dup` ↔ `append`, `drop` ↔ `empty` | Both derivations typecheck through a rotated expression. The existing `rmap` and `lmap` definitions are shorter. The algebraic duality already lives in `Comonoid (OP m)` for a monoid `m`. |
| `with` ↔ `copair` | Both use `Thin`. Their branch operations share an implementation through `Op`. The test compares the direct implementation with rotated `with`. |
| `(**)` | One implementation for expressions, coexpressions and open commands. `Inputs` and `Outputs` choose the wiring. Exchanging two effectful arguments is a separate question governed by `premon`. |
| `plug` (internal) | One collage composition handles both ends. Rotation reverses composition. The two public infix spellings differ only in argument order. |
| `snoc` ↔ `uncons`, `unsnoc` ↔ `cons` (internal) | Reversal exchanges the tensor ends and `Op` reverses the map. Each already uses just a unitor or identity. |
| `merge` ↔ `unmerge` (internal) | `unmerge` calls `merge` on the two mirrored contexts in reverse order. `KnownCtx` relates their tensors. Shared outputs combine by the same rule that copies shared inputs in the opposite model. |
| `thin`, `bindVar`, `bindVarBy`, `patternWiring`, `pairWiring` (internal) | Each already handles both polarities. `thin` uses `bindVar` to discard missing inputs or supply units for missing outputs. `Match` traverses the two tuple patterns in opposite orders. |
| `ctxCase`, `withCtxOb`, `ctxOb`, `withSynOb`, `synOb` (internal) | Already generic across both sides. |

### Additive branches

After `Thin` adapts each branch to the common context, `with` uses
[`pairP`](src/Proarrow/Limit/BinaryProduct.hs) and `copair` uses
[`copairP`](src/Proarrow/Colimit/BinaryCoproduct.hs). The latter is
`unOp (pairP (Op l) (Op r))`. The same operations implement products
and coproducts in Kleisli categories and duploids.

`caseOf` also uses `copairP`. It carries captured inputs to the left of
the scrutinee and distributes them over its coproduct. The experimental
[`coCase`](test/Props/SMC/Dual.hs) carries captured outputs on the right
of a product stack. It uses `pairP` and the comparison

```haskell
((a ** x) && (b ** x)) ~> ((a && b) ** x)
```

Right coclosure supplies this map via `distRClosed` in the opposite category.
Both operations use `compose`. In `caseOf` the scrutinee feeds the
branches. In `coCase` the branches feed the stack. Both require `Profunctor p` for collage composition.

### Freyd abstraction and its stack dual

A function captures the context and delays the effects of its body.
Write `x` for the tensor of the captured ports. On values, `lam` uses

```haskell
vv (x ** a) b
  ≅ x ** a ~> vv % b
  ≅ x ~> (a ~~> (vv % b))
```

The final arrow enters `vv` through `arr`. Application pairs the function
and argument using `premon`, then composes with `tabulate apply`.
An embedded `F (a ~~> b)` still uses ordinary evaluation.

The [rotation test](test/Props/SMC/Dual.hs) checks the stack dual on
a rotated Writer endpoint. The bound output is on the left, so the
corresponding operation uses left coclosure.

```haskell
cc b (a ** x)
  ≅ cc %% b ~> a ** x
  ≅ ((cc %% b) <<~ a) ~> x
```

Again the final arrow enters the endpoint through `arr`. Stack application
precomposes the paired stacks with `cotabulate coevalL`.

### Currying through a proadjunction

The [same test](test/Props/SMC/Dual.hs) checks a different question, currying within a profunctor while keeping the ordinary internal hom. Given
`Proadjunction q p`, its unit at `x` supplies `u :: p x z` and `v :: q z x`
for some hidden `z`. To curry `f :: p (x ** a) b`, strengthen `v` on the right
and use the counit to obtain an ordinary arrow `z ** a ~> b`. Curry that
arrow and postcompose `u` with it. Uncurrying uses right strength of `p`
and evaluation. Neither direction needs a representation.

For the two operations to be inverse, require the unit and counit to
commute with the right action. In particular, applying `first'` to both
halves of the unit must give the unit at `x ** a` up to the coend relation.
Applying the counit after strengthening both halves must give the original
counit tensored with the identity on `a`. These compatibility laws are
additional to the two ordinary triangle identities.

The stack version uses the left action, with the proadjunction reversed.
The examples curry `Reader` using `Writer` and cocurry `Writer` using `Reader`
in the opposite category.

### Where is the other half?

| Existing functions | What the dual would do |
| --- | --- |
| `thunk`, `force` | The [rotation test](test/Props/SMC/Dual.hs) checks `stackThunk` and `stackForce` against rotated `thunk` and `force`. They convert between `Coexpr d delta a` and `Coexpr d delta (Up a)` for positive `a`, using `coindex` and `cotabulate`. The output context stays open. |
| `exl`, `exr`, `absorb` | Precompose a stack with the left injection, right injection or initial map. The test compares rotated `exl` with `liftCoexpr @(G Int) Left route`. |
| `inl`, `inr` | Precompose a stack with a projection. The underlying projections and injections are already dual in the category library. |
| `caseOf`, `ifThenElse`, `absurd` | The private `coCase` experiment covers product stacks with captured outputs. `ifThenElse` is an alias for `caseOf`. `absurd` also carries a residual argument. |
| `thenClosed`, `thenOpen` | `thenOpen` carries captured inputs with `second'` and calls `thenClosed` on `p`. Its internal dual `beforeOpen` carries captured outputs with `first'` and calls `thenClosed` on `Op p`. |
| `runExpr1`, `runClosed`, `operation`, `value`, `recast` | Specializations for embedded objects, closed commands, primitives and value conversion. A stack runner can already specialize `runCoexpr` to `G` objects. |
| `lam`, `(!)` | The [rotation test](test/Props/SMC/Dual.hs) implements `colam` and `coapply` with the left coexponential `b :<<- a`. The bound output comes first. `lamC` and `applyC` move a port through chirality within a single model. |
| `loop` ↔ `coLoop` | `loop` traces the right wire of an induced arrow. `coLoop` traces the left wire of a coinduced arrow. They use right and left costrength respectively, with no symmetry requirement. `loop` inserts `give` for a value body and `coLoop` inserts `receive` for a stack body. |
| `mfix`, `sumOver`, `delta`, `(*^)`, `(^*)` | Recursive blocks and stack-side index operations have no dual syntax yet. Left and right scalar multiplication both operate on expressions. |
| `contraLiftAs`, `(##)`, `lamC`, `applyC`, `cont`, `cut`, `cutN`, `doubleNegV`, `doubleNegInvV`, `doubleNegC`, `doubleNegInvC` | These operate within a chosen negation structure. A rotated stack version would need a compatible negation structure for the rotated model. Both double-negation pairs act on expressions. |
| `mix`, `unmix`, `classical`, `create`, `annihilate` | These specialize to the dialogue pole. `mix` and `unmix` are inverses. The cup and cap are related by compact duality, but `annihilate` already works under the weaker IsoMix assumption. |

Both public operators come from [Term.hs](src/Proarrow/Tools/SMC/Internal/Term.hs).
`m |> k` and `k <| m` connect the same expression and coexpression.
A first-class dialogue consumer is itself an expression at `Neg a`.
Supply its input with [`cut k x`](src/Proarrow/Tools/SMC/Internal/Dialogue.hs).

The remaining front ends (`proc`, `procId`, `toSMC`, `toSMC1`, `toPole`, `toPole1`, `lift`,
`returnA`, `unit`, `(>>)`, `return` and `fail`) favour the value
side. The selected-input and selected-output instances of `(>>=)`
are the two-sided part of that notation. `plain` and `unPlain` wrap and
unwrap the same arrow.

## What could go away?

- **Choose the interpretation.** `Expr @(Plain Pole)` and `TermP p` give `Up` different meanings. [The profunctor test](test/Examples/Duploid/Transform.hs) uses `liftExpr` twice with no adjunction.
- **Keep the unit statement instance.** It puts the unit on the left of the captured context so a cap needs no extra swap. The [compact-closed rewrite test](test/Examples/HypergraphRewrite.hs) detects the difference in generated expressions even when their denotations agree.
