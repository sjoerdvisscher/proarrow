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
| `Plain`, `Values`, `Stacks` | Derived | Present both ordinary endpoints, just the value endpoint or just the stack endpoint using the identity promonad `Id`. |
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
| `POS`, `NEG` | Derived | Specialise the syntax to a category and its opposite. Use `@(Plain Pole)` when the model cannot be inferred. Ordinary embedded objects need no dialogue structure. |
| `Bottom`, `:##` | Derived | The negative tensor unit and negative tensor, also called par. |
| `KnownObj` | Evidence | Derive `Ob (V a)` for a positive formula or `Ob (C b)` for a negative one. |

## Arrows, terms and computations

[Term.hs](src/Proarrow/Tools/SMC/Internal/Term.hs) · [Pattern.hs](src/Proarrow/Tools/SMC/Internal/Pattern.hs)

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

| Arrow | Expression | Coexpression | Negated expression |
| --- | --- | --- | --- |
| `A ~> B` | `liftExpr @b f x` | `liftCoexpr @a f k` | `contraLiftAs @(Neg a) f k` |
| `p A N` | `liftExpr @n (plain f) x` | `liftCoexpr @a (plain f) k` | `contraLiftAs @(Neg a) (plain f) k` |
| `M ~> N` | `liftExpr @n f t` | `liftCoexpr @m f k` | `contraLiftAs @(CoNeg m) f k` |

The negated expressions use corepresentable negation, [`turn`](src/Proarrow/Category/Monoidal/Chirality.hs)
under chirality, and representable negation, respectively.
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
* With no inputs, `toExpr` embeds a value constant `Unit ~> A` at
  `F A`, and `operation (plain f)` embeds `f :: p Unit N` at the chosen formula `n`.

For ordinary arrow notation, `f -< t` abbreviates `lift @(F _) f t`.
Use `lift @b` to specify a structured positive result. The input and
arrow determine how SMC interprets that result.

* In `proc` and `procId`, a promonad arrow becomes a Kleisli computation
  returning `b`. This is `liftExpr @(Up b) (ViaForget f) t`.
* With a value of the applied corepresentable profunctor, an arrow
  targeting `p %% V b` gives `liftExpr @(Up b) (plain f) t`.
* With ordinary `Pole` wires, a base morphism gives a positive `b`.
  Use `unit` for a closed wire. A bare `()` selects a closed promonad action.

### Operation inventory

| Names | Role | What they express |
| --- | --- | --- |
| `Term` | Derived | A positive expression in `Plain Pole`, used by `toSMC`. |
| `Expr` | Core | Retain the context and result formulas under a chosen interpretation. A negative result at `G b` stores `Restricted p (Env g) b`. |
| `Coexpr` | Core | One input and a computation context of outputs. A positive input gives a command. A negative input gives a stack. |
| `toSMC`, `toSMC1` | Derived | Compile a positive input and result at `Plain Pole` directly to a base arrow. `toSMC1` embeds both endpoints with `F`. |
| `runExpr1` | Derived | Compile a value morphism with both endpoints embedded by `F`. |
| `runExpr` | Derived | Compile a positive input pattern. A positive body gives a value morphism and a negative body gives an arrow of `Restricted p`. |
| `runCoexpr` | Derived | Bind a negative output pattern. A positive input gives a command of `Restricted p` and a negative input gives a stack arrow. |
| `procId` | Derived | Run `proc` at `Id` and unwrap the base arrow. Use this for feedback in a traced category. |
| `proc` | Derived | Compile with `runExpr @(ViaForget p)`, insert `give` for a value result and unwrap the arrow of `p`. |
| `-<`, `returnA` | Derived | Apply a promonad or adjunction arrow to get a computation returning an embedded value. Use `f -< ()` for a closed action and `f -< unit` for a closed wire. `returnA` is identity. |
| `recast` | Evidence | Change depth or formula when the interpreted wire agrees. Keeps variable ids and the arrow. |
| `unit`, `**` | Core | Introduce the wire unit or tensor two terms of the same polarity. The result is always `a :** b`. A Kleisli bind can unpack a tensor of returned values. |
| `TensorTerms` | Evidence | Merge contexts. Pair values by tensor, Kleisli computations left to right by strength, and other computations by the profunctor tensor. |
| `##` | Derived | Combine two covalues as the covalue of par. |
| `value`, `operation` | Derived | Bring an embedded pure term or a closed primitive computation into the polarised syntax. |
| `lift` | Derived | Specify the positive result formula, e.g. `lift @(F b :** F c) f x`. The shorthand `f -< x` uses `lift @(F _)`. |
| `liftExpr` | Core | Apply a value morphism, profunctor arrow or computation morphism according to the input and result formulas. |
| `liftCoexpr` | Core | Precompose a coexpression with any of the same three kinds of arrows. |
| `contraLiftAs` | Derived | Reverse the arrow and use `liftExpr` on a consumer or covalue. |
| `give`, `thunk`, `force` | Core | Return a value through corepresentability. Store and resume computations through representability. |
| `ToExpr`, `toExpr` | Evidence | Preserve a polarised term or embed a pure constant. Tuples tensor terms of the same polarity and merge contexts. |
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
| `Context`, `Ctx`, `Local` | Evidence | Free positive variables in descending id order, the ordinary specialisation and a singleton context. |
| `Wires`, `Atoms` | Derived | Interpret a polarised context as embedded wires, or embed ordinary interpreted objects in another syntax. Neither recovers erased formula structure. |
| `Env` | Derived | Tensor ports with the newest input last and newest output first. |
| `KnownCtx` | Evidence | Recover the head and tail of a nonempty context, its tensor, and the equality relating that tensor to the rotated one. |
| `Union` | Core | Compute the joint context by variable id. |
| `Merge`, `Thin`, `BindVar` | Core | Supply two inputs from one context, adapt a branch to its surrounding ports, or bind a fresh port. `Thin` uses `BindVar` at each port. |
| `Next` | Evidence | Compute the next free id after a pattern. Units and tuple constructors allocate no ids. |
| `Match` | Evidence | Obtain the bound variables and a pure arrow supplying the body’s inputs. To run a suspended computation and bind its result, write `x <- force m`. |
| `Bind`, `>>=` | Core | Substitute values or sequence computations. In Kleisli, `<-` also accepts negative formulas such as `G a`, binding a value at `F a`. A positive continuation result gets an implicit `give` after a computation bind. |
| `>>` | Syntax | Sequence a statement, closing commands or consuming ignored results as appropriate. |
| `return`, `mfix`, `fail` | Syntax | GHC's recursive-do translation collects variables and exposes feedback. `fail` is an error fallback for failed patterns. Use `give` to explicitly turn a value into a computation. |
| `thenClosed`, `thenOpen` | Derived | Sequence by corepresentability alone or carry captured inputs on the left using `Strong Tensor (Induced p)`. |

## Optional structure

[Closed](src/Proarrow/Tools/SMC/Internal/Closed.hs) · [Dialogue](src/Proarrow/Tools/SMC/Internal/Dialogue.hs) · [Additive](src/Proarrow/Tools/SMC/Internal/Additive.hs) · [Frobenius](src/Proarrow/Tools/SMC/Internal/Frobenius.hs)

| Names | Role | What they express |
| --- | --- | --- |
| `lam` | Core | Curry a value pattern in `runExpr`, `proc` or `toSMC` with `RightClosed v`, `Promonad vv` and `Representable vv`. |
| `!`, `Apply` | Core and evidence | Apply a function to a value. An explicit `:->` determines the result formula. An embedded function takes it from context. |
| `dup`, `drop` | Core | Explicit comultiplication and counit on a value. |
| `append`, `empty` | Core | Precompose a stack with ordered multiplication or the unit of a monoid. |
| `loop` | Core | Trace a feedback wire explicitly. |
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
| `var` ↔ `covar` (internal) | The universal arrows `corepUniv` and `repUniv` exchange under rotation. Both definitions already use the primitive directly. |
| `give` ↔ `receive` | At arrow level, `lmap f corepUniv` turns into `rmap k repUniv` under `Op`. Deriving `receive` through `OpModel` adds endpoint promonad constraints. Both use `Assemble` for tuples. |
| `liftExpr` ↔ `liftCoexpr` | The same three `LiftArrow` instances act at opposite ends. The mixed instance precomposes with a value or postcomposes with a stack. Keep the two entry points for their different inference directions. |
| `dup` ↔ `append`, `drop` ↔ `empty` | Both derivations typecheck through a rotated expression. The existing `rmap` and `lmap` definitions are shorter. The algebraic duality already lives in `Comonoid (OP m)` for a monoid `m`. |
| `with` ↔ `copair` | Both use `Thin`. Their branch operations share an implementation through `Op`. The test compares the direct implementation with rotated `with`. |
| `(**)` | One implementation for expressions, coexpressions and open commands. `Inputs` and `Outputs` choose the wiring. Exchanging two effectful arguments is a separate question governed by `premon`. |
| `plug` (internal) | One collage composition handles both ends. Rotation reverses composition. The two public infix spellings differ only in argument order. |
| `snoc` ↔ `uncons`, `unsnoc` ↔ `cons` (internal) | Reversal exchanges the tensor ends and `Op` reverses the map. Each already uses just a unitor or identity. |
| `merge` ↔ `unmerge` (internal) | `unmerge` calls `merge` on the two mirrored contexts in reverse order. `KnownCtx` relates their tensors. Shared outputs combine by the same rule that copies shared inputs in the opposite model. |
| `thin`, `bindVar`, `bindVarBy`, `patternWiring`, `pairWiring` (internal) | Each already handles both polarities. `thin` uses `bindVar` to discard missing inputs or supply units for missing outputs. `Match` traverses the two tuple patterns in opposite orders. |
| `assemble`, `ctxCase`, `withCtxOb`, `ctxOb`, `withSynOb`, `synOb` (internal) | Already generic. The two unit cases of `assemble` give `unitV` and its stack counterpart. `toExpr` names the expression specialization. |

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
The experiment uses `plug` to feed the selected result to the stack.
This works for both stack and command branches. It requires `Profunctor p`
even for stack branches, where ordinary composition would suffice.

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
| `thenClosed`, `thenOpen` | Closed sequencing via `rmap (coindex k) m` dualizes to `lmap (index m) k`. The open version would carry outputs using right strength of `Coinduced`. The two existing functions differ in whether they carry a context. |
| `runExpr1`, `runClosed`, `operation`, `value`, `recast` | Specializations for embedded objects, closed commands, primitives and value conversion. A stack runner can already specialize `runCoexpr` to `G` objects. |
| `lam`, `(!)` | The [rotation test](test/Props/SMC/Dual.hs) implements `colam` and `coapply` with the left coexponential `b :<<- a`. The bound output comes first. `lamC` and `applyC` move a port through chirality within a single model. |
| `loop`, `mfix`, `sumOver`, `delta`, `(*^)`, `(^*)` | Output feedback or stack-side index operations need their own interpretation. Left and right scalar multiplication both operate on expressions. |
| `contraLiftAs`, `(##)`, `lamC`, `applyC`, `cont`, `cut`, `cutN`, `doubleNegV`, `doubleNegInvV`, `doubleNegC`, `doubleNegInvC` | These operate within a chosen negation structure. A rotated stack version would need a compatible negation structure for the rotated model. Both double-negation pairs act on expressions. |
| `mix`, `unmix`, `classical`, `create`, `annihilate` | These specialize to the dialogue pole. `mix` and `unmix` are inverses. The cup and cap are related by compact duality, but `annihilate` already works under the weaker IsoMix assumption. |

Both public operators come from [Collage.hs](src/Proarrow/Tools/SMC/Internal/Collage.hs).
`m |> k` and `k <| m` connect the same expression and coexpression.
A first-class dialogue consumer is itself an expression at `Neg a`.
Supply its input with [`cut k x`](src/Proarrow/Tools/SMC/Internal/Dialogue.hs).

The remaining front ends (`proc`, `procId`, `toSMC`, `toSMC1`, `lift`,
`(-<)`, `returnA`, `unit`, `(>>)`, `return` and `fail`) favour the value
side. The selected-input and selected-output instances of `(>>=)`
are the two-sided part of that notation. `plain` and `unPlain` wrap and
unwrap the same arrow.

## What could go away?

- **Choose the interpretation.** `Expr @(Plain Pole)` and `TermP p` give `Up` different meanings. [The profunctor test](test/Examples/Duploid/Transform.hs) uses `liftExpr` twice with no adjunction.
- **Keep the unit statement instance.** It puts the unit on the left of the captured context so a cap needs no extra swap. The [compact-closed rewrite test](test/Examples/HypergraphRewrite.hs) detects the difference in generated expressions even when their denotations agree.
