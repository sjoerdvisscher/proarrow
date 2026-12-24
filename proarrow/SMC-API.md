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
| `I`, `:**`, `:->` | Core | Tensor unit, tensor and internal hom on the selected side. |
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
| `Out p d g delta b`, `In p d g delta a` | Core | A command with a focused output or input alongside the named ports `g` and `delta`. |
| `mu` | Core | Bind a stack pattern and focus the corresponding output. The body can use other inputs and outputs. |
| `<\|` | Derived | Connect an expression and a coexpression at a shared formula. Write `k <\| m` to send a computation to a stack. Both sides accept tuples. |
| `output`, `input` | Derived | Bind the returned value at a focused `Up a` output or the stack at a focused `Dn b` input in `SMC.do`. |
| `produce @a`, `consume @b` | Derived | Introduce a fresh `Up a` output or `Dn b` input in `SMC.do` and bind the returned value or stack. |
| `receive` | Derived | Feed a suspended computation to a stack. The resulting `Coexpr d delta (Dn b)` focuses on the suspension and keeps the stack’s outputs. |
| `Monadic` | Derived | `Monadic d g a` abbreviates `Expr d g (Up a)`. Bind it to get a value of formula `a`. |
| `TermP` | Derived | A `Monadic` interpreted by `ViaForget p`. Use `proc` to compile the body to a promonad arrow. |

## Contexts and sequencing

[Context.hs](src/Proarrow/Tools/SMC/Internal/Context.hs) · [Do.hs](src/Proarrow/Tools/SMC/Internal/Do.hs)

| Names | Role | What they express |
| --- | --- | --- |
| `Context`, `Ctx`, `Local` | Evidence | Free positive variables in descending id order, the ordinary specialisation and a singleton context. |
| `Wires`, `Atoms` | Derived | Interpret a polarised context as embedded wires, or embed ordinary interpreted objects in another syntax. Neither recovers erased formula structure. |
| `Env` | Derived | Tensor the interpretations of the ports in id order on either side. |
| `KnownCtx` | Evidence | Recover object evidence for the tensor of the variables in a context. |
| `Union` | Core | Compute the joint context by variable id. |
| `Merge`, `Thin`, `BindVar` | Core | Supply two inputs from one context, restrict to a branch's inputs, or supply a fresh variable to a body. Copying and discarding need the corresponding structure. |
| `Next` | Evidence | Compute the next free id after a pattern. Units and tuple constructors allocate no ids. |
| `Match` | Evidence | Obtain the bound variables and a pure arrow supplying the body’s inputs. To run a suspended computation and bind its result, write `x <- force m`. |
| `Bind`, `>>=` | Core | Substitute values or sequence computations. In Kleisli, `<-` also accepts negative formulas such as `G a`, binding a value at `F a`. A positive continuation result gets an implicit `give` after a computation bind. |
| `>>` | Syntax | Sequence a statement, closing commands or consuming ignored results as appropriate. |
| `return`, `mfix`, `fail` | Syntax | GHC's recursive-do translation collects variables and exposes feedback. `fail` is an error fallback for failed patterns. Use `give` to explicitly turn a value into a computation. |
| `thenClosed`, `thenOpen` | Derived | Sequence by corepresentability alone or carry captured inputs using strength for `Induced p`. |

## Optional structure

[Closed](src/Proarrow/Tools/SMC/Internal/Closed.hs) · [Dialogue](src/Proarrow/Tools/SMC/Internal/Dialogue.hs) · [Additive](src/Proarrow/Tools/SMC/Internal/Additive.hs) · [Frobenius](src/Proarrow/Tools/SMC/Internal/Frobenius.hs)

| Names | Role | What they express |
| --- | --- | --- |
| `lam` | Core | Curry a value pattern in `runExpr`, `proc` or `toSMC` when the value category is closed and `vv ~ Id`. |
| `!`, `Apply` | Core and evidence | Apply a function to a value. An explicit `:->` determines the result formula. An embedded function takes it from context. |
| `dup`, `drop` | Core | Explicit comultiplication and counit on a value. |
| `append`, `empty` | Core | Precompose a stack with ordered multiplication or the unit of a monoid. |
| `loop` | Core | Trace a feedback wire explicitly. |
| `Consumer`, `Command` | Derived | Computations at `Neg a` and `Bottom`. |
| `cont`, `cut`, `\|>` | Core | Bind the input of a command and supply a value to the resulting consumer. The infix spelling puts the value first. |
| `cutN`, `(##)` | Derived | Supply a first-class covalue with `cutN m k`. Pair two covalues with `(##)` to form the covalue of par. |
| `mix`, `unmix`, `annihilate` | Derived | Use IsoMix to convert commands to unit results and back, or consume a dual pair. |
| `classical`, `create` | Core | Eliminate double negation under star-autonomy or create a dual pair under compact closure. |
| `inl`, `inr`, `caseOf`, `absurd` | Core | Inject into a coproduct or eliminate an initial input. `caseOf` runs the scrutinee once before the selected branch and uses representability to copair the branches. |
| `Sum`, `ifThenElse` | Evidence and syntax | Recognise explicit and embedded sums and provide rebindable conditional syntax. |
| `with`, `exl`, `exr`, `absorb` | Core | Use corepresentability to form a product at either polarity. Project or discard a positive result while preserving its effects. |
| `sumOver`, `delta`, `*^`, `^*` | Derived | Bind a Frobenius index in the value category, compare indices via the cap and multiply by a scalar on either side. |

## Which operations work on both sides?

The direction of an arrow matters when checking for a dual. A value
feeds its result forward. A stack accepts its input by precomposition.
The [two folds](test/Examples/Duploid/Direct.md#folding-into-a-single-destination)
exercise that distinction.

| Area | Value side | Computation side | What is shared |
| --- | --- | --- | --- |
| Syntax and contexts | `V`, `Context` | `C`, `CoContext` | `Interp`, `Ports`, `Env`, `KnownCtx`, `Union`, `Minus` and `Inter` work at either polarity. |
| Binding patterns | Variables, `muTilde` | Covariables, sequent `mu` | `Match`, `Next` and `BindVar` handle both sides, including unused ports. |
| Pairing | `Merge` supplies inputs | `Unmerge` collects outputs | `Assemble` handles terms and stacks. `(**)` also pairs open commands. Repeated ids require cocommutativity or commutativity. |
| Explicit structure | `dup`, `drop` | `append`, `empty` | The ordered operations require only the corresponding comonoid or monoid. |
| Lifting | `liftExpr` | `liftCoexpr` | The same `LiftArrow` instances act at opposite ends. |
| Cuts | `give`, `output`, `produce` | `receive`, `input`, `consume` | Both directions use `Bind`, with different cut constraints. |
| Running | `runExpr` | `runCoexpr` | Each abstracts a pattern on one side. Constants, `proc` and ordinary Haskell argument passing favour values. |

`Thin` weakens the inputs of additive branches and feedback. The
corresponding operation on outputs would extend a whole cocontext
with unit contributions for missing destinations. A concrete test
would be two branches that write to different subsets of several
outputs. The fold only needs `empty` on one stack.

The ordinary expression bind, `rec`, the value-level closed operations
and the Frobenius index syntax also have one-sided interfaces. A stack
example should establish the required semantics before adding a mirror
operation. For instance, `lamC` uses negation and does not by itself
give arbitrary stacks a coclosed structure.

## What could go away?

- **Choose the interpretation.** `Expr @(Plain Pole)` and `TermP p` give `Up` different meanings. [The profunctor test](test/Examples/Duploid/Transform.hs) uses `liftExpr` twice with no adjunction.
- **Keep the pure unit statement rule.** It avoids an unnecessary swap. Effectful units use the same Kleisli sequencing as other computations. The [compact-closed rewrite test](test/Examples/HypergraphRewrite.hs) detects the difference in generated expressions even when their denotations agree.
