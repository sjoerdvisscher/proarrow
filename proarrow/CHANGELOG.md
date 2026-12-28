# Revision history for proarrow

## Unreleased

### Sequent and CCC

* Renamed `Proarrow.Tools.SMC` to `Proarrow.Tools.Sequent` and
  `toSMC` and `toSMC1` to `runSqt` and `runSqt1`. The examples use
  `import Proarrow.Tools.Sequent qualified as Sqt` for `Sqt.do`.
* Each Sequent, CCC and Kleisli runner introduces a fresh scope. A nested
  runner can no longer capture a port from the surrounding program.
  Term types take a scope before their depth, as in `Expr sc d g a`.
  Helpers passed to `runClosed` must work in any scope.
* Runner patterns accept flat and nested tuples. A variable binds a
  whole tensor as one port. `Root a t h body` includes the initial
  `Match` constraint for wrappers around the runners. For a constant
  result in an abstract category use `assemble @_ @P c` or its stack dual.
* `absorb`, `absurd`, `inl` and `inr` get object evidence for the supplied
  result from its arrow. Only the missing summand of an injection or
  the target of `absurd` still requires `KnownObj`.
* Sequent now distinguishes explicit sums from embedded sums and recursive
  variables from tuple patterns directly in the `Sum` and `AnyDepth`
  instance heads. Neither class needs incoherent instance selection.
  Tuple `Assemble` instances now use ordinary selection. Only the fallback
  for constants needs `INCOHERENT` when the base category is abstract.
* `Sqt.do` now binds coexpressions. Ordinary stacks use right strength
  at the computation endpoint. Binding a command at `Dn b` introduces a
  stack pattern at `b` and carries captured outputs on the right.
  Cobinding at `Dn` and `coLoop` insert `receive` for a stack or tuple of
  stacks, dual to the implicit `give` in computation binds and `loop`.

* `Chirality p` moves ports across a command using a negation equivalence
  between monoidal categories. Neither shift is required. `PairingP p r`
  uses reassociation, and `Pole` delegates to this instance.
  `turn` requires symmetry in the output category. Import `carryV` and
  `carryC` from `Proarrow.Profunctor.Instance.Induced`. They require
  corepresentability and representability respectively.
* `DuploidChirality adj` gives `Dialogue`, `Closed` and `StarAutonomous` for
  `DUPLOID adj`. The internal hom uses `ExpSA` with polarity-reversing
  negation. The existing restriction on associativity still applies.
* **Breaking**. Sequent takes a profunctor `p :: Model c v`, shorthand for
  `c +-> v`. Values and stacks are ordinary morphisms in `v` and `c`.
  Commands are arrows of `p`. Pass them directly to `liftExpr` or
  `liftCoexpr`. The two runners return the corresponding arrows directly.
  `Atom` embeds an object on either side. The directional constructors
  `Up`, `Dn`, `Neg` and `CoNeg` replace `Shift` and `Negate`.
* Import `proc` and `TermP` from `Proarrow.Tools.Kleisli`. For a promonad
  arrow `f`, write `Kleisli f -< x` in a `proc` body. The dual application
  in the free model is `k >- Kleisli f`.
* **Breaking**. Ordinary Sequent and CCC use the identity interpretation.
  Use `toPole` or `toPole1` for dialogue programs that previously used
  `runSqt` or `runSqt1`, and `unitV` for the unit in that model.
  `Term` is a positive `Expr @Id`. In `runSqt`, use `x <- c -$ unit`
  for a standalone constant. Use `procId` for `rec` and `loop` in a traced
  category. It unwraps an identity command.
* With `Representable p`, `runClosed` interprets a closed command at
  `b` as a value morphism `Unit ~> V (Dn b)`.
* Function formulas use closure in the selected category. In a right
  closed value category use `lam @(F a) @(F b)` and `(!)`. Use a thunk
  as the result to abstract over a computation.
* CCC uses the positive fragment of `runSqt` over `PROD k` and shares Sequent’s
  `POS`, `Context`, `Term`, `unit`, `recast` and `lam`. Both modules drop `Ctx k`.
  Use `[(Nat, POS k)]` for an explicit ordinary context kind, or let the
  formula in `Term sc d g a` determine it. For an explicit argument
  formula, write `lam @(F a)` in place of `lam @_ @_ @(F a)`.
* Function application and index notation support effectful value arrows.
  `(!)`, `delta`, `(*^)` and `(^*)` pair their operands in the same order as
  `(**)`.
  The scalar operators obtain object evidence from the expression, so
  neither requires `KnownObj a`. `sumOver` now binds the monoid unit
  with ordinary Sequent bind, requiring the corresponding
  `Bind` instance.
* Logical negation uses `Negation p` and shifts use `p`.
* With `Chirality p`, use `lamC` and `applyC` to abstract
  and supply a value argument to a computation of type `Consumer a :** b`.
  Application uses the strength of the value promonad to carry captured inputs.
  When no outputs remain, `cont` and `cut` work directly with `Consumer a` and
  commands at the negative unit `I`.
* Replaced the Sequent term aliases `Consumer d g a` and `Command d g` with
  `Expr sc d g (Consumer a)` and `Expr sc d g (I :: Form p N)`, respectively.
* `mu` binds a stack pattern without requiring `Chirality`. Use
  `k <| m` to send a computation to a stack. For a first-class
  covalue use `doubleNegC (cont body)` and `cutN m k` instead.
  `(##)` pairs covalues using the lax monoidal structure of negation.
  This requires `KnownObj` for both formulas, including at `Pole`.
  `doubleNegV` and `doubleNegC` eliminate logical double negation on each
  side. Their inverses are `doubleNegInvV` and `doubleNegInvC`. The first
  visible type argument of all four functions is now the model, e.g. `@q`.
* Sequent's `(-<)` changes from `infixr 0` to `infixr 2` so it binds more
  tightly than both `<|` and `|>`. For a command of `p` returning
  `b`, use `liftExpr @(Up b) f x`.
* `Proarrow.Tools.Sequent.Examples` demonstrates CBPV with Boolean state and
  continuation-based search. Try `index (twice flipBit) () False` and
  `index (twice both) () (: [])` to compare the two interpretations.
* `liftExpr` (formerly `liftAs`) postcomposes an expression and `liftCoexpr`
  precomposes a coexpression with a value morphism, profunctor arrow or
  computation morphism. Both take the new formula first. `contraLiftAs`
  uses negation to reverse an arrow inside an expression. Reversing a
  base map now requires the destination endpoint to be a promonad.
  `ContraArrow`, `contraLiftAs` and `(##)` live in `Sqt.Internal.Dialogue`.
* Sequent adds `append` and `empty` for stacks, dual to `dup` and `drop` for
  values. Explicit `append` preserves input order and requires only a
  monoid. Sharing a covariable still requires a commutative monoid.
* Sequent adds `(>>)` for bare statements in qualified `do`. Unit, tuples and
  pure constants can be used directly in arguments and binder results.
  Bare statements no longer allocate a variable or advance the binding
  depth. They discard unused values with the counit and supply unused
  stacks with the monoid unit.
  `Bind m t cont r` drops its leading profunctor parameter. Tuple binds
  work for expressions and coexpressions. Constants may occur in any
  position. If all components are constants, the result determines the side.
* In `Proarrow.Tools.Sequent.Internal.Sequent`, `Judgement` stores a value arrow
  (P to P), a command of `p` (P to N), or a stack (N to N). Values and
  stacks can carry the effects of their respective categories.
  `Sequent p sc d g delta` has two open interfaces. An `Expr` has a single
  focused output and a `Coexpr` has a single focused input.
  A `Coexpr` with a negative input is a stack.
  `Arrow` wraps `Collage` with patterns `Value`, `Command` and `Stack`.
  The bidirectional `Sequent` pattern still accepts the underlying morphism.
  `IsArrow` now takes the arrow type. Its associated type `Native (Arrow p i j)`
  determines the morphism used by this pattern, `runExpr` and `runCoexpr`.
  Values and stacks share the same pairing, representability and
  corepresentability instances. Constants use the native morphism directly.
  The internal `reindexTerm` changes the
  interfaces and depth while preserving the model, polarities and endpoint
  objects. It replaces the expression-specific `Denote` alias.
* `collageUniv` now works at any optic constraint, including its previous
  `Iso'` type. This keeps the collage independent of the Sequent-based optics.
* `plug f k` checks that the sequent interfaces match. Composition in the
  collage requires `Profunctor p` even for two values or two stacks.
  Value binds, stack binds and `caseOf` use the same `compose` operation on
  `Arrow` as `plug` does.
  Write `f |> k` or `k <| f` to connect an expression
  and a coexpression at either polarity. Both operators accept tuples.
  **Breaking change.** Sequent now exports both operators from the collage.
  For a dialogue consumer `k`, replace `x |> k` with `cut k x`.
* In open commands, use `x <- Sqt.output f` to bind the returned value
  of an `Out` or `k <- Sqt.input g` to bind the stack of an `In`.
  The focus has no port id. Pair open commands with `(**)` to merge
  their inputs and collect their outputs, including shared covariables.
* **Breaking:** Replace `(x, k) <- produce` with `(x, k) <- create` for the
  compact-closed dual pair. Its counterpart is still `annihilate`.
  In an open command, `x <- produce \next -> ...` introduces a fresh
  output and binds the returned value. Dually, `k <- consume \q -> ...`
  introduces a fresh input and binds the stack.
* `Proarrow.Tools.Sequent.Internal.Pattern` exports the sequent binders
  `muTilde` and `mu`. Both use `Match` for tuples and units. Positive
  patterns supply pure values and negative patterns supply pure stacks.
  Neither binder needs symmetry to expose a port.
  `mu` no longer requires `Representable p`. Use `(**)` to tensor
  stacks, `give` to return a value as a computation and `receive` to feed a
  suspended computation to a stack or tuple of stacks. Like `give`,
  `receive` can be used at any depth.
* In `Proarrow.Tools.Sequent.Internal.Sequent`,
  `cutPositive` connects a focused `Up a` output to an `a` input.
  `cutNegative` connects `b` to `Dn b`. Both cuts combine the remaining
  contexts with `Union`. The internal `var` and `covar` are the positive
  and negative sequent identities. `covar` uses `repUniv` directly and
  drops its `Promonad cc` constraint. Start above the free port ids when
  constructing raw sequents. Unused inputs require a comonoid and
  unused outputs require a monoid.
  The cuts use the same `merge` and `unmerge` maps as the pattern
  binders. No translation of port labels or formulas is needed.
* For a monoidal promonad, `KL` lifts monoids and commutative monoids
  from the base category via `arr`.
* The formula kind is now `SYN dir p s`. Use `Form p s` (short for
  `SYN Direct p s`) in place of `SYN p s` for sequent ports. `ToOp` and
  `FromOp` change variance at one endpoint without swapping polarities or
  reversing tensor order. Products and both coclosures use coproducts and
  closures in that opposite category. Import `Top`, `type (:&&)`,
  `type (:<-)` and `type (:<<-)` separately from `SYN (..)`.
  `P` and `N` are the left and right collage injections. Import them
  directly instead of importing `SIDE (..)`. The kind `SIDE p u` records
  the endpoint category `u`. `Mirror` rotates the side into `OpModel p`.
  `KnownObj`, `OpSyn` and `withOpSyn` accept either variance. `OpSyn`
  flips variance with `Flip`. Use `OpSyn (ToOp a)` to rotate a direct port
  into another direct port.
  Signatures polymorphic in both model and polarity may need to
  name the latter, as in `Expr @p sc d g (a :: Form p s)`.
  `V` and `C` specialise `Interp` to positive
  and negative formulas. `Interp` now distributes over tensor, internal hom,
  products and coproducts even when the polarity is abstract. `KnownObj I`
  on either side only needs a category with object evidence for its unit.
  `POS k` and `NEG k` both use `k`. Use `DialogueForm k P` and
  `DialogueForm k N` for the previous interpretation in `k` and `OPPOSITE k`.
* `Variance` is independent of the endpoint. `Up` and `Dn` preserve variance
  while switching polarity. `Neg` takes a direct positive formula to an
  opposite negative formula and `CoNeg` goes back. Use `Consumer a = FromOp (Neg a)`
  and `Covalue b = CoNeg (ToOp b)` at direct ports. For negative `b`,
  `thunk` turns a computation at `b` into a value at `Dn b`.
* `I`, `:**`, `:->`, `:->>`, `:<-`, `:<<-`, `Top`, `:&&`, `Zero` and `:||` work at either polarity.
  `OpSyn` exchanges right and left closure while flipping variance. At a
  direct port this gives the opposite-handed coclosure without symmetry.
  Use `I` and `:**` in place of the Sequent aliases `Bottom` and `:##`.
  Where the polarity is ambiguous, write `I :: Form p N`.
  In dialogue models the negative tensor is par. `with` builds products
  at either polarity using corepresentability. For the dialogue pole a negative
  product is a coproduct in the base category.
* `copair` combines two coexpressions into one accepting a coproduct at
  either polarity. `Thin` now works on both contexts and cocontexts.
  It supplies the monoid unit for each output absent from a branch.
* `exl`, `exr`, `inl`, `inr`, `absorb` and `absurd` now work on expressions of
  either polarity. Projections, injections and `absorb` preserve the effects
  of their input. `caseOf` runs the value scrutinee once before the selected branch.
* `pairP` in `Proarrow.Limit.BinaryProduct` pairs corepresentable profunctor
  arrows with a shared input. Its dual `copairP` in
  `Proarrow.Colimit.BinaryCoproduct` copairs representable arrows with a shared
  output. Sequent, Kleisli and Duploid use both operations.
* `runCoexpr @p @a @b` binds an output pattern at `b`. A positive input
  gives a command of `p` and a negative input gives a stack arrow.
* `runExpr1 @p` abbreviates `runExpr @p @(F _) @(F _)` for value morphisms.
* `runExpr @p @a` compiles a polarised body with input pattern at `a`.
  Positive results give morphisms in the value category and negative results
  give arrows of `p`. Both `runExpr` and `give` accept tuples of values, as in
  `\(x, y) -> (y, x)` and `\(x, y) -> give (y, x)`. A tuple of values can also
  be bound directly in `Sqt.do`, preserving the formulas of stored computations.
* After binding a computation at `Up a`, the continuation can
  return a value, `()` or a tuple directly. Sequent inserts `give` for positive
  results and passes negative results through unchanged. Use `thunk` and
  `force` to suspend and resume computations. A bound suspension can be
  forced again under later binders without adjusting its depth by hand.
* Added `OpModel`, `OpSyn`, `Mirrored` and `opSequent` to Sequent. Turning a command
  around exchanges the endpoint categories, preserves port ids and
  exchanges positive and negative cuts. `Mirrored` applies `OpSyn (ToOp a)`
  to each formula `a`, preserving the variance conversion in the syntax.
  `withOpSyn` derives `KnownObj (OpSyn a)` from `KnownObj a` at either polarity.
  Object evidence for negation requires an adjoint equivalence.
  `REV` now inherits initial and terminal objects.
  The rotated model uses the inverse
  negation equivalence for chirality and exchanges the two Freyd structures.
  `moveOutput` and `restoreOutput` move a port in the opposite direction
  to `move` and `restore`.
* `Env` tensors the interpreted ports directly, with the newest input on
  the right and newest output on the left. Input patterns assign ids from
  left to right and output patterns from right to left to preserve tuple order. `KnownCtx`, `Union`,
  `Merge` and `Unmerge` work at either polarity. Even with an empty context,
  `unmerge` uses `merge` in the reversed opposite category. `Merge` can copy shared
  inputs using a cocommutative comonoid. `Unmerge` can combine shared
  outputs using a commutative monoid. Feedback inputs remain disjoint.
  The kind of `Mirror s` supplies the rotated endpoint even for abstract
  polarities, so `Unmerge` no longer needs `Mirrorable`.
  Removed the unused `HeadId` family from `Proarrow.Tools.Sequent.Internal.Context`.
* `(**)` pairs expressions, stacks and open commands. The input and
  output interfaces determine how to combine each side independently.
  `ToExpr` is now a constraint synonym for the
  expression case of `Assemble`. Use `assemble` for both expressions and
  coexpressions. The `BuildTuple`
  and `Tuple` constraints have been removed. Use `ToExpr t d g a` for
  a tuple of terms at depth `d` with context `g` and result formula `a`.
  Kleisli computation tuples run left to right using strength, even when
  `p` has a different tensor order or lacks a `MonoidalProfunctor` instance.
  Sequent uses `premon` to pair values, commands and stacks.
  Computation binds preserve shifts and tensor patterns when the result
  object equals the corresponding `Up` object. Other results can bind
  when their object determines an embedded return value, including
  `G (KL a)` and negative products in the Kleisli interpretation.
  Dually, a cobind in `KleisliFree` can bind `F (KL a)` as a stack at `G a`.
  `(**)` accepts coexpressions of either input polarity. Both binders
  preserve nested tensor patterns when the shifted objects agree.
  In result annotations use `Up a :** Up b` for two tensored actions.
  Use `(**)` or tuple syntax in place of `pair`. Both use the same tensor.
  Bind computations first to sequence them or mix their results with values.
  For example, replace `f -< (x, g -< y)` with a bind for `z <- g -< y`
  followed by `f -< (x, z)`.
* `liftUp` and `liftDn` apply shifted arrows through corepresentability
  and representability respectively. In `KleisliFree p`, use `k >- Kleisli f` to feed
  the result of a promonad arrow to a stack.
* `f -< x` now always produces a computation `Up (F b)` via `liftUp`.
  Use `lift @(F b :** F u) h (a, u)` for a structured result.
  Dually, `k >- f` uses `liftDn` and expects `Dn (G a)`. At the identity model, `procId` can use `f -< x` directly.
  For pure applications in `runSqt`, replace `f -< x` with `f -$ x`
  and `lift` with `liftExpr`. The pure stack counterpart is `k $- f`.
  The assembled input and result now determine the model together.
  A corepresentable model can also accept a stack arrow between shifted
  values. This lets `(-<)` apply a rotated value arrow in `OpModel p`.
  Bare binds `x <- f` now apply a stack arrow to the shifted unit
  through `f -< ()`, including in `rec`.
  With only constants as inputs and an ambiguous result, specify the
  model on the formula, for example `liftExpr @(F b :: POS k) f c`. Use
  `liftExpr` to specify the full result including its polarity.
  A positive formula selects a value morphism and a negative formula
  selects a profunctor arrow.
  `assemble` accepts `Unit ~> b` as a value and `a ~> Unit` as a stack.
  If the result leaves the side ambiguous, use `assemble @_ @P` or
  `assemble @_ @N`. Use `operation` for a closed computation.
* `proc` now specialises `runExpr` to `KleisliForget p`. It inserts `give` for
  values and accepts any computation denoting the requested Kleisli object.
  GHC now rejects unsupported `Up` binds such as those in `KleisliFree ReadBit` that
  previously looped through the fallback instance.
  A bind that carries inputs in `proc` uses `Strong Tensor p` alongside `Promonad p`.
  `Sqt.do` supports bare CBPV statements. Ordinary unit binds now follow
  statement order even if the tensor of `p` runs effects in reverse.
* Sequent feedback uses the induced and coinduced promonads of the model.
  `loop` closes the right wire with `Costrong RightTensor (Induced p)`.
  Dually, `coLoop @u @a` binds a feedback output on the left using
  `Costrong Tensor (Coinduced p)`. Neither requires symmetry.
  Symmetric models can derive either direction from the other with
  `trace` or `traceL` in `Proarrow.Category.Monoidal.Strength`.
* `Sqt.do` supports `rec` on stacks. A `Dn` binding feeds back on the
  right using strength and costrength on `Coinduced p`. Sharing a recursive
  destination uses its commutative monoid. `OpModel` now rotates each
  strength and costrength independently, exchanging left and right.
* Value-side recursive `do` uses `Costrong Tensor (Induced p)` for feedback on the left.
  The continuation uses `Strong Tensor (Induced p)` as in an ordinary bind.
  In `proc`, both come from the underlying promonad. A `rec` block
  that uses none of its own bindings runs directly, avoiding a loop
  through the unit in lazy models.
* Removed `thenClosed` and `thenOpen` from Sequent. Use `Sqt.do` for sequencing.
* Ordinary `Sqt.do` binds at `Up a` use `Corepresentable p` and
  `Strong Tensor (Induced p)`. Cobinds at `Dn b` use `Representable p`
  and `Strong RightTensor (Coinduced p)`. The helpers `bindP` and
  `bindN` live in `Proarrow.Profunctor.Instance.Induced`.
  `Rep f :: c +-> Type` now has a positive action for monoidal `c` when
  `Rep f` is an adjunction. This covers the continuation example in `twice`.
  See [Sequent on one page](Sequent.md) and the
  [API inventory](Sequent-API.md).

### Adjunctions and profunctors

* In `Proarrow.Category.Monoidal.Cut`, `cutPViaChirality` derives a positive
  cut from chirality, corepresentability and symmetry of the inputs.
  Dually, `cutNViaChirality` uses representability and symmetry of the outputs.
  Both `Pole` and `PairingP` use these derivations.
* Open cuts use `PositiveAction p` and `NegativeAction p` with the tensors
  of the two endpoints. Use `cutWithP` and `cutWithN` for these cuts.
  For a Freyd promonad, `orderedCut` carries pure residuals and runs
  the producer before the consumer. The law suites `testPositiveCut`
  and `testNegativeCut` include agreement with closed composition.
* `Examples.Duploid.DuoidalCuts` models parallel inputs with Day convolution
  and ordered outputs with composition of strong endoprofunctors. Its
  two-object example shows when reassociating mixed cuts changes the result.
  `Examples.Duploid.Fin` uses the value side of this model to implement
  the minimum example from Jules Hedges' Poly post.
* `PremonoidalProfunctor` in `Proarrow.Category.Monoidal.Strength` pairs
  arrows with `premon` and has unit `preone`, including between different categories.
  Monoidal profunctors inherit `one` and `(**)` unless they supply their own instance.
  The two Kleisli interpretations use the underlying promonad's `premon`.
  `unitCutP` and `unitCutN` specialise the two cuts at the unit given a
  map that supplies the extra output or consumes the extra input.
* `Freyd p` in `Proarrow.Category.Monoidal.Strength` requires two compatible
  strengths over a monoidal base. `first'` uses `Strong RightTensor p` and
  `second'` uses `Strong Tensor p`. In a symmetric category, use
  `act @(R x) = firstViaSwap @x` to derive a right strength from a left one.
  Dually, `coact @(R u) = trace @p @u` derives right costrength.
  Functions, `Star (Prelude m)` with `MonadFix m`, `Arr` and `Kleisli` now
  support right feedback, as do `Coinduced (->)` and `Coinduced (KleisliFree p)`
  when the underlying promonad supports it.
  `day2comp` uses the right strength of its first argument and the left
  strength of its second. The inherited `preone` must be the identity at the unit
  and `premon` must agree with left-to-right sequencing.
  Use `testFreyd` or `testFreyd_` alongside the promonad
  and left strength tests. The duploid tensor uses `Freyd (Induced adj)`.
  Its symmetry additionally requires symmetry of the value category.
* `FreydLeft p` and `FreydRight p` in `Proarrow.Category.Instance.Kleisli`
  let pure wires act on Kleisli computations with only `Freyd p`.
  The right action uses `REV` to preserve the order of the wires.
* The `Arrow` instance for `FromProfunctor p` uses `Freyd p` and delegates
  `(***)` to `premon`. The `Arr` and `Control.Arrow.Kleisli` instances
  specialize `premon` to `(***)`.
* Fixed `(**)` for `Writer` and `WriterT` to append the left log before the
  right log, matching monadic sequencing. This changes the result for
  noncommutative log monoids.
* The `Promonad` instances for `ReaderT` and `WriterT` require `Freyd p`
  for the underlying promonad. The instance for `StateT` no longer
  requires strength. Representability of `Reader`, `ReaderT` and `StateT`
  uses `LeftClosed` because the environment or state is the left tensor factor.
* `KleisliForget p` is corepresentable for every promonad and representable for a
  monad. Dually, `KleisliFree p` is representable for every promonad and
  corepresentable for a comonad. Binary products in `KLEISLI p` require only
  `Comonad p` and base products, and binary coproducts require only `Monad p` and
  base coproducts.
* `Proarrow.Profunctor.Instance.Pairing` represents commands `p (x ** y) r`.
  For representable `p`, right closure gives representability of `PairingP p r`
  and left closure gives corepresentability. Together they give an adjunction
  without symmetry. `fromPole` and `toPole` convert between a dialogue pole and a
  pure pairing into `Dual Unit`.
* `Proarrow.Profunctor.Instance.Restricted` restricts a profunctor between
  Kleisli categories to their base categories. It stores one command and
  supports conversion to and from `KleisliForget v :.: p :.: KleisliFree c`.
  `Adjunction (Star Restricted)` gives the left adjoint
  `Extend v c p = KleisliFree v :.: p :.: KleisliForget c`.
  `Plain p`, `ViaForget p` and `ViaFree p` each store a single arrow
  of `p` directly.
  Positive cut supplies `Strong Tensor (Restricted (Induced p))`.
  Negative cut supplies `Strong RightTensor (Restricted (Coinduced p))`.
* `Proarrow.Profunctor.Instance.Induced` provides the promonad of arrows between
  free computations and conversions to and from `AdjMonad`. Its dual
  `Coinduced` composes arrows between represented objects and converts to
  and from `AdjComonad`. Positive and negative cut give tensor strength to
  `Induced` and `Coinduced`, respectively. The specialised Hask instance,
  `Induced (KleisliForget p)` and `Coinduced (KleisliFree p)` also work
  without cut. Use `actFromCutP` or `rightFromCutN` to select the
  corresponding cut explicitly for an abstract profunctor. `rightFromCutP` and
  `actFromCutN` use symmetry to carry the context on the other side.
* `HaskValue` gains tensor strength and now combines monoid values in
  execution order. `HaskValue g . HaskValue f` stores `f <> g`, matching
  `(**)` and `premon`. This reverses the previous composition order for
  noncommutative monoids.
* `Proarrow.Category.Instance.Duploid` adds `toLinear` for arrows with a positive
  source and `toThunkable` for arrows with a negative target.
* `CPS r` inherits `HasParamNNO` from its base category.
* `WithPure p` in `Proarrow.Promonad.Pure` separates base morphisms from effects,
  combining pure maps before interpretation. Supports monoidal tensor and
  profunctor strength, with `liftWithPure` and `lowerWithPure` for conversion.
* `Proarrow.Promonad.Free` now contains `FreePromonad`.
* `Sum` in `Proarrow.Profunctor.Instance.Coproduct` is the pointwise coproduct of
  represented functors, distinct from the value-level profunctor coproduct
  `(:+:)`.
* `Proarrow.Profunctor.Representable` adds `wrapRepresentable`,
  `unwrapRepresentable`, `wrapCorepresentable` and `unwrapCorepresentable` to
  cancel double encodings through `CorepStar` and `RepCostar`.

### Typed paths and completion

* `Proarrow.Tools.KnuthBendix` adds typed path completion with inferred or
  explicit generator keys, interreduction, indexed overlaps and limits.
* Incremental normalisation supports `Paths.Rewrite`. Completion compiles a prefix
  matcher with integer dispatch. Indexed normal-form automata enumerate hom-sets,
  count arrows in both directions and detect infinity.
* Searches find initial and terminal objects, binary (co)products, (co)equalizers,
  pullbacks and pushouts. Cancellation checks detect epic and monic arrows and
  find epi–mono factorisations. `NormalForms.renderDot` plots the automaton for a
  chosen hom-set.
* Examples cover a codec, an infinite induced action, finite-set pushouts and
  bounded presentations of Simplex and FinSet with shared monoid diagrams. A
  finite-relations example encodes commutative ports as unordered legs and
  normalises diagrams using either reachability or distributivity and the special
  law. The matrix example uses the same distributivity to count paths over the
  natural numbers.
* `Paths.path` builds raw paths from a variadic list of typed generators.
* `Paths.EqGen` compares both endpoints through equality of their promoted pairs.
  `Paths.SomeGenerator` hides the endpoints and compares generators through
  `EqGen`. Normal-form enumeration uses `ReflectedGenerator` with the shared
  `SomeGenerator` constructor to retain endpoint evidence.

### Hypergraph rewriting and free categories

* `Proarrow.Tools.HypergraphRewrite` supports open and closed graph rewriting with
  compatible batches, indexed matching, parameters and bounded normalisation.
  Whole-arrow captures support reuse, copying and deletion. Write oriented rules
  as `lhs ==> rhs`.
* `Proarrow.Tools.HypergraphRewrite.Completion` adds bounded Knuth–Bendix-style
  completion and interreduction for string diagrams and open hypergraphs. Discover
  and orient overlaps at literal or opaque boundary extensions and across repeated
  or nested whole-arrow captures, with symbolic sorts and bounded completion via
  `completeSubgraphs`.
* An interaction combinator example compiles Sequent terms to open hypergraphs through
  `IntConstruction`, with package copying and erasing and a captured closure that
  is used twice.
* `Proarrow.Tools.HypergraphRewrite.Laws` instantiates named categorical laws as
  hypergraph rewrite rules.
* `Proarrow.Tools.HypergraphRewrite.Free` compiles `FREE` syntax and `Laws` into
  graph rules with inferred object parameters. Examples cover products,
  coproducts, initial and terminal objects, closed, compact-closed and
  distributive laws, circuit optimisation and ZX simplification. The typed round
  trip returns a `FREE` term for folding after (co)product, initial, terminal,
  closed, distributive, or trace rewrites. `freeCompletionOptions` configures
  completion for law rules and schematic rules supplied with `freeTermRule`.
* `simplifyFreeDefault` uses the term's declared law set and `EqGen` equality. It
  tries bounded completion first, keeps any learned rules if completion stops
  early, and then applies up to 1024 rewrite steps. `renderFreeRule` and
  `renderLearnedFreeLaws` display schematic rules as Haskell-style equations.
* Orient category identities, tensor interchange, inverse-unitor naturality, dual
  composition, tensor copying and discarding, monoid units, comonoid counits,
  (co)commutativity and Frobenius laws toward simplification.
* Tensor interchange, both associator naturality laws and curry naturality now
  allow independent arrow types under their existing names.
* Product, coproduct and bijection laws simplify left-to-right. Monoidal laws
  include tensor/unitor coherence. The examples learn pairing and copairing fusion
  from the forward laws, rechecking overlaps after each addition.
* `FREE` supports `TracedStructures`. Trace naturality and superposing move maps
  outside feedback, and yanking reduces a traced swap to identity.
* `HasStructure` supports applicative folding and operation comparison.
  `Free.foldA` adds effectful interpretation. `structureChildren` enumerates
  immediate children. Instances can supply `rebuildStructure` for schematic
  replacements and `recoverStructureObject` for fresh wire sorts. `simplifyFree`
  collects the object formers from the free signature through `FreeObjectFormers`.
* `IsFreeOb` records `Lower (Rep Embed) a ~ a` and conditionally supplies
  `Typeable` evidence through `withTypeableFreeOb`. Its object constituents are
  available through `freeObChildren`. `Elem` exposes membership evidence.
  `fromAll` is standalone.

### Categories and instances

* `Distributive k` now gives `Distributive (OPPOSITE (OPPOSITE k))`.
  Taking opposites twice preserves tensor order and restores coproducts.
* `Proarrow.Colimit.BinaryCoproduct` limits incoherent instance selection
  to the `MonoidalProfunctor` fallback for `Coprod` of the hom promonad.
  `Proarrow.Optic.Sum` no longer enables `IncoherentInstances`.
* `REV` inherits binary products and coproducts with their original factor order.
  `Rev p` inherits `Representable` and `Corepresentable` from `p`.
* `Simplex` supports equalizers, coequalizers, epi–mono factorisation,
  `Comonoid Z` and `Sized`.
* `Proarrow.Category.Instance.Bimonoid` adds the walking bimonoid with
  ordered-path normal forms, a dagger and a zero object.
* `Cartesian` and `Semicartesian` use explicit coherence maps with identity
  defaults.
* `Sub` lifts `ThinProfunctor`. Typeable equality subcategories support
  `DecidableIso`. Equality instances avoid recursive superclass dictionaries.
* `ZX` matrix composition joins entries by their shared index, avoiding Cartesian
  scans.
* `Proarrow.Category.Monoidal.Strictified` records `Identity` arrows, eliminating
  identity compositions and tensors with the empty identity. `Str` remains a total
  construction/matching pattern, and `unStr` exposes the underlying arrow.
* `Proarrow.Category.Instance.Product` adds `interchange` and `interchangeInv` to
  distribute composition over componentwise products.
* **Breaking**. `Closed` and `Coclosed` now require `SymMonoidal` and both
  one-sided instances. Move existing methods and explicit imports to
  `RightClosed(..)` and `RightCoclosed(..)`. For symmetric tensors,
  `LeftClosed` and `LeftCoclosed` provide defaults using `swap`.
  Use `RightClosed` in `FREE` structure lists. `ClosedStructures` and
  `testClosed` still describe right closure. `FREE` derives left closure
  from right closure and symmetry.
* `REV` exchanges sides and `OPPOSITE` exchanges closure with coclosure.
  Endofunctor composition has right closure and coclosure via Kan extensions.
  Day convolution has both internal homs, `DayExp` and `DayExpL`.
  `COPROD (KLEISLI (Cont r))` has both coexponentials.

### Open games, optics and testing

* `Proarrow.Category.Instance.OpenGame` adds open games over a copy/discard
  category, with monoidal-lens play, finite strategy catalogues, sequential
  composition, parallel tensor, and context-dependent best-response diagnostics.
  Deterministic and Bayesian examples include mixed strategies, private signals,
  and cached auctions. Bayesian law tests use smaller objects and ten samples per
  law, retaining the focused examples.
* `Proarrow.Optic.TensorOps` adds `firstOptic`, `tensorOptic`, `strengthBackward`,
  `mapContinuation`, and `retainView`.
* `Proarrow.Optic.Action` exposes `MonoidalOptic` and `monoidalOptic`.
* `testLawsWithOptions` in `Proarrow.Testing.Laws.Run` configures falsify options
  for each law.
* `testMonStrong` and `testFreyd` use `genSomeSmall` for auxiliary objects to
  keep triple tensors manageable. The profunctor element generator is unchanged.
* The test suite compiles the largest Sequent examples without optimization to
  reduce compile time and peak heap usage. Library optimization is unchanged.

### Squares

* `mapSq` in `Proarrow.Squares` lifts transformations of profunctor maps to
  squares with new boundaries. `hCombineCorep` and `hSplitCorep` compose and split
  corepresenting functor paths. `hReencode` converts equivalent functor paths with
  equal object actions, using `SameRep`. `parallel` combines singleton boundaries
  over product categories, while `hParallel` combines natural-transformation
  squares with empty loose boundaries.
* `Proarrow.Squares.BinaryProduct` and `Proarrow.Squares.BinaryCoproduct` add
  projection cones and injection cocones with universal pairing and copairing, as
  direct specializations of codiagonal-weighted (co)limits. `fst`/`snd` and
  `lft`/`rgt` restrict those cones and cocones along the indexing functors `Lft`
  and `Rgt`. Encoding conversions stay internal.
* `Proarrow.Squares.Initial` and `Proarrow.Squares.Terminal` add empty cocones and
  cones with their universal factorizations, specializing empty-functor-weighted
  (co)limits. The companion of `Constant '()` is corepresentable when the domain
  has an initial object, and its conjoint is representable when the domain has a
  terminal object.
* `Proarrow.Squares.Kan` adds evaluation and universal-property squares for
  profunctor Ran and Rift, and pointwise Ran, Lan, Rift and Lift with entirely
  horizontal functor boundaries.
* `Proarrow.Squares.Limit` adds weighted limit and colimit squares with arbitrary
  vertical profunctor weights, sharing the corepresentable mating operations with
  pointwise Kan extensions. `coneAt` and `coconeAt` extract components along
  sections of a weight, including from cones and cocones without a universal
  property. Right adjoint preservation of weighted limits, left adjoint
  preservation of weighted colimits, and their inverses are derived by composing
  squares.

## 0.4.0.0 -- 2026-10-23

* `Proarrow.Tools.SMC`:
  * `Proarrow.Tools.CCC` now uses SMC syntax, contexts, patterns and binders in `PROD k`.
  * `TermP p`, terms whose computations are arrows of a promonad `p`, compiled by `proc`;
    `Term` is `TermP (~>)`.
  * `toSMC1` and `toCCC1` infer embedded input and output objects from the surrounding morphism type.
  * Tuple patterns, binds and tuples of five and six; `liftF` applies a morphism to a term or
    tuple of terms and embeds its result by `F`, allowing the result object to be inferred.
    Its infix form `(-<)` and `returnA`, an alias for the identity morphism, mirror
    Haskell's arrow notation. All three are also available in `Proarrow.Tools.CCC`.
  * Arrow application and tuple construction reuse variables across binds without explicit depth casts;
    `TupleDepth` is removed.
  * `ifThenElse`, an alias for `caseOf`, supports sum elimination with `RebindableSyntax`
    in SMC and CCC: `if x then \l -> ... else \r -> ...`.
  * `(!)` also accepts embedded function objects, including results of `(-<)`, in SMC and CCC.
  * Computation binds accept embedded dual objects as continuation results, allowing `(-<)` there.
  * Scalar multiplication accepts `F Unit`, including results of `(-<)`.
  * A Yampa feedback-echo example and `smc-audio` executable render dry and echoed WAV files
    and a string diagram from the same SMC network. The GitHub Pages documentation build
    includes the audio files for listening from the wiki.
* `Proarrow.Profunctor.Instance.Star`: `Costrong Tensor (Star (Prelude m))` for `MonadFix m`,
  supporting feedback through SMC's `loop` and recursive `do`.
* Decorated cospans, including open hypergraphs, now support traced SMC notation.
* `Proarrow.Category.Instance.OpenHypergraph`: graph substitution with optional wire-sort expansion.
  `readBack` and `simplify` now take a `Wiring`, supporting symmetric monoidal, copy/discard
  and Frobenius structure, with optional tracing via `tracedWith`.
  `frobeniusWith` replaces `readBackWith` and `simplifyWith`; `simplifyHypergraph` provides
  total read-back for primitive graphs in hypergraph targets.
  `prim0` through `prim3` lift ordinary arrows as boxes with zero to three inputs and one output.
* `OpenHypergraph` read-back reduces swap cost, including within contraction trees; `layered` exposes parallel tensor layers.
* An SMC build pipeline demonstrates automatic parallel scheduling, with executable builds and measured timelines.
* `Proarrow.Tools.ContractionOrder`: `planContraction`, the order to contract a network of factors
  in, the cheaper of numpy's greedy order and a min-fill elimination order (`minFillOrder`). The
  read-back of open hypergraphs, and with it einsum, and tensor networks contract along it.
  `Proarrow.Category.Instance.OpenHypergraph`: `simplifyFlat`, which bends every box into a state
  first, so the whole network is contracted in that order.
* `Proarrow.Category.Instance.TensorNetwork`: `matMul`, a product of matrices given as vectors,
  through BLAS when the `blas` flag is on; the dagger copies no entries, and complex ones are
  conjugated once, when first needed.
* `Proarrow.Tools.Optic`: compile SMC programs of optics to forward/backward computations
  through graph substitution, requiring only symmetric monoidal structure in the target.
* `Proarrow.Optic.Action`: `runMonoidalOptic` connects a tensor-action optic's forward and
  backward passes into one computation.
* `Proarrow.Category.Instance.Circuit` and `Simulator`: typed digital circuits with clocked
  simulation and Verilog generation, plus an SMC counter demo.
  `toHypergraph` and `fromHypergraph` convert netlists to gate-labelled hypergraphs,
  checking drivers and cycles and preserving register state. `CircuitRewrite` batches
  local Boolean simplifications while preserving shared signals.
  Adds `DecidableIso ()` for the bit-wire sort.
* Wiki walkthroughs of the digital counter and parallel build examples, linked from the README.
* `Proarrow.Category.Instance.Diff`: `DIFF`, differentiable maps with their reverse derivatives
* SVG diagrams declare UTF-8 encoding for standalone viewers.
* `Proarrow.Squares`: orient data flow rightward, add matching horizontal/vertical helpers and pointwise evaluation,
  and explore optics as square programs.
* Applicative `Star (Prelude f)` effects now support `Prostrong TravFl`.
* `Proarrow.Object`: `withKnownAppend` and `withKnownAssoc`, the `KnownListOf` evidence of appended lists.
* `Proarrow.Testing`: `TestableType` and `TestingEqShow` for `Corep`.

## 0.3.0.0 -- 2026-10-10

* `Proarrow.Tools.Einsum`: `einsum @"ij,jk->ik" a b` on tensors in hypergraph categories.
* `Proarrow.Tools.SMC`: index notation for categories whose index types are `Frobenius`: `sumOver`
  binds a summed index, `delta` is the Kronecker delta, and `*^`/`^*` multiply by a scalar term.
* `Proarrow.Tools.SMC` no longer uses linear types: a variable used more than once is copied
  (`CocommutativeComonoid`) and an unused one is discarded (`Comonoid`). `with` takes two terms and
  `caseOf` the scrutinee and two branches, sharing the variables around them. `call` and `closed`
  are removed.
* `Proarrow.Tools.SMC` is split into multiple internal modules.
* `Proarrow.Category.Instance.DecoratedCospan`: `DECCOSPAN f`, cospans whose apex carries an
  `Alternative` decoration, a hypergraph category.
* `Proarrow.Category.Instance.Cospan`: `COSPAN k` is `DECCOSPAN` with the `Undecorated` decoration.
* `Proarrow.Category.Instance.OpenHypergraph`: open hypergraphs with typed wires.
* `Proarrow.Category.Monoidal.Hypergraph`: `Sized`, the size of an object (a dimension, a number of
  elements), which the read-back of open hypergraphs and `einsum` choose their contraction order by.
* `Proarrow.Category.Instance.TensorNetwork`: `TNET e`, matrices kept as tensor networks over lists of
  dimensions, a hypergraph category whose structure costs nothing; `einsum` in it contracts pairwise.
  `Scalar`, the entry types, with a contraction loop compiled for each, which hands matrix products of
  `Double`, `Float` and `Complex Double` entries to the system's BLAS with the new `blas` flag.
  Biproducts as direct sums, the dagger, distributivity and traces, as in `Mat`; entries in and out as
  storable vectors (`fromVector`, `toVector`) or lists of rows.
* `Proarrow.Category.Instance.FinHask`: `unionFind`, the representatives after joining pairs, used by the
  coequalizers of `FINHASK` and `FINSET`.
* `Proarrow.Optic.Iso`: `DecidableIso`, categories that decide whether two objects are isomorphic,
  with the isomorphism as an optic of any flavour; instances for `Mat`, `FinRel`, `SVG` and `DOT`.
* `Proarrow.Object`: `ListOf c xs`, a type-level list with the evidence `c` for each element as a
  value, with `KnownListOf`. It replaces the library's own list singletons:
  * `Strictified`: `SList` is removed; `sList` is a `ListOf Ob'`.
  * `Thin`: `FNil`/`FCons` are now `Nil`/`Cons`, and `HasFiniteDefault` is removed (`finite`
    defaults to `listOf`).
  * `Edges`: `ENil`/`ECons` are removed.
* `Proarrow.Object`: `SomeOf c`, a type with the evidence `c` known only at runtime, built with
  `Some @a`. In `Proarrow.Testing`, `Some k` is `SomeOf TestOb'`, and `MkSomeList` is replaced by
  `mkSomeList`.
* `Proarrow.Optic.Kaleidoscope`, `Proarrow.Optic.Grate`: kaleidoscopes and grates now need
  `CocommutativeComonoid m` instead of `Comonoid m`.
* `Proarrow.Category.Monoidal.Applicative`: `Alternative`'s superclass is `HasBinaryCoproducts j` and
  `Monoidal k` instead of `Distributive j`.
* `Proarrow.Optic.Traversal`: `fromTravVL` builds a `Traversal` from a Prelude traversal, with `Baz`
  as the witness.
* `Proarrow.Category.Monoidal.Distributive`: `Traversing`, a new component of
  `StrongDistributiveProfunctor`, and `Traversable (CorepStar t)`. Eliminating a traversal with an
  unbounded witness through the generic carrier no longer loops. The `Traversable` witness
  instances need `Distributive k` and `CopyDiscard k` instead of `Bicartesian k`.
* `Proarrow.Profunctor.Instance.Star`: `Traversable (Star (Prelude g))`;
  `Strong CoprodAction (Star f)` for any strong lax monoidal `f` and `Strong ProdAction (Star f)`
  for any functor on `Type`.
* `Proarrow.Tools.Diagrams.Svg`: the option `bendSpiders` draws a merge point followed by a discard
  point as a cap, and a unit point followed by a copy point as a cup; `slidePoints` moves unit and
  discard points next to what uses or makes their wire.
* `Proarrow.Category.Instance.Linear`: `CocommutativeComonoid (L (Ur a))` and
  `CocommutativeComonoid (L Bool)`.

## 0.2.0.0 -- 2026-10-04

* New `Proarrow.Tools.SMC`: linear HOAS for symmetric monoidal categories, with `do` notation,
  traces, duals, additives, and polarised System L inputs and outputs (`Consumer`, `Command`,
  `cut`, `cont`, `ret`, `classical`, the shifts `Up a = Not (Not a)` and `Dn` with `thunk` and
  `force`, and `recast` between type expressions for one object; a `do` bind of an `Up` runs it)
  over any dialogue category. With optimisation a compiled term is the category's own structure
  maps, composed.
* New `Proarrow.Category.Instance.Cps`: a closed symmetric monoidal category with a chosen answer
  object as a dialogue category, `Dual a = a ~~> r`. With `r = IO ()` this is call by push value;
  see the `Examples.Cbpv` test module. It is isomix exactly when `r` is the unit (`answerUnit`).
  `CPS r` inherits `HasParamNNO` from the underlying category.
* New `Proarrow.Category.Monoidal.Dialogue`, now the superclass of `StarAutonomous`: `Dual`,
  `dual`, `linDist`, `linDistInv`, `doubleNegInv`, `Par` and its functions, `DualF` and the
  related helpers move there, with their laws (`DialogueStructures`, `testDialogue`, witness
  `DialogueW`). `StarAutonomous` keeps `dualInv`, `doubleNeg` and `ExpSA`. Instances split
  accordingly. New: `tripleNeg` and `bindDual`.
* `Dialogue` now supports defining the tensorial pole at `Dual Unit` with
  `curryDual` and `applyDual`. `Pole k` gives the adjunction between
  `k` and its opposite. Added `uncurryDual` and `transpose`. Existing instances
  implementing `dual`, `linDist` and `linDistInv` remain supported. The free
  syntax replaces `Dual`, `LinDist` and `LinDistInv` arrow constructors with
  `CurryDual` and `ApplyDual`. The new `applyDual unit` law requires evaluation
  at `Unit` to equal the right unitor on `Dual Unit`.
* New `Proarrow.Category.Monoidal.IsoMix`: dialogue categories with `Dual Unit ≅ Unit`
  (`dualUnit`, `dualUnitInv`, `dualityCounit`). It is a superclass of `CompactClosed`, which
  loses `dualUnit` and `dualityCounit` and lists `StarAutonomous` itself. `LINEAR` is isomix.
* `Proarrow.Testing` has `check`, which fails with a message unless a condition holds.
* GHC 9.14 support
  * `Testable` no longer has the quantified superclass `forall a. (TestOb a) => Ob' a`.
    `obFromTestOb` is now a `Testable` method instead, defaulting to the identity when `TestOb` is
    `Ob`; instances with their own `TestOb` define it (usually `obFromTestOb r = r`), and calls
    take the kind first (`obFromTestOb @_ @a`). `testObFromOb` is the converse.
  * `Proarrow.Testing` has `withTestOb2Def`, `withTestObProdDef`, `withTestObCoprodDef`,
    `withTestObExpDef` and `withTestObDualDef`, the objecthood witnesses for when `TestOb` is `Ob`.
  * `Functor` no longer has the quantified superclass `forall a. Ob a => Ob' (f a)`: `withObF`
    gives `Ob (f a)`.
  * The associativity superclass of `Strictly` no longer asks for `Ob b` and `Ob c`.
* Fixed: in `LINEAR`, `doubleNeg`, `dualInv` and the par eliminators returned stale values when
  compiled with optimisation, because every call of `dn` shared one reference.
* Fixed: in the Int construction, the tensor of morphisms, the associators, `linDist`,
  `linDistInv` and `distribDual` looped forever. The Int construction over `FinRel` is now
  law-tested.

## 0.1.0.0 -- 2026-09-28

* First release
