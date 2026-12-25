# Revision history for proarrow

## Unreleased

### SMC and CCC

* `SMC.do` now binds coexpressions. Ordinary stacks use right strength
  at the computation endpoint. Binding a command at `Dn b` introduces a
  stack pattern at `b` and carries captured outputs on the right using
  `Strong RightTensor (Restricted (Coinduced p))`.
  Cobinding at `Dn` and `coLoop` insert `receive` for a stack or tuple of
  stacks, dual to the implicit `give` in computation binds and `loop`.

* `Proarrow.Category.Monoidal.Chirality` associates a negation equivalence
  with a shift adjunction. `Neg` and `CoNeg` now work across both categories
  of a chirality. The dialogue interpretation uses `Chirality Pole`.
  `Chirality adj` requires both `Freyd (Induced adj)` and `Freyd (Coinduced adj)`.
  `carryV` and `carryC` derive their respective strengths from port movement.
* `Chirality adj` gives `Dialogue`, `Closed` and `StarAutonomous` for
  `DUPLOID adj`. The internal hom uses `ExpSA` with polarity-reversing
  negation. The existing restriction on associativity still applies.
* All SMC formulas and sequents use `p :: Model c v`, shorthand for
  `KLEISLI c +-> KLEISLI v`. The two promonads determine the base
  categories. `Atom` embeds a plain object on either side. `Shift` and
  `Negate` each change polarity. Their directional names are now type
  aliases. Import them separately from the constructors, as in
  `import Proarrow.Tools.SMC (SYN (..), type F, type G, Up, Dn, Neg, CoNeg)`.
  Each alias must be fully applied. An argument like `@(Up _)` still works.
  The contexts, pattern wiring and shifts use those same objects.
  For an ordinary profunctor `q`, use `Plain q`. For polymorphic helpers
  with one ordinary endpoint, use `p :: Model cc Id` or `p :: Model Id vv`.
  Ordinary endpoints use `KLEISLI Id`. Import `Id (..)` from
  `Proarrow.Profunctor.Instance.Identity`. For positive inputs and results,
  `toSMC` now abbreviates `unId $ runExpr @(Plain Id)`. Use `toSMC1` when
  both endpoints are embedded by `F`.
  Use `plain f` to embed an ordinary command and `unPlain` to recover it.
* `ViaForget q` puts a promonad on the stack side and `ViaFree q`
  puts it on the value side. Use the matching patterns
  `ViaForget f` and `ViaFree f` to wrap or extract a command `f :: q a b`.
* **Breaking**. Ordinary SMC and CCC use the identity interpretation.
  Use `toPole` or `toPole1` for dialogue programs that previously used
  `toSMC` or `toSMC1`, and `unitV` for the unit in that model.
  `Term` is a positive `Expr @(Plain Id)`. In `toSMC`, use `x <- c -$ unit`
  for a standalone constant. Use `procId` for `rec` and `loop` in a traced
  category. It runs `proc` at `Id` and unwraps the resulting base arrow.
* `runClosed` indexes a closed command through
  `Representable (Restricted p)`, including the value endpoint in the result.
* **Breaking**. SMC interprets `:->` and `:->>` as Freyd exponentials.
  The result carries the selected endpoint's representation. Dually,
  `:<-` and `:<<-` take the corepresentation of the first operand.
  The interpretation is unchanged at an identity endpoint.
* `lam` now works with any representable value promonad in a right closed
  category. Its first two visible type arguments are the argument and
  result formulas, as in `lam @(F a) @(F b)`. Application with `(!)` runs
  the body after pairing the function and argument. Use `F (a ~~> b)`
  for a pure embedded function at an effectful endpoint.
* CCC uses the positive fragment of `toSMC` over `PROD k` and shares SMC’s
  `POS`, `Context`, `Term`, `unit`, `recast` and `lam`. Both modules drop `Ctx k`.
  Use `[(Nat, POS k)]` for an explicit ordinary context kind, or let the
  formula in `Term d g a` determine it. For an explicit argument
  formula, write `lam @(F a)` in place of `lam @_ @_ @(F a)`.
* SMC exports `Reindex` in place of `Wires` and `Atoms`. The source and
  target contexts determine the models. Use `value` to lift an ordinary
  `Term` into another model with the same value category.
* Function application and index notation support effectful value arrows.
  `(!)`, `delta`, `(*^)` and `(^*)` pair their operands in the same order as
  `(**)`. They require `Promonad vv` and `PremonoidalProfunctor vv`.
  The scalar operators obtain object evidence from the expression, so
  neither requires `KnownObj a`. `sumOver` now binds the monoid unit
  with ordinary SMC bind, requiring `Promonad vv` and the corresponding
  `Bind` instance.
* Logical negation now uses `Negation (Restricted p)`, including for models
  with effectful endpoints. The shifts `Up` and `Dn` still use `p` directly.
  At `Plain q` the negation reduces to `Negation q`.
* With `Chirality (Restricted p)`, use `lamC` and `applyC` to abstract
  and supply a value argument to a computation of type `Neg a :## b`.
  Application uses the strength of the value promonad to carry captured inputs.
  When no outputs remain, `cont` and `cut` work directly with `Neg a` and
  commands of type `Bottom`.
* Removed the SMC aliases `Consumer d g a` and `Command d g`. Use
  `Expr d g (Neg a)` and `Expr d g Bottom`, respectively.
* `mu` binds a stack pattern without requiring `Chirality`. Use
  `k <| m` to send a computation to a stack. For a first-class
  covalue use `doubleNegC (cont body)` and `cutN m k` instead.
  `(##)` pairs covalues using the lax monoidal structure of negation.
  This requires `KnownObj` for both formulas, including at `Plain Pole`.
  `doubleNegV` and `doubleNegC` eliminate logical double negation on each
  side. Their inverses are `doubleNegInvV` and `doubleNegInvC`. The first
  visible type argument of all four functions is now the model, e.g. `@(Plain q)`.
* SMC's `(-<)` changes from `infixr 0` to `infixr 2` so it binds more
  tightly than both `<|` and `|>`. For a command of `Plain p` returning
  `b`, use `liftExpr @(Up b) (plain f) x`.
* `Proarrow.Tools.SMC.Examples` demonstrates CBPV with Boolean state and
  continuation-based search. Try `index (twice flipBit) () False` and
  `index (twice both) () (: [])` to compare the two interpretations.
* `liftExpr` (formerly `liftAs`) postcomposes an expression and `liftCoexpr`
  precomposes a coexpression with a value morphism, profunctor arrow or
  computation morphism. Both take the new formula first. `contraLiftAs`
  uses negation to reverse an arrow inside an expression. Reversing a
  base map now requires the destination endpoint to be a promonad.
  `ContraArrow`, `contraLiftAs` and `(##)` live in `SMC.Internal.Dialogue`.
* SMC adds `append` and `empty` for stacks, dual to `dup` and `drop` for
  values. Explicit `append` preserves input order and requires only a
  monoid. Sharing a covariable still requires a commutative monoid.
* SMC adds `(>>)` for bare statements in qualified `do`. Unit, tuples and
  pure constants can be used directly in arguments and binder results.
  `Bind m t cont r` drops its leading profunctor parameter. Tuple binds
  infer the interpretation from the whole tuple, so a pure constant can
  precede a term without selecting `Pole`.
* `liftExpr` and `liftCoexpr` now accept effectful endpoint arrows directly.
  Both compose in `Collage` and embed pure maps with `arr`. Lifting a pure
  value or stack map requires `Promonad vv` or `Promonad cc` respectively,
  including with `(-$)` and `($-)`. Commands still require no promonad on `p`.
  Internally, `AsArrow` adapts the supplied map to the native morphism and
  `IsArrow` injects it into the collage. Commands must match exactly even
  when the value and computation categories coincide.
* In `Proarrow.Tools.SMC.Internal.Sequent`, `Judgement` stores a value arrow
  (P to P), a command of `Restricted p` (P to N), or a stack (N to N). Values and
  stacks can carry the effects of their respective categories.
  `Sequent p d g delta` has two open interfaces. An `Expr` has a single
  focused output and a `Coexpr` has a single focused input.
  A `Coexpr` with a negative input is a stack.
  `Arrow` wraps `Collage` with patterns `Value`, `Command` and `Stack`.
  The bidirectional `Sequent` pattern still accepts the underlying morphism.
  `IsArrow` now takes the arrow type. Its associated type `Native (Arrow p i j)`
  determines the morphism used by this pattern, `runExpr` and `runCoexpr`.
  Values, commands and stacks share the profunctor instances. This lets
  closure and coclosure use the same interpretation at either polarity.
  The internal `reindexTerm` changes the
  interfaces and depth while preserving the model, polarities and endpoint
  objects. It replaces the expression-specific `Denote` alias.
* `collageUniv` now works at any optic constraint, including its previous
  `Iso'` type. This keeps the collage independent of the SMC-based optics.
* `plug f k` checks that the sequent interfaces match. Composition in the
  collage requires `Profunctor p` even for two values or two stacks.
  Value binds, stack binds and `caseOf` use the same `compose` operation on
  `Arrow` as `plug` does.
  Write `f |> k` or `k <| f` to connect an expression
  and a coexpression at either polarity. Both operators accept tuples.
  **Breaking change.** SMC now exports both operators from the collage.
  For a dialogue consumer `k`, replace `x |> k` with `cut k x`.
* In open commands, use `x <- SMC.output f` to bind the returned value
  of an `Out` or `k <- SMC.input g` to bind the stack of an `In`.
  The focus has no port id. Pair open commands with `(**)` to merge
  their inputs and collect their outputs, including shared covariables.
* **Breaking:** Replace `(x, k) <- produce` with `(x, k) <- create` for the
  compact-closed dual pair. Its counterpart is still `annihilate`.
  In an open command, `x <- produce \next -> ...` introduces a fresh
  output and binds the returned value. Dually, `k <- consume \q -> ...`
  introduces a fresh input and binds the stack.
* `Proarrow.Tools.SMC.Internal.Pattern` exports the sequent binders
  `muTilde` and `mu`. Both use `Match` for tuples and units. Positive
  patterns supply pure values and negative patterns supply pure stacks.
  Neither binder needs symmetry to expose a port.
  `mu` no longer requires `Representable p`. Use `(**)` to tensor
  stacks, `give` to return a value as a computation and `receive` to feed a
  suspended computation to a stack or tuple of stacks. Like `give`,
  `receive` can be used at any depth.
* In `Proarrow.Tools.SMC.Internal.Sequent`,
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
* `SYN p s` indexes formulas by the interpreting profunctor and
  polarity (`P` or `N` from `SIDE`). `V` and `C` specialise `Interp` to positive
  and negative formulas. `Interp` now distributes over tensor, internal hom,
  products and coproducts even when the polarity is abstract. `KnownObj I`
  on either side only needs a category with object evidence for its unit.
  `POS k` and `NEG k` both use `k`. Use `DialogueForm k P` and
  `DialogueForm k N` for the previous interpretation in `k` and `OPPOSITE k`.
* `Neg` and `CoNeg` express logical negation. `Up` and `Dn` shift between values
  and computations. For negative `b`,
  `thunk` turns a computation at `b` into a value at `Dn b`.
* `I`, `:**`, `:->`, `:->>`, `:<-`, `:<<-`, `Top`, `:&&`, `Zero` and `:||` work at either polarity.
  `OpSyn` exchanges right closure with left coclosure and left closure with
  right coclosure without requiring symmetry.
  `Bottom` and `:##` name the negative tensor unit and tensor. `with` builds products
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
  output. SMC, Kleisli and Duploid use both operations.
* `runCoexpr @p @a @b` binds an output pattern at `b`. A positive input
  gives a command of `Restricted p` and a negative input gives a stack arrow.
* `runExpr1 @p` abbreviates `runExpr @p @(F _) @(F _)` for value morphisms.
* `runExpr @p @a` compiles a polarised body with input pattern at `a`.
  Positive results give morphisms in the value category and negative results
  give arrows of `Restricted p`. Both `runExpr` and `give` accept tuples of values, as in
  `\(x, y) -> (y, x)` and `\(x, y) -> give (y, x)`. A tuple of values can also
  be bound directly in `SMC.do`, preserving the formulas of stored computations.
* Use `value` to embed a wire at `F` in another
  interpretation. After binding a computation at `Up a`, the continuation can
  return a value, `()` or a tuple directly. SMC inserts `give` for positive
  results and passes negative results through unchanged. Use `thunk` and
  `force` to suspend and resume computations. A bound suspension can be
  forced again under later binders without adjusting its depth by hand.
* Added `OpModel`, `OpSyn`, `Mirrored` and `opSequent` to SMC. Turning a command
  around exchanges the endpoint promonads, preserves port ids and
  exchanges positive and negative cuts. `Mirrored` applies `OpSyn` to each
  formula, so shifts, negations and connectives remain visible after rotation.
  `withOpSyn` derives `KnownObj (OpSyn a)` from `KnownObj a` at either polarity.
  Object evidence for shifts now requires both endpoint promonads and
  object evidence for negation requires an adjoint equivalence.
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
  Internal code that derives `Unmerge` with an abstract polarity `s`
  may need `Mirrorable v c s`. This equality reduces at both `P` and `N`.
  Removed the unused `HeadId` family from `Proarrow.Tools.SMC.Internal.Context`.
* `(**)` pairs expressions, stacks and open commands. The input and
  output interfaces determine how to combine each side independently.
  `ToExpr` is now a constraint synonym for the
  expression case of `Assemble`. Use `assemble` for both expressions and
  coexpressions. The `BuildTuple`
  and `Tuple` constraints have been removed. Use `ToExpr t d g a` for
  a tuple of terms at depth `d` with context `g` and result formula `a`.
  Kleisli computation tuples run left to right using strength, even when
  `p` has a different tensor order or lacks a `MonoidalProfunctor` instance.
  SMC uses `premon` to pair values, commands and stacks. For commands,
  `Restricted` delegates to the original profunctor.
  Computation binds preserve shifts and tensor patterns when the result
  object equals the corresponding `Up` object. Other results can bind
  when their object determines an embedded return value, including
  `G a` and negative products in the Kleisli interpretation.
  Dually, a cobind in `ViaFree` can bind `F a` as a stack at `G a`.
  `(**)` accepts coexpressions of either input polarity. Both binders
  preserve nested tensor patterns when the shifted objects agree.
  In result annotations use `Up a :** Up b` for two tensored actions.
  Use `(**)` or tuple syntax in place of `pair`. Both use the same tensor.
  Bind computations first to sequence them or mix their results with values.
  For example, replace `f -< (x, g -< y)` with a bind for `z <- g -< y`
  followed by `f -< (x, z)`.
* `liftUp` and `liftDn` apply shifted arrows through corepresentability
  and representability respectively. In `ViaFree p`, use `k >- f` to feed
  the result of a promonad arrow to a stack.
* `f -< x` now always produces a computation `Up (F b)` via `liftUp`.
  Use `lift @(F b :** F u) h (a, u)` for a structured result.
  Dually, `k >- f` uses `liftDn` and expects `Dn (G a)`. Both accept
  base arrows through `arr`, so `procId` can use `f -< x` directly.
  For pure applications in `toSMC`, replace `f -< x` with `f -$ x`
  and `lift` with `liftExpr`. The pure stack counterpart is `k $- f`.
  The assembled input and result now determine the model together.
  A corepresentable model can also accept a stack arrow between shifted
  values. This lets `(-<)` apply a rotated value arrow in `OpModel p`.
  Bare binds `x <- f` now apply an arrow of `cc` to the shifted unit
  through `f -< ()`, including in `rec`. For a base arrow, write
  `x <- f -< ()` to insert `arr`.
  With only constants as inputs and an ambiguous result, specify the
  model on the formula, for example `liftExpr @(F b :: POS k) f c`. Use
  `liftExpr` to specify the full result including its polarity.
  A positive formula selects a value morphism and a negative formula
  selects a profunctor arrow.
  `assemble` accepts `Unit ~> b` as a value and `a ~> Unit` as a stack.
  If the result leaves the side ambiguous, use `assemble @_ @P` or
  `assemble @_ @N`. Use `operation` for a closed computation.
* `proc` now specialises `runExpr` to `ViaForget p`. It inserts `give` for
  values and accepts any computation denoting the requested Kleisli object.
  Computation binds carry captured values with the strength of the induced promonad.
  GHC now rejects unsupported `Up` binds such as those in `ViaFree ReadBit` that
  previously looped through the fallback instance.
  For a polymorphic promonad, use `Strong Tensor p` in place of
  `MonoidalProfunctor p` for binds and feedback. Pairing computations uses `Freyd p` for effect order.
  `SMC.do` supports bare CBPV statements. Ordinary unit binds now follow
  statement order even if the tensor of `p` runs effects in reverse.
* `loop` closes the right wire with `Costrong RightTensor (Restricted (Induced p))`.
  Dually, `coLoop @u @a` binds a feedback output on the left using
  `Costrong Tensor (Restricted (Coinduced p))`. Neither requires symmetry.
  Symmetric models can derive either direction from the other with
  `trace` or `traceL` in `Proarrow.Category.Monoidal.Strength`.
* Recursive `do` uses `Costrong Tensor (Restricted (Induced p))` for feedback on the left.
  Recursive blocks also use the corresponding strength to run the continuation.
  At `Plain q` these come from `Induced q`. Existing `proc`
  programs inherit both operations from their promonad. A `rec` block
  that uses none of its own bindings runs directly, avoiding a loop
  through the unit in lazy models.
* Ordinary computation binds can use models with effectful value arrows.
  `thenOpen` takes an arrow of `Restricted (Induced p)` and a continuation
  of `Restricted p`. A positive cut supplies the required left strength
  with no residual output. The dual negative cut supplies right strength
  for `Restricted (Coinduced p)`. Where an endpoint supplies strength
  directly, it must agree with the cut-derived strength.
  Bind and cobind now share `thenClosed` through `p` and `Op p` respectively.
  This removes the internal helpers `lmapV` and `rmapC`.
  See [SMC on one page](SMC.md) and the
  [API inventory](SMC-API.md).

### Adjunctions and profunctors

* `Proarrow.Category.Monoidal.Cut` adds `PositiveCut p` and
  `NegativeCut p` for profunctors between monoidal categories.
  The identities are `var :: p a (CutUp p a)` and `covar :: p (CutDn p b) b`.
  `cutP` and `cutN` connect the first output of the producer to the last
  input of the consumer. Residual ports use the base tensors, with the
  consumer on the left. Ordered cuts still run the producer first.
  SMC cuts at `Restricted p`, where `CutUp` and `CutDn` use the shifts
  `UpAt` and `DnAt` of the original model `p`.
  Internal SMC variables and covariables use the cut identities. `give` and
  `receive` still work with corepresentability and representability alone.
  For `Freyd q`, use `ViaForget q` for positive cut and
  `ViaFree q` for negative cut. Both use `orderedCut`.
  For ordinary endpoints use `Plain p`, including for
  `Id`, functions, `Costar ((,) s)`, `Pole` and `PairingP`.
  The action interfaces `PositiveAction t p` and `NegativeAction t p`
  remain available via `cutWithP` and `cutWithN`. The law suites `testPositiveCut`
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
* An interaction combinator example compiles SMC terms to open hypergraphs through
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
