# Revision history for proarrow

## Unreleased

* **Breaking**. [`Proarrow.Tools.Sequent`](src/Proarrow/Tools/Sequent.hs) replaces `Proarrow.Tools.SMC`.
  Use `runSqt` and `runSqt1` for ordinary morphisms, `(-<)` for value arrows
  and `Proarrow.Tools.Kleisli.proc` with `Kleisli f -$ x` for promonads.
  `runExpr` and `runCoexpr` support polarised programs with variables and
  covariables. Supply the model after the formulas when needed, as in
  `runExpr @a @b @p` or `runCoexpr @a @b @p`. Use `runExpr1` and `runCoexpr1`
  for embedded objects. The closed runners `runClosedExpr` and `runClosedCoexpr`
  interpret computations and consumers introduced by `operation` and `cooperation`.
  Use `connect f x k` to wire a profunctor arrow between a value and a stack.
  `ToExpr` and `ToCoexpr` describe tuple assembly on each side.
  `Thunk a` abbreviates `Dn (Up a)` and `CoThunk b` abbreviates `Up (Dn b)`.
  In `Sqt.do`, bind an `Out` or `In` directly to cut against a command.
  Use `mu` to name outputs and `muTilde` to name inputs.
  `opJudgement` rotates open and focused judgements into `OpModel`, and
  `unopJudgement` restores the original interfaces.
  Use `colam` and `coapply` for the stack duals of `lam` and `(!)` in a
  left coclosed category. Use `onLeft`, `onRight` and `coCase` for the stack
  duals of `exl`, `exr` and `caseOf`. The `Product` constraint lets `coCase`
  match both `a :&& b` and `G (x && y)`.
  Use `plug` with `injectLeft`, `injectRight`, `projectLeft`, `projectRight`,
  `fromZero` and `toTop` at either end of a judgement. The stack operations
  `onFst`, `onSnd`, `onZero` and `onTop` complement `inl`, `inr`, `absorb` and `absurd`.
  All four additive unit operations accept tuples. With distributivity on the
  corresponding side, `fromZero` and `toTop` also work directly with tensors
  containing `Zero` and `Top`, respectively.
  A computation returning a value has type `Expr sc d g (Up a)`.
  Connect a `Morphism` with `plug` and use `closed` to reuse a
  judgement without free ports at any depth. Runners enforce fresh scopes.
  When an unused port requires a missing instance, look for `UnusedPort`
  in GHC's error context to find its id, formula and a hint.
  Tuple patterns, constants, bare statements and feedback work with qualified `do`.
  `asStack` and `asConsumer` convert between a consumer of `a` and a stack
  for `Up a` while preserving the open outputs.
  Open commands in a block combine with `(**)`. Use `skip` for the empty
  command and `for_` to repeat a command over a Haskell collection using
  the same ports each time.
  [Sequent examples](src/Proarrow/Tools/Sequent/Examples.hs) show how to
  keep ports open across a cut. `checkout (tea, cake)` sends two payments
  to one covariable while keeping the receipts separate.
  The [duoidal model](test/Examples/Sequent/DuoidalCuts.hs) combines parallel
  inputs with ordered outputs.
* `Proarrow.Profunctor.Recursive` provides `fixP` for recursive definitions of
  functions and natural transformations between profunctors. The
  [`Fin` minimum from Poly](test/Examples/Sequent/Fin.hs) uses `fixP` with `runExpr`.
* `Proarrow.Tools.KnuthBendix`: typed path completion with inferred or explicit
  generator keys, interreduction, indexed overlaps and limits.
  Incremental normalisation supports `Paths.Rewrite`; completion compiles a
  prefix matcher with integer dispatch. Indexed normal-form automata enumerate
  hom-sets, count arrows in both directions and detect infinity.
  Searches find initial and terminal objects, binary (co)products,
  (co)equalizers, pullbacks and pushouts. Cancellation checks detect epic
  and monic arrows and find epi–mono factorisations.
  `NormalForms.renderDot` plots the automaton for a chosen hom-set.
  Examples cover a codec, an infinite induced action, finite-set pushouts
  and bounded presentations of Simplex and FinSet with shared monoid diagrams.
  A finite-relations example encodes commutative ports as unordered legs and
  normalises diagrams using either reachability or distributivity and the
  special law. The matrix example uses the same distributivity to count paths
  over the natural numbers.
* `Simplex` supports equalizers, coequalizers, epi–mono factorisation, `Comonoid Z`
  and `Sized`.
* `Proarrow.Category.Instance.Bimonoid`: the walking bimonoid with ordered-path
  normal forms, a dagger and a zero object.
* `Paths.path` builds raw paths from a variadic list of typed generators.
* `Paths.EqGen` compares both endpoints through equality of their promoted pairs.
  `Paths.SomeGenerator` hides the endpoints and compares generators through
  `EqGen`. Normal-form enumeration uses `ReflectedGenerator` with the shared
  `SomeGenerator` constructor to retain endpoint evidence.
* `Proarrow.Tools.HypergraphRewrite`: open and closed graph rewriting with compatible
  batches, indexed matching, parameters and bounded normalisation. Whole-arrow captures
  support reuse, copying and deletion; Write oriented rules as `lhs ==> rhs`.
* `Proarrow.Tools.HypergraphRewrite.Completion`: bounded Knuth–Bendix-style
  completion and interreduction for string diagrams and open hypergraphs.
  Discover and orient overlaps at literal or opaque boundary extensions and
  across repeated or nested whole-arrow captures, with symbolic sorts and
  bounded completion via `completeSubgraphs`.
* An interaction combinator example compiles Sequent terms to open hypergraphs
  through `IntConstruction`, with package copying and erasing and a captured
  closure that is used twice.
* `Proarrow.Tools.HypergraphRewrite.Laws`: instantiate named categorical laws as
  hypergraph rewrite rules.
* `Proarrow.Tools.HypergraphRewrite.Free`: compile `FREE` syntax and `Laws` into graph rules
  with inferred object parameters. Examples cover products, coproducts, initial
  and terminal objects, closed, compact-closed and distributive laws, circuit
  optimisation and ZX simplification. The typed round trip returns a `FREE`
  term for folding after (co)product, initial, terminal, closed, distributive,
  or trace rewrites. `freeCompletionOptions` configures completion for
  law rules and schematic rules supplied with `freeTermRule`.
  `simplifyFreeDefault` uses the term's declared law set and `EqGen` equality.
  It tries bounded completion first, keeps any learned rules if completion
  stops early, and then applies up to 1024 rewrite steps.
  `renderFreeRule` and `renderLearnedFreeLaws` display schematic rules as
  Haskell-style equations.
* Orient category identities, tensor interchange, inverse-unitor naturality,
  dual composition, tensor copying and discarding, monoid units, comonoid
  counits, (co)commutativity and Frobenius laws toward simplification.
* `LawBody`, `PureLawBody` and `BijectionBody` now quantify over six objects.
  Interpreters applying the object parameters explicitly need one more
  type argument. Tensor interchange, both associator naturality laws and
  curry naturality now allow independent arrow types under their existing names.
* Product, coproduct and bijection laws simplify left-to-right; monoidal laws include
  tensor/unitor coherence. The examples learn pairing and copairing fusion from
  the forward laws, rechecking overlaps after each addition.
* `FREE` supports `TracedStructures`. Trace naturality and superposing move
  maps outside feedback, and yanking reduces a traced swap to identity.
* `HasStructure` supports applicative folding and operation comparison; `Free.foldA`
  adds effectful interpretation; `structureChildren` enumerates immediate children.
  Instances can supply `rebuildStructure` for schematic replacements and
  `recoverStructureObject` for fresh wire sorts. `simplifyFree` collects the
  object formers from the free signature through `FreeObjectFormers`.
  `IsFreeOb` records `Lower (Rep Embed) a ~ a` and conditionally supplies `Typeable`
  evidence through `withTypeableFreeOb`. Its object constituents are available
  through `freeObChildren`.
  `Elem` exposes membership evidence; `fromAll` is standalone.
* Binary products in `KLEISLI p` require only binary products in the base
  category and `Comonad p`. Dually, binary coproducts require binary
  coproducts in the base and `Monad p`.
* `CPS r` inherits `HasParamNNO` from its base category.
* `REV` inherits initial and terminal objects, binary products and binary
  coproducts with their original factor order. `Rev p` inherits
  representability and corepresentability from `p`. `Prod p` now inherits
  corepresentability too.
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
* **Breaking**. `Pole` infers its category. Replace `Pole k a b` with `Pole a b`
  and use `Pole @k` to specify the category explicitly.
* **Breaking**. Use `dual` for plain transposition. Replacing `Mat.transpose`
  with `dual` requires `Num` on the entries. To replace `ZX.transpose`, wrap
  the sparse matrix in `ZX` first, which requires `KnownNat` for both dimensions.
  For complex matrices, `dagger` still conjugates the entries as well.
* **Breaking**. `Premonoidal` is the new superclass of `Monoidal`.
  Move `Unit`, type `(**)`, `withOb2`, the unitors and associators to
  `instance Premonoidal k` and keep an empty `instance Monoidal k`.
  Import `Premonoidal (..)` for the moved methods and associated types.
  The new methods `wireLeft` and `wireRight` default to the monoidal
  tensor. `first` and `second` now need only `Premonoidal`.
* **Breaking**. `Freyd p` gives `Premonoidal (KLEISLI p)`. Sequent's `(**)`,
  `skip` and `for_` now support commands with empty contexts in both
  `KleisliFree p` and `KleisliForget p`, including ordered effects.
  `Monoidal (KLEISLI p)` additionally requires `CommutativePromonad p`.
  Use `testCommutativePromonad` to check
  that pairing preserves identities and satisfies interchange. Instances
  include `Writer` with a commutative log monoid and `Reader` with a
  cocommutative environment comonoid. For ordered effects use `premon` from `Freyd`.
  `KL` also lifts monoids and commutative monoids via `arr`.
* **Breaking**. `KLEISLI (Cont r)` loses its tensor, closure, `Dialogue`
  and `StarAutonomous` instances. The first continuation to abort determines
  the answer, so interchange fails. Coproducts and the coclosure on
  `COPROD (KLEISLI (Cont r))` remain available. Use `CPS r` for dialogue.
* **Breaking**. `StrongMonoidalRep` and `StrongMonoidalCorep` are now opt-in
  classes. The lax and oplax comparisons must be mutual inverses at the unit
  and tensor. These laws give `CommutativePromonad` for `AdjComonad` and
  `AdjMonad`, respectively.
* **Breaking**. `RepCostar p` and `CorepStar p` no longer get blanket
  `MonoidalProfunctor` instances from cartesian and cocartesian structure.
  Explicit instances can use `unpar0RepCartesian` and `unparRepCartesian`,
  or `par0CorepCocartesian` and `parCorepCocartesian`. `Id` preserves
  any monoidal tensor, and `Op` exchanges the two strong monoidal classes.
* **Breaking**. `AdjMonad` and `AdjComonad` are now datatypes. 
* `PairingP p r` combines two inputs for a command in `p` with answer `r`.
  `Chirality` moves ports between inputs and outputs via a strong monoidal
  negation equivalence. `testChirality_` checks the inverse laws, naturality
  and coherence with the unit and tensor.
  Both `PairingP` and `Pole` support `Chirality` and induced `Freyd` instances.
* **Breaking**. Tensor in `DUPLOID adj` now requires `Freyd (AdjMonad adj)`
  and sequences effects left to right. Interchange can fail. With chirality
  and symmetric tensors, duploids gain `Dialogue`, both closures and
  `StarAutonomous`.
* `PositiveCut` and `NegativeCut` connect commands with open inputs and outputs.
  `testPositiveCut` and `testNegativeCut` check their laws, including agreement
  with `bindP` and `bindN`.
* **Breaking**. `premon` and `preone` are methods of `Freyd` in
  `Proarrow.Category.Monoidal.Strength`. The two strengths must commute
  and preserve identity and composition. The defaults sequence `premon`
  left to right and use the identity at the unit for `preone`.
  Check these laws with `testFreyd` or `testFreyd_`.
* **Breaking**. `first'` uses `Strong RightTensor p`. Use `firstViaSwap`
  for the old implementation via symmetry. `second'` requires only
  `Strong Tensor p`. Accordingly, `day2comp` uses right strength on the
  first profunctor and left strength on the second. `secondViaSwap`
  derives left strength from right strength and symmetry.
* **Breaking**. `FromProfunctor` uses `Freyd` for its `Arrow` instances
  and implements `(***)` with `premon`. The `Promonad` instances for
  `ReaderT` and `WriterT` now require `Freyd` on the underlying promonad.
  The `StateT` instance no longer requires strength.
* **Breaking**. `TracedMonoidal` now requires an explicit instance asserting
  yanking and agreement of both traces under symmetry. `LeftTraced` and
  `RightTraced` follow automatically from monoidality and costrength of the
  hom for `Tensor` and `RightTensor` respectively. Use `leftTrace` and
  `rightTrace` for direct feedback without symmetry. Value and stack `rec`
  now trace on the same side as `loop` and `coLoop` respectively.
* `traceL` derives left feedback from right costrength and symmetry, dual
  to `trace`. Functions, `Free` with trace, `Arr` with `ArrowLoop`, and
  `Star (Prelude m)` and `Control.Arrow.Kleisli m` with `MonadFix m`
  support right feedback.
* `RightTensor` in `Proarrow.Category.Monoidal.Rev` acts by tensoring on the
  right, using `REV` to compose actions without requiring symmetry.
  Functions, `Writer` and `WriterT` support both tensor strengths.
* Fixed `(**)` for `Writer` and `WriterT` to append the left log before the
  right log, matching monadic sequencing. This changes the result for
  noncommutative log monoids.
* `Cartesian` and `Semicartesian` use explicit coherence maps with identity defaults.
* `Sub` lifts `ThinProfunctor`; typeable equality subcategories support `DecidableIso`.
  Equality instances avoid recursive superclass dictionaries.
* `ZX` matrix composition joins entries by their shared index, avoiding Cartesian scans.
* `FinHask.unionFind` now uses `union-find-array` and requires `Enum` instead of `Ord`.
  Use compact indices; representatives may change. `FINHASK` objects still need no `Enum`.
* `Proarrow.Category.Instance.OpenGame`: open games over a copy/discard category,
  with monoidal-lens play, finite strategy catalogues, sequential composition,
  parallel tensor, and context-dependent best-response diagnostics. Deterministic
  and Bayesian examples include mixed strategies, private signals, and cached auctions.
  Bayesian law tests use smaller objects and ten samples per law, retaining the focused examples.
* `Proarrow.Optic.TensorOps`: `firstOptic`, `tensorOptic`, `strengthBackward`,
  `mapContinuation`, and `retainView`.
* `Proarrow.Optic.Action` exposes `MonoidalOptic` and `monoidalOptic`.
* `Proarrow.Testing.Laws.Run`: `testLawsWithOptions` configures falsify options for each law.
* `Proarrow.Promonad.Pure`: `WithPure p` separates base morphisms from effects,
  combining pure maps before interpretation. Supports monoidal tensor and
  profunctor strength, with `liftWithPure` and `lowerWithPure` for conversion.
* `Proarrow.Promonad.Free` now contains `FreePromonad`.
* `Proarrow.Category.Monoidal.Strictified`: records `Identity` arrows, eliminating
  identity compositions and tensors with the empty identity. `Str` remains a total
  construction/matching pattern, and `unStr` exposes the underlying arrow.
* `Proarrow.Profunctor.Instance.Coproduct`: `Sum` is the pointwise coproduct of
  represented functors, distinct from the value-level profunctor coproduct `(:+:)`.
* `Proarrow.Profunctor.Representable`: canonical wrapper isomorphisms `wrapRepresentable` /
  `unwrapRepresentable` and `wrapCorepresentable` / `unwrapCorepresentable`, cancelling the
  double encodings through `CorepStar` and `RepCostar`.
* `Proarrow.Category.Instance.Product`: `interchange` and `interchangeInv` distribute composition
  over componentwise products.
* `Proarrow.Squares`: `mapSq` lifts transformations of profunctor maps to squares with new boundaries;
  `hCombineCorep` and `hSplitCorep` compose and split corepresenting functor paths.
  `hReencode` converts equivalent functor paths with equal object actions, using `SameRep`.
  `parallel` combines singleton boundaries over product categories, while `hParallel` combines
  natural-transformation squares with empty loose boundaries.
* `Proarrow.Squares.BinaryProduct` and `Proarrow.Squares.BinaryCoproduct`: projection cones
  and injection cocones with universal pairing and copairing, as direct specializations of
  codiagonal-weighted (co)limits. `fst`/`snd` and `lft`/`rgt` restrict those cones and cocones
  along the indexing functors `Lft` and `Rgt`; encoding conversions stay internal.
* `Proarrow.Squares.Initial` and `Proarrow.Squares.Terminal`: empty cocones and cones with
  their universal factorizations, specializing empty-functor-weighted (co)limits.
  The companion of `Constant '()` is corepresentable when the domain has an initial object,
  and its conjoint is representable when the domain has a terminal object.
* `Proarrow.Squares.Kan`: evaluation and universal-property squares for profunctor Ran and Rift,
  and pointwise Ran, Lan, Rift and Lift with entirely horizontal functor boundaries.
* `Proarrow.Squares.Limit`: weighted limit and colimit squares with arbitrary vertical
  profunctor weights, sharing the corepresentable mating operations with pointwise Kan extensions.
  `coneAt` and `coconeAt` extract components along sections of a weight, including from
  cones and cocones without a universal property.
  Right adjoint preservation of weighted limits, left adjoint preservation of weighted colimits,
  and their inverses are derived by composing squares.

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
