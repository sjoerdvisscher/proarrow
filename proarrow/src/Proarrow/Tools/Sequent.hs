-- | A HOAS front end for building morphisms in monoidal categories, with
-- "Proarrow.Tools.CCC" as its cartesian specialization. It grows with the structure of the target: traces,
-- duals, additives, and the polarised System L reading of inputs and outputs in a dialogue
-- category. An 'Expr' is indexed by its context, the variables it uses, so a variable is the
-- identity on its own type. Terms combine by merging their contexts, which reorders wires. A
-- variable used exactly once needs nothing more. One that two terms both use is copied, which needs
-- a 'Proarrow.Monoid.CocommutativeComonoid' on its type, and one that its binder's body does not use is discarded,
-- which needs a 'Proarrow.Monoid.Comonoid'. So the types ask for copying and discarding only where a term does it.
--
-- 'runSqt' accepts a value or a computation returning that value. Both
-- give a base arrow in the identity model. Its variables
-- have type @'Term' sc d g a@. "Proarrow.Tools.Kleisli" runs a promonad program.
-- A helper on embedded values can accept @'Expr' sc d g ('F' a)@ for any @p@.
--
-- Copying a variable copies the value it stands for. A Haskell function that uses its argument
-- twice uses the term it is given twice, so in a category where copying is not natural, a term to
-- be shared should be bound to a variable first, with a bind in @do@ notation.
--
-- Arrow application and tuple construction adapt terms from earlier binding depths automatically.
-- Other operations on raw terms may need 'recast' when a variable is used both outside and inside
-- a binder: @x ** lam (\\z -> recast x ** z)@.
-- A binder's depth still determines its fresh variable ids. If that depth cannot be inferred
-- for a lambda passed to '(-$)', bind the lambda in @do@ first.
--
-- Types are 'POS' expressions, interpreted in the target category by 'V'. Their tensor is a
-- constructor, so patterns can determine its shape without inverting the target's @**@ type family.
--
-- Patterns allocate consecutive ids from left to right for inputs and
-- right to left for outputs. At depth 0, the input pattern @((x, ()), (y, z))@
-- gives @x@ id 0, @y@ id 1 and @z@ id 2. Both contexts list ids in
-- descending order. 'Env' puts the newest input last and newest output first.
-- Merging compares ids, so it only reduces where the depths are known, which is
-- the case for terms built directly inside 'runExpr'. A reusable piece is compiled on its own with
-- 'runSqt' and used with '(-<)' or 'liftExpr'; a piece without inputs takes 'unit'.
--
-- Each runner introduces a fresh scope @sc@. Two nested runners can both
-- allocate port 0. The inner program can use its own ports and closed
-- helpers. To use an outer variable, pass it to the resulting arrow.
--
-- >>> import Prelude (Bool (..), not)
-- >>> runSqt1 @Bool @Bool (\x -> runSqt1 @Bool @Bool (\y -> not -< y) -< x) True
-- False
--
-- Capturing the outer variable directly would confuse two ports.
--
-- >>> runSqt1 @Bool @Bool (\x -> runSqt1 @Bool @Bool (\_ -> x) -< x) True
-- ...
-- ...Couldn't match type...
-- ...
--
-- The same restriction applies to covariables and to binders inside
-- a closed computation.
--
-- >>> runCoexpr @(->) @(G Bool) @(G Bool) (\k -> k >- runCoexpr @(->) @(G Bool) @(G Bool) (\_ -> k)) True
-- ...
-- ...Couldn't match type...
-- ...
--
-- >>> runExpr1 @(->) @Bool @Bool (\x -> runClosed @(->) @(Up (F Bool :-> F Bool)) (give (lam @(F Bool) \_ -> x)) () -< x) True
-- ...
-- ...Couldn't match type...
-- ...
--
-- The module also provides @do@ notation, for use with @QualifiedDo@, and with @RecursiveDo@ a
-- @rec@ block traces a computation or its stack-side dual. For values in @q@, feedback uses
-- the costrength of @AdjMonad q@. In @proc@ this is the costrength of the
-- underlying promonad. In 'runSqt' this is the trace of the
-- base category. Composition in "Proarrow.Category.Instance.IntConstruction"
-- feeds the two morphisms the wires each needs from the other.
--
-- > import Proarrow.Tools.Sequent (SYN (..), type F, liftExpr, runSqt)
-- > import Proarrow.Tools.Sequent qualified as Sqt
-- >
-- > Int @bp @bm @cp @cm f . Int @ap @am g =
-- >   Int $ runSqt @(F ap :** F cm) @(F am :** F cp) \(ap, cm) -> Sqt.do
-- >     rec ((am, bp), (bm, cp)) <-
-- >           (liftExpr @(F am :** F bp) g (ap, bm), liftExpr @(F bm :** F cp) f (bp, cm))
-- >     (am, cp)
--
-- The same @Sqt.do@ accepts polarised terms ('Expr').
-- A positive formula binds a value by substitution. An explicit 'Up' sequences
-- a computation and binds its returned value. At the dialogue pole, a curried
-- result is positive and binds as a value.
--
-- A bind takes its right hand side apart with a pattern, see /Patterns/ below. In a @rec@ block,
-- the variables that the block itself uses, @bm@ and @bp@ above, are fed back, and the ones the
-- rest of the @do@ block uses are passed on to it. A variable that both use is copied, and one that
-- neither uses is discarded. GHC's translation of @rec@ passes every variable of the block to its end again,
-- including the ones a later statement of the block already used, so only such blocks work where
-- no statement uses a variable bound by an earlier one. A block of a single statement always
-- qualifies, and a nested pattern lets one statement bind everything, as above. 'loop' traces
-- without GHC's translation, so it has neither restriction, but the type of the fed back variable
-- has to be given.
--
-- The module is inspired by Bernardy and Spiwack,
-- [Evaluating Linear Functions to Symmetric Monoidal Categories](https://arxiv.org/abs/2103.06195), whose
-- @P k r a@ ports correspond to positive 'Expr' terms, @encode@ to 'liftExpr', @decode@ to 'runSqt', @(!:)@ to
-- '(**)' and @split@ to a pair pattern. The context stays thinned throughout the computation.
module Proarrow.Tools.Sequent
  ( -- * Types
    SYN (..)
  , Variance (..)
  , Form
  , Top
  , type (:&&)
  , type (:<-)
  , type (:<<-)
  , type F
  , type G
  , Mirror
  , Thunk
  , Consumer
  , Covalue
  , Receiver
  , SIDE
  , P
  , N
  , POS
  , NEG
  , DialogueForm
  , Interp
  , KnownObj
  , V
  , C

    -- * Patterns
    -- $patterns

    -- * Terms

    -- ** Symmetric monoidal categories
  , Term
  , runSqt
  , runSqt1
  , toPole
  , toPole1
  , lift
  , liftExpr
  , liftCoexpr
  , liftUp
  , liftDn
  , contraLiftAs
  , (-<)
  , (-$)
  , (>-)
  , ($-)
  , returnA
  , unit
  , TensorTerms
  , (**)
  , (##)
  , recast

    -- ** Call-by-push-value terms
    -- $cbpv
  , Model
  , OpModel
  , Judgement
  , Interface (..)
  , Single
  , FreePorts
  , IsClosed
  , closed
  , Sequent
  , opSequent
  , In
  , Out
  , Expr
  , Coexpr
  , Morphism
  , plug
  , mu
  , muTilde
  , (|>)
  , (<|)
  , Monadic
  , ToExpr
  , Assemble (..)
  , runExpr
  , runExpr1
  , runCoexpr
  , operation
  , skip
  , for_
  , give
  , receive
  , thunk
  , force
  , asStack
  , asConsumer
  , unitV
  , runClosed

    -- ** Closed categories
  , lam
  , Apply (..)

    -- ** Comonoids and monoids
  , dup
  , drop
  , append
  , empty

    -- ** Traced monoidal categories
  , loop
  , coLoop

    -- * Inputs and outputs
    -- $inout

    -- ** Dialogue categories
  , lamC
  , applyC
  , cutN
  , doubleNegV
  , doubleNegInvV
  , doubleNegC
  , doubleNegInvC
  , cont
  , cut

    -- ** Isomix categories
  , mix
  , unmix
  , annihilate

    -- ** *-autonomous categories
  , classical

    -- ** Compact closed categories
  , create

    -- ** Hypergraph categories: index notation
    -- $index
  , sumOver
  , delta
  , (*^)
  , (^*)

    -- * Additives
    -- $additives
  , with
  , copair
  , exl
  , exr
  , absorb
  , inl
  , inr
  , caseOf
  , ifThenElse
  , Sum
  , absurd

    -- * Contexts
  , Context
  , CoContext
  , Flip
  , OpSyn
  , withOpSyn
  , Mirrored
  , Local
  , Env
  , KnownCtx
  , Union
  , Merge
  , Thin
  , BindVar

    -- * Do notation
  , (>>=)
  , (>>)
  , return
  , mfix
  , fail
  , Bind
  , output
  , input
  , produce
  , consume
  , Match
  , Scoped
  , Root
  , Next
  ) where

import Proarrow.Tools.Sequent.Internal.Additive
import Proarrow.Tools.Sequent.Internal.Closed
import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Dialogue
import Proarrow.Tools.Sequent.Internal.Do
import Proarrow.Tools.Sequent.Internal.Frobenius
import Proarrow.Tools.Sequent.Internal.Pattern
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax
import Proarrow.Tools.Sequent.Internal.Term

-- $cbpv
-- Choose @p :: Model c v@, a profunctor @c +-> v@. Values are morphisms
-- in @v@, stacks are morphisms in @c@, and commands are arrows of @p@.
-- 'F' and 'G' name objects of these categories directly.
--
-- 'Expr' has a value context and one output. 'Coexpr' has one input
-- and a computation context of outputs. The focused formula can have
-- either polarity. A 'Coexpr' with a negative input is a stack.
--
-- A 'Morphism' has a focus at both ends. 'muTilde' binds its input and 'mu'
-- binds its output. Use 'plug' to connect judgements at a shared interface.
-- 'closed' lets a judgement with no free named ports be reused at any depth.
-- For example, a morphism that swaps a pair can be used inside another binder.
--
-- > exchange :: Morphism @(->) sc d (F Bool :** F Int) (F Int :** F Bool)
-- > exchange = closed $ muTilde \(x, y) -> y ** x
--
-- 'opSequent' exchanges the inputs and outputs of a command. 'OpModel'
-- reverses both categories, so effects on values become effects
-- on stacks and vice versa. 'Mirrored' keeps the port ids and applies @OpSyn (ToOp a)@ to each formula.
--
-- 'mu' binds a stack pattern. Use @m |> k@ or @k <| m@ to connect the stack to
-- a computation. Both sides can be tuples. For example, exchange
-- the two outputs of a stored par @p@ with
--
-- > mu \(kb, ka) -> (ka, kb) <| force p
--
-- An 'Out' has one focused output alongside its named ports. Bind it
-- with @x <- output f@ when its formula is @Up a@. Dually, @k <- input g@
-- binds the stack at the focused @Dn b@ input of an 'In'. The other ports stay in scope.
-- The first statement gives the outer cut, so order can affect the result.
--
-- > example = Sqt.do
-- >   x <- output start
-- >   k <- input finish
-- >   k <| middle x
--
-- Use 'produce' or 'consume' to introduce and bind a focus in
-- one step. Here @kept@ carries the other output past the cut.
--
-- > x <- produce \next -> (kept, next) <| pair
-- > k <- consume \q -> done <| process q
-- > k <| give x
--
-- 'runExpr' binds a positive input pattern. A value result gives an arrow
-- of @v@. A computation gives an arrow of @p@.
--
-- 'runCoexpr' binds a negative output pattern. A stack gives an arrow
-- of @c@. A positive input gives an arrow of @p@. Both
-- runners take the input formula before the output formula.
--
-- > swapStacks = runCoexpr @(->) @(G Bool :** G Bool) @(G Bool :** G Bool) \(k, l) -> (l, k)
--
-- > type State = Costar ((,) Bool)
-- > swapBits = runExpr @State @(F Bool :** F Bool) \(x, y) -> (y, x)
-- > swapAndReturn = runExpr @State @(F Bool :** F Bool) \(x, y) -> give (y, x)
--
-- With @QualifiedDo@ and this module imported as @Sequent@, the same term
-- can sequence state updates or explore alternatives in CPS.
-- After binding an @'Up' a@ computation, a continuation returning a
-- value (including a tuple of values) gets an implicit 'give'. A negative result passes
-- through unchanged. Returning a thunk leaves it suspended.
--
-- @
-- type Bit = F Bool
-- twice
--   :: forall {c} (p :: c +-> Type). (PositiveBind p)
--   => (forall sc d. Monadic @p sc d '[] Bit)
--   -> p () (C @p (Up (Bit :** Bit)))
-- twice choose = runExpr @p @I \() -> Sqt.do
--   x <- choose
--   y <- choose
--   (x, y)
-- @
--
-- Use 'thunk' and 'force' to move between computations and values
-- using 'Proarrow.Profunctor.Representable.index' and 'Proarrow.Profunctor.Representable.tabulate'.
--
-- Dually, 'asStack' and 'asConsumer' move between a consumer of @a@ and
-- a stack for @Up a@. The two cuts below send the same value to the same
-- destinations. The first focuses on @Up a@ and the second on @a@.
--
-- > k <| give x
-- > asConsumer k <| x
--
-- For a closed computation, 'runClosed' indexes @p@ to give a base
-- morphism from the tensor unit.
-- With an input pattern, write @runSqt \@a \@(Dn b) \x -> thunk (f x)@
-- to obtain a value morphism. A negative Kleisli result can finish @proc@
-- directly or be bound with @<-@. For example, @G (KL a)@ binds a value
-- of formula @F a@. An @Up a@ result keeps the original formula @a@.

-- $patterns
-- At a runner boundary 'I' supplies @()@. A variable binds a whole
-- tensor as one port. To bind its components separately, match
-- @a ':**' b ':**' c@ with @(x, y, z)@ or @((x, y), z)@.
-- An embedded product @'F' (a ** b)@ arrives as one term.
-- To split it, bind it in @do@.
--
-- If a branch leaves a port unused, look for @UnusedPort@ in the
-- error context. It gives the port id and formula. Count inputs from
-- the left and outputs from the right, starting at zero. In a 'caseOf',
-- check both branches for variables captured from the surrounding scope.
--
-- >>> import Prelude (Bool (..), seq)
-- >>> import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
-- >>> runSqt @(F (OP Bool) :** F (OP Bool)) @(F (OP Bool)) (\(x, _) -> x) `seq` True
-- ...
-- ...Use this input or provide a Comonoid to discard it...
-- ...
--
-- >>> runCoexpr @(->) @(G Bool) @(G Bool :** G Bool) (\(k, _) -> k) True
-- ...
-- ...Use this output or provide a Monoid to fill it...
-- ...
--
-- Local binders such as 'lam', 'mu' and @do@ allow a choice of pattern.
-- A variable stands for the whole input, whatever its type. @()@
-- matches the unit 'I'. A pair matches a tensor @a ':**' b@ and binds its two sides, and a tuple
-- of three to six is pairs nested to the left, as @a ':**' b ':**' c@ is. Patterns only match values.
-- To run a stored computation @m@ of type @'Dn' ('Up' (a ':**' b))@,
-- write @(x, y) <- force m@. The bind runs the computation and the pattern
-- takes apart the returned pair. Use @() <- force m@ for a unit result.
-- A pair also matches @'F' (a ** b)@, binding terms of @'F' a@ and @'F' b@. The morphism and
-- uses of the pattern's variables determine the component objects.
--
-- A tuple tensors values or computations of the same polarity, just like '(**)'.
-- Kleisli computations run left to right using strength, as in successive
-- binds. Other interpretations use their profunctor tensor.
-- Use separate binds to specify an order, or to mix a result with a value.
-- The result of pairing two computations returning @a@ and @b@ has formula
-- @Up a :** Up b@. In the Kleisli interpretation a bind can unpack that
-- result as a pair, since its object agrees with that of @Up (a :** b)@.
-- The empty tuple @()@ is a value. Use @give ()@ for a computation returning unit.
-- @g -< (x, ())@ supplies a variable alongside a unit.
-- A tuple can also be returned directly from a binder: @runSqt \@(F _ :** F _) \(x, y) -> (y, x)@.
-- On the right of @<-@, Sequent assembles the entire tuple
-- before binding it. A pure constant can appear on either side of a term.
-- In @rec@, bind values and stacks as in an ordinary block. The recursive
-- variables are in scope on the right hand side of the bind too.
-- Give a closed action a @TermP@ signature if its model is ambiguous.
-- In @(a, later) <- (x, thunk m)@ with an 'Expr' value @x@, @later@ retains
-- its 'Dn' formula and stays suspended until resumed with 'force'.
-- A constant arrow @c :: Unit ~> a@ can be used directly alongside variables:
-- @f -< (x, c)@, or as a component of a tuple returned by a binder. It uses no variables
-- and has the embedded type @'F' a@. In 'runSqt', write @y <- c@ to compute the
-- constant once and name its result. Each unbound occurrence computes it independently.
-- A bare bind applies a stack arrow to the shifted unit. If the category is
-- polymorphic and GHC cannot infer the bind, use @y <- c -< ()@ to bind a value.
-- When returning a constant in an abstract category, use
-- @assemble \@_ \@P c@ for an expression or @assemble \@_ \@N c@ for a stack.
-- @c -$ ()@ uses the model determined by the result.
-- The operator '(**)' takes concrete terms, giving their types directly when inference needs help.
--
-- Apply ordinary value arrows with '(-<)' and ordinary stack arrows with '(>-)'.
-- Use '(-$)' and '($-)' for arrows between shifted objects. For example, the wiring of
--
-- > proc (x, y) -> do
-- >   z <- f -< x
-- >   returnA -< (z, y)
--
-- can be written as
--
-- > proc @(F _ :** F _) \(x, y) -> Sqt.do
-- >   z <- Kleisli f -$ x
-- >   (z, y)
--
-- 'lift' takes a positive result formula. The shorthand @f -$ x@ uses
-- @lift \@(F _) f x@. To specify a tensor, write @lift \@(F b :** F c) f x@.
--
-- 'liftExpr' takes the result formula first. A value can feed
-- a value morphism or a profunctor arrow. A computation can feed a
-- computation morphism. When the result is known, write @liftExpr f x@.
-- 'contraLiftAs' reverses these three actions on consumers and covalues,
-- again taking the result formula first.
--
-- > liftExpr @(F _) f x                -- an embedded value
-- > liftExpr @(Up (F b)) sell x        -- a computation returning a value
-- > lift @(F b) f x                   -- a promonad action returning b
--
-- @f -$ x@ uses 'liftUp' and returns @Up (F _)@. Supply a stack endpoint
-- arrow between shifted values.
-- Dually, @k $- f@ uses 'liftDn' and expects @Dn (G _)@.
-- For pure value and stack arrows use @f -< x@ and @k >- f@ respectively.
-- To specify a pure tensor result use 'liftExpr'.
--
-- > runSqt @(F _) \z -> Sqt.do
-- >   (x, y) <- liftExpr @(F _ :** F _) f z
-- >   (y, x)
--
-- The assembled input and the result of 'lift' share a model. In @p@,
-- use 'liftExpr' for a command. For example, given
-- @sell :: p (Name ** Credit) (p %% Receipt)@, specify the shifted result.
--
-- > receipt <- liftExpr @(Up (F Receipt)) sell (name, credit)
--
-- @f -$ ()@ uses the surrounding model. Use 'unitV' to select
-- a model explicitly. If the input contains only constants, the kind of
-- the result formula can specify the model, as in @lift \@(F b :: POS k)@.
--
-- @proc@ specialises 'runExpr' to the Kleisli embedding of a promonad @p@, such as an
-- 'Proarrow.Profunctor.Instance.Arrow.Arr' wrapping a "Control.Arrow" arrow. Then '(-$)' takes
-- arrows wrapped with @Kleisli@, variables are values of the category, and the computations run in the order
-- the statements are written. The order of an explicit '(**)' depends on @p@.
--
-- Use @liftExpr \@(G _) f x@ to apply an ordinary profunctor
-- arrow to a value, or @liftExpr \@(G _) g m@ to map a computation result.
-- Neither operation needs an adjunction. A computation morphism acts
-- backwards on covalues via 'contraLiftAs' with representable negation.
--
-- Bind an effectful sum before using 'caseOf'. Each branch may produce a
-- value or a computation, provided the two result formulas agree.
-- 'loop' and value @rec@ feed back on the right with @Costrong RightTensor (AdjMonad q)@.
-- 'coLoop' and stack @rec@ feed back on the left with @Costrong Tensor (AdjComonad q)@.
-- For ordinary arrows these are 'Proarrow.Category.Monoidal.Strength.RightTraced'
-- and 'Proarrow.Category.Monoidal.Strength.LeftTraced'. Feedback itself needs no symmetry.
-- Sharing a stack between the block and its continuation combines their
-- contributions using a commutative monoid. For @proc@, 'Control.Arrow.ArrowLoop'
-- supplies feedback for 'Proarrow.Profunctor.Instance.Arrow.Arr'.

-- $index
-- Index notation, as in Einstein summation, for a category whose index types are special
-- commutative Frobenius algebras, such as a hypergraph category. An index is a variable whose type
-- is such an object. Using an index more than once copies it, so every use sees the same value,
-- and 'sumOver' binds an index that is summed over. 'delta' says that two values carry the same
-- value, which is how a morphism lifted onto an index is tied to another index: in "Proarrow.Category.Instance.Mat",
-- @'delta' ('liftExpr' f i) j@ is the entry of @f@ at @i@ and @j@. A term of type 'I' is a scalar, and
-- @(*^)@ and @(^*)@ multiply a term by one. An output index is a summed index that the term also
-- returns, so matrix multiplication is 'Proarrow.Tools.Sequent.Examples.matMulT':
--
-- > \i -> sumOver \k -> sumOver \j -> delta (liftExpr f i) j *^ delta (liftExpr g j) k *^ k
--
-- What the sum is depends on the category: in 'Proarrow.Category.Instance.Mat.Mat' it is the sum
-- of numbers, in 'Proarrow.Category.Instance.FinRel.FinRel' it is "there is", and in the diagram
-- categories it is a wire with no end on the boundary.

-- $inout
-- A consumer of @a@ is a computation at @'Consumer' a@. Use 'cont' to bind
-- its input and produce a command at negative 'I'. Supply the input with
-- @cut k x@. Use @thunk k@ to pass the consumer as a value
-- and @force@ to resume it.
--
-- 'POS' and 'NEG' use @Id@, so both sides live in the same category
-- and the two shifts act as identities. Use 'toPole' or 'toPole1' for
-- dialogue programs, with formulas of kind @DialogueForm k s@.
-- For the dialogue pole, the positive category is @k@ and the negative
-- category is @OPPOSITE k@. The structural connectives have their
-- usual meanings in the category of their side. Thus a negative
-- product is a coproduct in @k@, and a negative coproduct is a product
-- in @k@. Import constructors via @SYN (..)@. Import the aliases
-- @type F@, @type G@, 'Top', @type (:&&)@, @type (:<-)@ and @type (:<<-)@ separately.
--
-- A sequent port uses @Form p s@, short for @SYN Direct p s@.
-- 'ToOp' and 'FromOp' change variance within that endpoint. For example,
-- @a :&& b@ is @FromOp (ToOp a :|| ToOp b)@. Rotating a whole sequent
-- with 'opSequent' also exchanges endpoints and reverses tensor order.
--
-- 'Consumer' and 'Covalue' change sides, while 'Up' and 'Dn'
-- also apply tensorial negation. For a positive formula @a@,
--
-- @
-- C @Pole (Consumer a)         = OP (V a)
-- C @Pole (Up a)          = OP (Dual (V a))
-- V (CoNeg (Neg a)) = V a
-- V (Receiver a)    = Dual (V a)
-- @
--
-- For @b :: DialogueForm k N@, 'thunk' curries
-- a computation into a value at @'Dn' b@. A negative formula
-- can describe several outputs, as in @'Consumer' a ':**' 'Up' b@.
--
-- 'Up' and 'Dn' preserve variance. 'Neg' goes from direct positive to
-- opposite negative syntax and 'CoNeg' goes back. At sequent ports use
-- @Consumer a = FromOp (Neg a)@ and @Covalue b = CoNeg (ToOp b)@.
-- For a model @p@, 'Neg' and 'CoNeg' use the negation equivalence of
-- 'Proarrow.Category.Monoidal.Chirality.Chirality' on @p@.
-- The shifts 'Up' and 'Dn'
-- use @p@ directly, before restriction. The two categories may
-- coincide. 'lamC' moves an input @a@ to the first output,
-- giving @'Consumer' a ':**' b@. 'applyC' supplies the input and leaves @b@.
-- When @b@ is negative 'I', the right unitor identifies @'Consumer' a ':**' 'I'@
-- with @'Consumer' a@. Use 'cont' and 'cut' for this case. A stored consumer
-- has type @'Receiver' a@. For example, precompose it with @f@ using
--
-- > thunk (cont @(F a) \x -> cut (force consumer) (liftExpr @(F b) f x))
--
-- Logical double negation cancels on both sides. 'doubleNegV' takes
-- @CoNeg (Neg a)@ to @a@, and 'doubleNegC' takes @Consumer (Covalue b)@ to @b@.
-- Neither cancels the shifts in @'Thunk' a@. To capture a continuation
-- as a value of formula @Covalue b@, write @doubleNegC (cont body)@.
-- Use 'cutN' to supply that value and '(##)' to pair two covalues.
--
-- A 'runExpr' input is positive.
-- Use @runExpr \@Pole \@I \@(Up a)@ for a computation returning @a@.
--
-- At 'Pole', the covalue @'Covalue' ('Up' a)@ and the stored consumer
-- @'Receiver' a@ both denote @'Dual' ('V' a)@. Use 'cutN' to
-- supply the covalue to a computation, or 'force' to resume a stored
-- consumer and 'cut' to supply its input.
--
-- For 'Pole' with 'Proarrow.Category.Monoidal.IsoMix.IsoMix', 'mix'
-- turns a command at negative 'I' into a value at positive 'I'. 'unmix' goes back.
-- A command in statement position uses 'mix' automatically.
--
-- > cont \(a, b) -> Sqt.do
-- >   cutN (give a) ka
-- >   cutN (give b) kb
--
-- Use 'unmix' when the body of 'cont' returns a value at 'I'.
--
-- > cont \x -> unmix (f x)
--
-- The unit-valued cut @annihilate k x@ agrees with @mix (cut (force k) x)@.
--
-- In a *-autonomous category negation is an involution, so a computation is its value
-- again ('classical') and the polarities collapse. In a compact closed category a value and its consumer can also be
-- created from nothing ('create'), which gives traces and bends wires back on themselves.

-- $additives
-- The additives share their context between alternatives, of which only one is used, so a
-- variable that several alternatives use is not copied. One that an alternative does not use is
-- discarded there.
--
-- 'inl', 'inr', 'absorb', 'exl' and 'exr' map the result of an expression
-- at either polarity. 'absurd' pairs two expressions of the same polarity
-- using the same operation as '(**)'.
-- 'with' pairs alternatives by corepresenting their arrows. The product
-- is in the value category for positive formulas and the computation
-- category for negative formulas.
--
-- Dually, 'copair' combines two coexpressions using representability.
-- The input determines which branch runs. Each unused output receives
-- its monoid unit. An output used in both branches needs no monoid.
--
-- > route :: Either [Int] [Bool] -> ([Int], [Bool])
-- > route = runCoexpr @(->) @(G [Int] :|| G [Bool]) @(G [Int] :** G [Bool]) \(xs, ys) -> copair xs ys
--
-- @route (Left [3])@ returns @([3], [])@. To select the left branch
-- of a stack @k@ accepting this coproduct, use @liftCoexpr \@(G [Int]) Left k@.
--
-- 'caseOf' carries the captured context past the scrutinee by strength,
-- then distributes it over the sum. The two branch arrows must be
-- representable so their indices can be copaired in the value category.
-- For example, with @proc@:
--
-- > choice <- select -$ input
-- > caseOf choice (\x -> left -$ (x, n)) (\y -> right -$ (y, m))
