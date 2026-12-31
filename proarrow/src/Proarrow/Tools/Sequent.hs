-- | Build a morphism by naming the wires in its diagram. For example, to
-- exchange two bits and invert the first one on its way out, name the
-- inputs and write the outputs in the order you want them.
--
-- >>> import Prelude (Bool (..), not)
-- >>> runSqt @(F Bool :** F Bool) @(F Bool :** F Bool) (\(x, y) -> (y, not -< x)) (True, True)
-- (True,False)
--
-- 'F' embeds one object, ':**' joins two wires and '(-<)' applies an
-- arrow. The Haskell pair tells 'runSqt' how to connect the wires.
-- The same notation works for circuits, relations and other monoidal
-- categories. The category determines which wires you can exchange,
-- copy, discard or feed back.
--
-- With @GHC2024@, enable @QualifiedDo@ and @BlockArguments@. Leave
-- @Arrows@ off so that @-<@ is an operator.
--
-- > import Proarrow.Tools.Sequent qualified as Sqt
-- > import Proarrow.Tools.Sequent (SYN (..), type F, type G, runSqt, (-<))
--
-- Three worked introductions build on one another.
--
-- * [Programming with monoidal categories](https://github.com/sjoerdvisscher/proarrow/wiki/Programming-with-monoidal-categories)
--   builds circuits and feeds a signal back through a delay.
-- * [Programming with sequents](https://github.com/sjoerdvisscher/proarrow/wiki/Programming-with-sequents)
--   names output wires and connects computations to their destinations.
-- * [Producers, consumers and sessions](https://github.com/sjoerdvisscher/proarrow/wiki/Producers-consumers-and-sessions)
--   sends a return address along with an order.
module Proarrow.Tools.Sequent
  ( -- * Wiring a diagram
    -- $wiring
    runSqt
  , runSqt1
  , type F
  , type G
  , SYN (..)
  , (-<)
  , (>-)
  , unit
  , (**)
  , returnA

    -- ** Patterns and sharing
    -- $patterns
  , dup
  , drop
  , append
  , empty

    -- * Naming inputs and outputs
    -- $ends
  , runExpr
  , runExpr1
  , runCoexpr
  , runCoexpr1
  , runClosedExpr
  , runClosedCoexpr
  , Expr
  , Coexpr
  , Model

    -- ** Connecting the two ends
    -- $cuts
  , (|>)
  , (<|)
  , operation
  , cooperation
  , mu
  , muTilde
  , skip
  , for_

    -- ** Open ports
    -- $open
  , Sequent
  , Out
  , In
  , Morphism
  , plug
  , closed

    -- * Values and computations
    -- $shifts
  , give
  , receive
  , Thunk
  , CoThunk
  , thunk
  , force
  , asStack
  , asConsumer

    -- ** Applying arrows
    -- $arrows
  , (-$)
  , ($-)
  , lift
  , liftUp
  , liftDn
  , liftExpr
  , liftCoexpr
  , connect
  , unitV

    -- ** Feedback
    -- $feedback
  , loop
  , coLoop

    -- * Functions and alternatives

    -- ** Closure and coclosure
    -- $functions
  , lam
  , Apply (..)
  , colam
  , coapply

    -- ** Products and coproducts
    -- $additives
  , Top
  , type (:&&)
  , injectLeft
  , injectRight
  , projectLeft
  , projectRight
  , fromZero
  , toTop
  , with
  , copair
  , exl
  , exr
  , onLeft
  , onRight
  , inl
  , inr
  , onFst
  , onSnd
  , absorb
  , onZero
  , absurd
  , onTop
  , caseOf
  , coCase
  , ifThenElse
  , Sum
  , Product

    -- * Dialogue and sessions
    -- $dialogue
  , toPole
  , toPole1
  , DialogueForm
  , Consumer
  , Receiver
  , cont
  , cut
  , lamC
  , applyC

    -- ** Negation and shifts
    -- $negation
  , Covalue
  , cutN
  , (##)
  , contraLiftAs
  , doubleNegV
  , doubleNegInvV
  , doubleNegC
  , doubleNegInvC

    -- ** IsoMix, star-autonomous and compact closed categories
    -- $duals
  , mix
  , unmix
  , annihilate
  , classical
  , create

    -- * Index notation
    -- $index
  , sumOver
  , delta
  , (*^)
  , (^*)

    -- * Reading the types

    -- ** Formulas and their interpretation
    -- $syntax
  , SIDE
  , P
  , N
  , Form
  , POS
  , NEG
  , type (:<-)
  , type (:<<-)
  , V
  , C
  , Interp
  , KnownObj

    -- ** Turning a sequent around
    -- $mirror
  , opJudgement
  , unopJudgement
  , Rotated
  , KnownInterface
  , KnownSide
  , OpModel
  , Mirrored
  , Mirror
  , Variance (..)
  , Flip
  , OpSyn
  , withOpSyn

    -- ** Judgements and contexts
    -- $contexts
  , Judgement
  , Interface (..)
  , Single
  , FreePorts
  , IsClosed
  , Context
  , CoContext
  , Env
  , Local
  , KnownCtx
  , Union
  , Merge
  , Thin
  , BindVar

    -- ** Scope and binding depth
    -- $scope
  , Scoped
  , Root
  , Next
  , recast

    -- ** Tuples and qualified do notation
    -- $do
  , Assemble (..)
  , ToExpr
  , ToCoexpr
  , TensorTerms
  , Match
  , Bind
  , (>>=)
  , (>>)
  , return
  , mfix
  , fail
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

-- $wiring
-- Start with @runSqt \@input \@output@ for an ordinary arrow. A formula
-- describes the shape of the wires at one end. For a single object at
-- each end, 'runSqt1' supplies both 'F' constructors.
--
-- >>> import Prelude (Bool (..), not)
-- >>> runSqt1 @Bool @Bool (\x -> not -< x) True
-- False
--
-- Use @Sqt.do@ to give intermediate wires names. The last line can be
-- a tuple. For example, a controlled gate can keep the control bit and
-- send both inputs to the gate.
--
-- > controlled :: ((Bool, Bool) -> Bool) -> (Bool, Bool) -> (Bool, Bool)
-- > controlled gate = runSqt @(F Bool :** F Bool) @(F Bool :** F Bool) \(x, y) -> Sqt.do
-- >   z <- gate -< (x, y)
-- >   (x, z)
--
-- A constant @c :: Unit ~> b@ has no input wires. Write @f -< (x, c)@
-- to use it directly. To compute it once and share its result, write
-- @y <- c@ in 'runSqt', or @y <- c -< ()@ to make the value application
-- explicit. Passing the same Haskell term twice can run it twice.
-- Binding it first shares the wire that comes out of it.
--
-- See "Proarrow.Tools.CCC" for cartesian categories and "Proarrow.Tools.Kleisli"
-- for programs built from arrows of a promonad.

-- $patterns
-- Match 'I' with @()@ and @a :** b@ with @(x, y)@. Tuples of three to
-- six components associate to the left, so @(x, y, z)@ and @((x, y), z)@
-- describe the same wiring. A single name keeps the whole tensor together.
-- At a runner boundary @F (a ** b)@ is one wire. To split it, match it
-- with a pair in a local bind where the component objects are known.
--
-- Each name stands for a port. Using it once just connects the wire.
--
-- * Leaving an input unused discards it with a comonoid. Sharing it
--   copies it with a cocommutative comonoid.
-- * Leaving an output unused fills it with the unit of a monoid. Sharing
--   it combines the contributions with a commutative monoid.
--
-- If a branch leaves a port unused, look for @UnusedPort@ in the error
-- context. Count inputs from the left and outputs from the right, starting
-- at zero. Check each branch of 'caseOf' independently.
--
-- >>> import Prelude (Bool (..), seq)
-- >>> import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
-- >>> runSqt @(F (OP Bool) :** F (OP Bool)) @(F (OP Bool)) (\(x, _) -> x) `seq` True
-- ...
-- ...Use this input or provide a Comonoid to discard it...
-- ...
--
-- >>> runCoexpr @(G Bool) @(G Bool :** G Bool) @(->) (\(k, _) -> k) True
-- ...
-- ...Use this output or provide a Monoid to fill it...
-- ...

-- $ends
-- To swap two bits, either name the inputs and return them in reverse
-- order, or name the destinations and route each bit to the other one.
--
-- >>> import Prelude (Bool (..))
-- >>> runExpr @(F Bool :** F Bool) @(F Bool :** F Bool) @(->) (\(x, y) -> (y, x)) (True, False)
-- (False,True)
-- >>> runCoexpr @(G Bool :** G Bool) @(G Bool :** G Bool) @(->) (\(k, l) -> (l, k)) (True, False)
-- (False,True)
--
-- Both runners take the input formula first. Supply the model last if
-- GHC cannot infer it, as in @runExpr \@a \@b \@p@. 'runExpr1' and
-- 'runCoexpr1' take objects directly, embedding them with 'F' and 'G'.
--
-- >>> runCoexpr1 @Bool @Bool @(->) (\k -> k) True
-- True
--
-- Use 'runClosedExpr' to observe a closed computation as a value arrow
-- from the unit. Dually, 'runClosedCoexpr' interprets a closed consumer
-- as a stack arrow to the unit. 'operation' and 'cooperation' introduce
-- these two kinds of primitive.
--
-- An 'Expr' has named inputs and one distinguished output, its /focus/.
-- A 'Coexpr' has one distinguished input and named outputs. A focus can
-- be a whole tensor. Independently, its formula can be positive or negative.
--
-- Choose @p :: Model c v@, a profunctor @c +-> v@. Let @X@ and @Y@ be
-- the tensors of the named inputs and outputs. 'F' embeds objects of
-- the value category @v@ and 'G' embeds objects of the computation
-- category @c@. Here is what each choice denotes.
--
-- >                 Positive a             Negative b
-- > Expr            value                  computation
-- >                 X ~> V a               p X (C b)
-- >
-- > Coexpr          consumer               stack
-- >                 p (V a) Y              C b ~> Y
--
-- A stack describes what happens to a computation's result. Sharing a
-- stack variable combines contributions because it names an output.
-- A computation with the same negative formula needs no such monoid.

-- $cuts
-- Connect an expression to a coexpression at the same formula.
-- @m |> k@ and @k <| m@ describe the same /cut/. The two foci disappear,
-- leaving a command with the named inputs and outputs of both sides.
--
-- 'mu' names destinations inside a command and collects them into one
-- output. Dually, 'muTilde' names inputs and collects them into one input.
-- Here 'operation' supplies two bits from the unit and the cut sends
-- them to the destinations in reverse order.
--
-- >>> import Prelude (Bool (..), const)
-- >>> runClosedExpr @(G Bool :** G Bool) @(->) (mu \(k, l) -> (l, k) <| operation (const (True, False))) ()
-- (False,True)
--
-- Put the binder outside 'for_' to send every payment to the same till.
-- The empty iteration acts like 'skip' and the till receives the monoid
-- unit. Two payments to the till are combined.
--
-- > mu \till -> for_ payments \amount -> till <| give amount

-- $open
-- A t'Sequent' has open contexts at both ends. An 'Out' singles out
-- one output while keeping the other destinations in scope. An 'In'
-- does the same for an input. A 'Morphism' has a single focus at each
-- end. Use 'plug' to compose at a matching interface and 'closed' to
-- reuse a judgement with no free ports at any binding depth.
--
-- > exchange :: Morphism @(->) sc d (F Bool :** F Int) (F Int :** F Bool)
-- > exchange = closed $ muTilde \(x, y) -> y ** x
--
-- In a block ending in a command, @<-@ performs a cut. Binding an
-- @Up a@ output gives a value. Binding a @Dn b@ input gives a stack.
-- Here @kept@ stays connected while we bind @a@, and @done@ stays
-- connected while we bind @k@.
--
-- > Sqt.do
-- >   a <- mu \next -> (kept, next) <| pair
-- >   k <- muTilde \q -> done <| force q
-- >   give a |> k
--
-- The first statement gives the outermost cut. Changing the order
-- can change the meaning of the program.

-- $shifts
-- 'give' turns a value at @a@ into a computation returning it at @Up a@.
-- In a block returning an expression, @x <- m@ runs such a computation
-- and binds the returned value. A final value or tuple of values then
-- gets an implicit 'give'. A final computation passes through unchanged.
--
-- > Sqt.do
-- >   x <- choose
-- >   y <- choose
-- >   (x, y)
--
-- 'thunk' stores a computation at @b@ as a value at @Dn b@. 'force'
-- resumes it. For example, if @q@ has formula @Thunk (a :** b)@,
-- write @(x, y) <- force q@ to run it and name the two results.
-- Returning @thunk m@ keeps @m@ suspended. If @m@ computes @b@,
-- then @give (thunk m)@ computes @CoThunk b@.
--
-- On the other side, 'receive' turns a stack for @b@ into a consumer
-- of @Dn b@. 'asStack' and 'asConsumer' move between a consumer of @a@
-- and a stack for @Up a@. These cuts deliver the same value.
--
-- > k <| give x
-- > asConsumer k <| x

-- $arrows
-- Choose the operator by the category of the arrow and the end you
-- are wiring. In the first row the arrow acts directly on that end.
-- In the second it acts between shifted objects in the other category.
--
-- >                     Expression          Coexpression
-- > Ordinary            f -< x              k >- f
-- > Shifted             f -$ x              k $- f
-- > Focus after use     F b or Up (F b)     G a or Dn (G a)
--
-- For example, in @proc@ from "Proarrow.Tools.Kleisli", write
-- @y <- Kleisli f -$ x@. In 'runSqt' both shifts act as identities,
-- so either a value at @b@ or a computation at @Up b@ can finish the
-- diagram.
--
-- When the shape matters, give the formula explicitly. 'liftExpr'
-- takes the output formula and 'liftCoexpr' takes the input formula.
-- 'lift' takes the positive formula returned by a computation.
--
-- > liftExpr @(F b :** F c) f x     -- a pair of values
-- > lift @(F b :** F c) g x         -- a computation returning a pair
-- > liftExpr @(Up (F b)) h x        -- a command h :: p (V a) (C (Up (F b)))
--
-- Use 'liftUp' for a general negative result and 'liftDn' for a
-- general positive input. For an empty input, @()@ takes its model
-- from the surrounding program. 'unitV' lets you choose it explicitly.

-- $feedback
-- Enable @RecursiveDo@ to refer to a wire on the right of the statement
-- that binds it. In "Proarrow.Category.Instance.IntConstruction" each
-- morphism needs a wire produced by the other.
--
-- > Int @bp @bm @cp @cm f . Int @ap @am g =
-- >   Int $ runSqt @(F ap :** F cm) @(F am :** F cp) \(ap, cm) -> Sqt.do
-- >     rec ((am, bp), (bm, cp)) <-
-- >           (liftExpr @(F am :** F bp) g (ap, bm), liftExpr @(F bm :** F cp) f (bp, cm))
-- >     (am, cp)
--
-- Only @bm@ and @bp@ feed back. The continuation gets @am@ and @cp@.
-- A wire used in both places is shared. GHC passes every variable bound
-- by @rec@ to the end of the block, so a later statement in the block
-- cannot consume an earlier binding linearly. Use a single statement
-- with a nested pattern, or give the feedback formula explicitly to 'loop'.
--
-- 'loop' and value feedback trace on the right, using the costrength of
-- @AdjMonad p@. 'coLoop' and stack feedback trace on the left, using
-- @AdjComonad p@. For ordinary arrows these are
-- 'Proarrow.Category.Monoidal.Strength.RightTraced' and
-- 'Proarrow.Category.Monoidal.Strength.LeftTraced'. Neither requires symmetry.

-- $functions
-- 'lam' binds a value pattern and builds an internal function. Apply it
-- with '(!)'. For example, closing over @x@ makes a function that pairs
-- its argument with @x@.
--
-- > lam @(F Bool) \y -> (x, y)
--
-- Dually, 'colam' names an output and builds a stack at @b :<<- a@.
-- 'coapply' fills that output with a stack for @a@, leaving a stack
-- for @b@. For example, abstract a pair of destinations and exchange
-- them. Supplying @(k, l)@ gives the wiring @(l, k)@.
--
-- > exchange = colam @(a :** b) \(x, y) -> (y, x)
-- > routed = coapply (k, l) exchange
--
-- Rotation reverses tensor order. The argument comes last in @f ! x@
-- and first in @coapply k f@. Right closure on values corresponds to
-- left coclosure on stacks. Neither operation needs a swap.

-- $additives
-- A tensor uses both sides. A product built with 'with' offers a choice
-- between two results. 'exl' and 'exr' select one. A variable used in
-- both alternatives needs no copying. A branch that leaves it unused
-- must be able to discard it.
--
-- 'inl' and 'inr' inject into a coproduct. Use 'caseOf' to inspect a
-- value. If a computation returns the choice, bind its result first.
--
-- > choice <- select -$ input
-- > caseOf choice (\x -> left -$ (x, n)) (\y -> right -$ (y, m))
--
-- Dually, 'copair' routes an incoming choice to one of two stacks.
-- Each unused destination receives its monoid unit. A destination used
-- in both branches needs no monoid.
--
-- > route :: Either [Int] [Bool] -> ([Int], [Bool])
-- > route = runCoexpr @(G [Int] :|| G [Bool]) @(G [Int] :** G [Bool]) \(xs, ys) -> copair xs ys
--
-- @route (Left [3])@ returns @([3], [])@. Inside the runner,
-- @onLeft (copair xs ys)@ accepts a list of integers directly.
-- 'onRight' selects the Boolean input. These are the stack counterparts
-- of 'exl' and 'exr'.
--
-- 'coCase' matches a product stack. Each branch gets a destination
-- for its component and can use other outputs in scope. This needs
-- distributivity in the opposite computation category.
-- Just as 'caseOf' accepts both @a :|| b@ and @F (x || y)@,
-- 'coCase' accepts both @a :&& b@ and @G (x && y)@. In the latter
-- case the branches receive destinations for @G x@ and @G y@.
--
-- A single 'Morphism' works at either end of a judgement.
-- For example, 'injectLeft' gives both 'inl' and 'onLeft'.
--
-- > inl x    = plug x injectLeft
-- > onLeft k = plug injectLeft k
--
-- Rotating the injections gives 'projectLeft' and 'projectRight'.
-- Plug a projection into a stack to get 'onFst' or 'onSnd'. The
-- four operations for the additive units assemble tuples before
-- plugging them into 'fromZero' or 'toTop'.
--
-- > absorb (x, y)    = plug (x ** y) toTop
-- > absurd (x, z)    = plug (x ** z) fromZero
-- > onZero (k, l)    = plug fromZero (k ** l)
-- > onTop (k, t)     = plug toTop (k ** t)
--
-- 'absorb' and 'onZero' accept any pair that can be assembled.
-- 'absurd' accepts 'Zero' alone or, with distributivity, anywhere
-- in a tensor. Dually, 'onTop' accepts 'Top' alone or anywhere in
-- a tensor when the opposite category is distributive.
--
-- Products and coproducts live in the category of the formula's polarity.
-- At the dialogue pole
-- a negative product is therefore a coproduct in the value category.

-- $dialogue
-- A named output can stay in scope while you build a command. What if
-- a customer wants to /send/ the destination for a receipt to a shop?
-- In a dialogue category you can put a return address in the order.
--
-- > type Buy = F Name :** F Credit :** Receiver (F Receipt)
-- > accept :: Expr @Pole sc d '[] (Consumer Buy)
-- > accept = closed $ cont @Buy \(name, credit, reply) ->
-- >   cut (force reply) (issue -< (name, credit))
--
-- @accept@ has no free ports, so 'closed' lets us reuse it at any depth.
-- Here 'cont' builds a computation at @Consumer Buy@. 'cut' supplies
-- a value to a consumer.
-- 'thunk' packages a consumer as a value at @Receiver a@ and 'force'
-- recovers the consumer. Compare the two ways of naming a destination.
--
-- * 'mu' binds a covariable. Connect it with '(<|)' inside its scope.
-- * 'cont' binds the input of a consumer. Its caller can store the
--   consumer, pass it on, and eventually supply its input with 'cut'.
--
-- A positive 'Coexpr' consumes a value at its input focus. An 'Expr'
-- at @Consumer a@ represents that role as a negative formula. This
-- second description lets us put the address in a message.
--
-- For a shop that returns a result directly, 'lamC' moves an input
-- @a@ to the first port of @Consumer a :** b@. 'applyC' fills that port
-- and leaves @b@. 'cont' and 'cut' specialize this pair to negative 'I'
-- as the remaining output.
--
-- Use 'toPole' or 'toPole1' for positive inputs and results in this
-- model, or 'runClosedExpr' to observe a closed computation.

-- $negation
-- The shifts 'Up' and 'Dn' use the model @p@. Logical negation uses
-- the equivalence supplied by 'Proarrow.Category.Monoidal.Chirality.Chirality'.
-- At the dialogue pole the value category is @k@ and the computation
-- category is @OPPOSITE k@. For a positive formula @a@ the distinction
-- is visible in the objects.
--
-- > C (Consumer a) = OP (V a)
-- > C (Up a)       = OP (Dual (V a))
-- > V (Receiver a) = Dual (V a)
--
-- 'doubleNegV' removes logical double negation from a value and
-- 'doubleNegC' removes it from a computation. Neither undoes the shifts
-- in @Thunk a@. Use 'cutN' to supply a covalue to a computation and
-- '(##)' to pair covalues. At the pole @Covalue (Up a)@ and @Receiver a@
-- denote the same object, but expose different operations.

-- $duals
-- With IsoMix, 'mix' turns a command at negative 'I' into a value at
-- positive 'I'. A command in statement position uses this conversion
-- automatically. Use 'unmix' when the body of 'cont' returns a unit value.
-- @annihilate k x@ agrees with @mix (cut (force k) x)@.
--
-- In a star-autonomous category the dualizing negation is involutive,
-- so 'classical' recovers a value from a computation returning it.
-- Compact closure also lets 'create' introduce a wire and its dual
-- together from the unit.

-- $index
-- In a hypergraph category an index names a wire with a special
-- commutative Frobenius algebra. Reusing the index copies it. 'delta'
-- constrains two indices to agree and 'sumOver' binds a summed index.
-- A term at 'I' is a scalar. '(*^)' and '(^*)' multiply by a scalar.
--
-- In "Proarrow.Category.Instance.Mat", @delta (liftExpr f i) j@ is
-- the entry of @f@ at @i@ and @j@. Matrix multiplication sums over the
-- intermediate index @j@ and returns the output index @k@.
--
-- > \i -> sumOver \k -> sumOver \j -> delta (liftExpr f i) j *^ delta (liftExpr g j) k *^ k
--
-- The same sum in "Proarrow.Category.Instance.FinRel" asks whether
-- such an intermediate index exists.

-- $syntax
-- A port carries a @Form p s@, short for @SYN Direct p s@. The side
-- @s@ is 'P' for values or 'N' for computations. 'V' and 'C' interpret
-- these formulas as objects. 'Interp' also handles opposite variance.
-- Keeping ':**' in the syntax lets a pattern see both factors even
-- when the category's tensor does not uniquely determine them.
--
-- 'POS' and 'NEG' specialize to the identity model. 'DialogueForm'
-- specializes to the dialogue pole. Import @SYN (..)@ for constructors
-- and import aliases such as @type F@ and @type (:&&)@ separately.

-- $mirror
-- 'ToOp' and 'FromOp' change variance within one endpoint. For example,
-- @a :&& b@ abbreviates @FromOp (ToOp a :|| ToOp b)@. The shifts
-- preserve variance. 'Neg' goes from direct positive to opposite
-- negative syntax and 'CoNeg' goes back. At ports we use
-- @Consumer a = FromOp (Neg a)@ and @Covalue b = CoNeg (ToOp b)@.
--
-- 'opJudgement' exchanges the two ends and reverses tensor order.
-- A stack becomes a value in 'OpModel', and a focused input becomes
-- a focused output. 'Mirrored' preserves the names of the remaining
-- ports, including when both ends are open.
--
-- To derive an operation on stacks, rotate the stack, apply the
-- corresponding value operation, then use 'unopJudgement' to return
-- to the original model. A second forward rotation would instead
-- give @OpModel (OpModel p)@.
--
-- When a polarity is abstract, 'KnownSide' supplies the evidence
-- that it is 'P' or 'N'. This lets 'unopJudgement' recover the
-- original endpoints from a rotated arrow.

-- $contexts
-- A 'Judgement' records the interfaces at both ends. 'FreePorts'
-- lists the named ports of an interface, excluding its focus. 'IsClosed'
-- checks that the list is empty. Contexts list identifiers in descending
-- order. 'Env' puts the newest input last and the newest output first.
--
-- 'Union' computes the ports needed by terms used together. 'Merge'
-- supplies the corresponding wiring. 'Thin' accounts for ports absent
-- from one alternative. An input pattern @((x, ()), (y, z))@ at depth
-- zero gives @x@ identifier 0, @y@ identifier 1 and @z@ identifier 2.
-- Output patterns allocate identifiers from right to left.

-- $scope
-- Binding depth tells a pattern where to start allocating fresh names.
-- Arrow application and tuple assembly adapt earlier bindings to the
-- current depth. For raw terms, use 'recast' within the same scope,
-- as in @x ** lam (\\z -> recast x ** z)@.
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
-- >>> runCoexpr @(G Bool) @(G Bool) @(->) (\k -> k >- runCoexpr @(G Bool) @(G Bool) @(->) (\_ -> k)) True
-- ...
-- ...Couldn't match type...
-- ...
--
-- >>> runExpr1 @Bool @Bool @(->) (\x -> runClosedExpr @(Up (F Bool :-> F Bool)) @(->) (give (lam @(F Bool) \_ -> x)) () -< x) True
-- ...
-- ...Couldn't match type...
-- ...

-- $do
-- Import this module qualified as @Sqt@ and use @Sqt.do@. GHC supplies
-- the calls to '(>>=)' and '(>>)'. 'Match' describes the pattern on
-- the left of @<-@. 'Assemble' builds the term on the right from wires,
-- constants, units and nested tuples before the pattern binds it.
--
-- Pair values with values and computations with computations. To pair
-- a computation's result with a value, bind the result first. For
-- example, @(x, thunk m)@ pairs two values and leaves @m@ suspended.
-- Use successive binds to specify the order of effects.
--
-- The original wiring notation was inspired by Bernardy and Spiwack,
-- [Evaluating Linear Functions to Symmetric Monoidal Categories](https://arxiv.org/abs/2103.06195).
-- Their ports correspond to positive expressions, @encode@ to 'liftExpr',
-- @decode@ to 'runSqt' and @split@ to a pair pattern.
