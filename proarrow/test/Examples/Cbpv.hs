{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Call by push value in "Proarrow.Tools.Sequent": values are pure, and effects live in computations,
-- terms of 'Up', which run when they are bound. The target is 'CPS' @(m ())@ for a monad @m@. Its
-- morphisms are plain functions, and a computation of an @a@ is @(a -> m ()) -> m ()@: an action
-- of @m@ that passes its result on. With @m@ 'IO' the programs below read, print and return; the
-- tests run them in a writer monad, so that the order of the effects can be checked.
module Examples.Cbpv (test) where

import Data.Kind (Type)
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..), KleisliForget (..), KleisliFree (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding ((**))

import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal (..), Tensor)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..))
import Proarrow.Category.Monoidal.Strength (Strong)
import Proarrow.Core (CategoryOf (..), type (+->))
import Proarrow.Core qualified as P
import Proarrow.Profunctor.Corepresentable (Corepresentable)
import Proarrow.Profunctor.Instance.Costar (pattern Costar)
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Representable (Representable (index))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.State (State, pattern State)
import Proarrow.Testing (check, expect)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent
  ( DialogueForm
  , Expr
  , SYN (I, (:**))
  , Up
  , force
  , give
  , liftExpr
  , runExpr
  , thunk
  , (!)
  , (**)
  , type F
  , type (:&&)
  )
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples (Bit, BitState, Choose, alternatives, bindT, both, delayed, flipBit, twice)
import Props.Sequent.Dual (stackForce, stackThunk)

-- | The category: functions, with the actions @m ()@ as the answer object.
type K m = CPS (m () :: Type)

-- | A value type.
type V m a = F (C a) :: DialogueForm (K m) Sqt.P

-- | A computation that produces an @a@: a term of it is @(a -> m ()) -> m ()@.
type Comp m a = Up (V m a)

-- | A computation for its effect alone.
type Eff m = Up (I :: DialogueForm (K m) Sqt.P)

-- | Suspend an action until its continuation is supplied.
action :: forall m a. (Monad m) => m a -> Pole (C () :: K m) (OP (C (a -> m ())))
action m = Pole (Cps \((), k) () -> m >>= k)

act :: forall {sc} m a d. (Monad m) => m a -> Expr @Pole sc d '[] (Comp m a)
act = Sqt.operation . action

act_ :: forall {sc} m d. (Monad m) => m () -> Expr @Pole sc d '[] (Eff m)
act_ = Sqt.operation . action

effect :: forall {sc} m a d g e. (Monad m) => (a -> m ()) -> Expr @Pole sc d g (V m a) -> Expr @Pole sc e g (Eff m)
effect f = liftExpr @(Eff m) (Pole (Cps \(a, k) () -> f a >>= k))

val :: forall m a. a -> Unit ~> (C a :: K m)
val a = Cps (const a)

-- | Run a closed computation with a final continuation.
run :: (Unit ~> Dual (Dual (C a :: K m))) -> (a -> m ()) -> m ()
run (Cps p) k = p () k

-- * Programs

-- | Read in order, then share the pure sum between the message and the result.
addT :: forall m. (Monad m) => m Int -> m Int -> (String -> m ()) -> Unit ~> Dual (Dual (C Int :: K m))
addT readX readY say = Sqt.runClosed @Pole @(Comp m Int) $ Sqt.do
  x <- act readX
  y <- act readY
  s <- liftExpr @(V m Int) (Cps (uncurry (+))) (x, y)
  effect (say . ("sum " ++) . show) s
  give s

-- | Pair two thunks, then force them in reverse order.
reversedT :: forall m. (Monad m) => m () -> m () -> Unit ~> Dual (Dual (C () :: K m))
reversedT a b = Sqt.runClosed @Pole @(Eff m) $ Sqt.do
  (first, second) <- (thunk (act_ a), thunk (act_ b))
  force second
  force first

-- | Discarding a thunk leaves its effect suspended.
droppedT :: forall m. (Monad m) => m () -> Unit ~> Dual (Dual (C () :: K m))
droppedT a = Sqt.runClosed @Pole @(Eff m) $ Sqt.do
  _unused <- thunk (act_ a)
  give ()

-- | A stored computation runs at each force.
storedT :: forall m. (Monad m) => m () -> Unit ~> Dual (Dual (C () :: K m))
storedT a = Sqt.runClosed @Pole @(Eff m) $ Sqt.do
  t <- thunk (act_ a)
  force t
  force t

-- | Store a computation function and supply two different arguments.
twiceT :: forall m. (Monad m) => (Int -> m ()) -> Unit ~> Dual (Dual (C () :: K m))
twiceT say = Sqt.runClosed @Pole @(Eff m) $ Sqt.do
  f <- thunk (Sqt.lamC @(V m Int) (effect say))
  Sqt.applyC (force f) (val @m 1)
  Sqt.applyC (force f) (val @m 2)

-- * Tests

-- | The writer monad the tests run in.
type W = (,) [String]

tell :: String -> W ()
tell s = ([s], ())

-- | The effects of a program, with its result told last.
logOf :: (Unit ~> Dual (Dual (C a :: K W))) -> (a -> String) -> [String]
logOf p result = fst (run p (tell . result))

test :: TestTree
test =
  testGroup
    "Call by push value (Proarrow.Tools.Sequent)"
    [ adjunctionTests
    , testProperty "actions run in the order of the binds, and the result comes last" $
        check
          "wrong effects"
          ( logOf (addT (tell "read x" >> pure 1) (tell "read y" >> pure 2) tell) (("return " ++) . show)
              == ["read x", "read y", "sum 3", "return 3"]
          )
    , testProperty "give assembles values reused across computation binds" $ do
        let program = Sqt.runClosed @Pole @(Up (V W Int :** V W Int)) $ Sqt.do
              x <- act (tell "read x" >> pure 5)
              () <- effect (tell . show) x
              y <- act (tell "read y" >> pure 8)
              give (x, y)
        expect "values and effects" ["read x", "5", "read y", "(5,8)"] (logOf program show)
    , testProperty "thunks are made in one order, run in the other" $
        check "wrong effects" (logOf (reversedT (tell "a") (tell "b")) (const "done") == ["b", "a", "done"])
    , testProperty "a stored computation is bound without running, and runs at each force" $
        check "wrong effects" (logOf (storedT (tell "a")) (const "done") == ["a", "a", "done"])
    , testProperty "a logical double shift stays stored until explicitly run" $ do
        let program = Sqt.runClosed @Pole @(Eff W) $ Sqt.do
              t <- thunk (act_ (tell "run"))
              () <- act_ (tell "bound")
              force t
        expect "bind first" ["bound", "run", "done"] (logOf program (const "done"))
    , testProperty "a shifted term runs once and binds its result" $ do
        let readPair :: Expr @Pole sc d '[] (Up (V W Int :** V W Int))
            readPair = Sqt.operation $ action (tell "read" >> pure (2, 3))
            program = Sqt.runClosed @Pole @(Comp W Int) $ Sqt.do
              (x, y) <- readPair
              give (liftExpr @(V W Int) (Cps (uncurry (+))) (x, y))
            nested =
              Sqt.runClosed @Pole @(Comp W Int) $
                liftExpr @(Comp W Int) consume (thunk readPair, thunk (act_ (tell "tick")))
            consume = runExpr @Pole @(Sqt.Thunk (V W Int :** V W Int) :** Sqt.Dn (Eff W)) @(Comp W Int) \(pair, tick) -> Sqt.do
              (x, y) <- force pair
              () <- force tick
              give (liftExpr @(V W Int) (Cps (uncurry (+))) (x, y))
        expect "nested shifts" ["read", "tick", "5"] (logOf nested show)
        expect "bind pair" ["read", "5"] (logOf program show)
    , testProperty "a dropped computation has no effect" $
        check "wrong effects" (logOf (droppedT (tell "never")) (const "done") == ["done"])
    , testProperty "a function's effect happens at each application" $
        check "wrong effects" (logOf (twiceT (tell . ("say " ++) . show)) (const "done") == ["say 1", "say 2", "done"])
    , testProperty "bind accepts an embedded computation as its continuation result" $ do
        let step :: (C Int :: K W) ~> Dual (Dual (C Int :: K W))
            step = Cps \n k -> tell ("step " ++ show n) >> k (n + 1)
            source k = tell "source" >> k 2 >> tell "between" >> k 3
            Cps bound = bindT step
            (calls, ()) = bound source (tell . ("return " ++) . show)
        expect
          "effect order and repeated continuation calls"
          ["source", "step 2", "return 3", "between", "step 3", "return 4"]
          calls
    ]

-- * Interpret the same CBPV programs with identity, state and search

-- The same pattern works on a computation and on its returned value.
swapChoices
  :: forall {sc} {c} (p :: c +-> Type)
   . (Corepresentable p, Strong Tensor (Induced p))
  => (forall scope d. Choose p scope d) -> Sqt.Monadic @p sc 0 '[] (Bit :** Bit)
swapChoices choose = Sqt.do
  (x, y) <- Sqt.operation @p @(Up (Bit :** Bit)) (twice choose)
  ((), (z, w)) <- ((), (x, y))
  (w, z)

-- Pure matching works without either representation of p.
swapPure
  :: forall {sc} {c} (p :: c +-> Type)
   . (P.Profunctor p) => Expr @p sc 0 '[] (Bit :** Bit) -> Expr @p sc 0 '[] (Bit :** Bit)
swapPure v = Sqt.do
  (x, y) <- v
  (y, x)

-- A pure map can act on the result of a state operation.
invert :: Choose BitState sc 0
invert = Sqt.do
  x <- flipBit
  Sqt.liftExpr @(F _) not x

constant :: Bool -> Choose (->) sc d
constant b = give (bit b)

bit :: Bool -> Expr @(->) sc d '[] Bit
bit b = Sqt.assemble (\() -> b)

-- The identity interpretation makes both computation and value arrows ordinary functions.
mixed :: Choose (->) sc 0
mixed = Sqt.do
  x <- constant True
  (y, ()) <- (x, ())
  liftExpr @Bit not y

type PlainSum = F Bool Sqt.:|| F Bool
plain :: Bool -> (Either Bool Bool, Either Bool Bool)
plain = Sqt.runSqt @Bit @(PlainSum :&& PlainSum) \x -> Sqt.with @PlainSum @PlainSum (Sqt.inl x) (Sqt.inr x)

-- Both branches receive the captured value. Only the left branch
-- changes the state. Neither branch needs an explicit return address.
chooseState :: BitState (Bool, Either Bool Bool) (Bool, (Bool, Bool))
chooseState = Sqt.runExpr @BitState @(Bit :** PlainSum) @(Up (Bit :** Bit)) \(x, choice) ->
  Sqt.caseOf
    choice
    ( \b -> Sqt.do
        _ <- flipBit
        (x, b)
    )
    (\b -> give (b, x))

-- Compare the product/exponential adjunction with the Kleisli adjunction
-- of its induced promonad. Suspend a read before the flip, force it after,
-- and use the old bit twice without repeating the flip.
stateTrace
  :: forall {c} (p :: Sqt.Model c Type)
   . (Representable p, Corepresentable p, Strong Tensor (Induced p))
  => (forall {sc} d. Sqt.Monadic @p sc d '[] Bit)
  -> (forall {sc} d. Sqt.Monadic @p sc d '[] Bit)
  -> Bool
  -> Sqt.V @p (Sqt.Thunk (Bit :** Bit :** Bit :** Bit))
stateTrace flipIt readIt = Sqt.runExpr @p @Bit \input -> thunk Sqt.do
  later <- thunk readIt
  old <- flipIt
  new <- force later
  (input, old, old, new)

readBit :: Choose BitState sc d
readBit = Sqt.operation $ Costar \(s, ()) -> (s, s)

-- Translate (\x -> (x, x)) applied to flipBit. Observe both fields
-- left to right, so the second demand sees the first one's final state.
type Bits = (Bool, (Bool, Bool))

byValue :: BitState () Bits
byValue = runExpr @BitState @I @(Up (Bit :** Bit)) \() -> Sqt.do
  x <- flipBit
  (x, x)

-- Work backwards from the same observation. Build a stack that copies
-- the returned bit, so the argument only has to supply one value.
byValueBackwards :: BitState () Bits
byValueBackwards = Sqt.runCoexpr @BitState @I @(Up (Bit :** Bit)) \k -> Sqt.do
  j <- stackThunk (Sqt.liftCoexpr @Bit (\x -> (x, x)) (stackForce k))
  Sqt.liftDn @I (Sqt.runClosed flipBit) j

-- A use of a by-name variable forces its suspension. The caller builds
-- this demand first, then connects the argument to it by cobinding.
byName :: BitState () Bits
byName = Sqt.runCoexpr @BitState @I @(Up (Bit :** Bit)) \k -> Sqt.do
  j <- Sqt.liftCoexpr @(Sqt.Thunk Bit) demandBoth k
  Sqt.liftDn @I (Sqt.runClosed flipBit) j
  where
    demandBoth = runExpr @BitState @(Sqt.Thunk Bit) @(Up (Bit :** Bit)) \x -> Sqt.do
      a <- force x
      b <- force x
      (a, b)

inducedBit :: (forall sc. Choose BitState sc 0) -> Induced BitState () Bool
inducedBit m = Induced (Sqt.runExpr @BitState @I @(Up Bit) (\() -> m))

-- No tensor of state transitions is needed to sequence these arrows.
wireTrace :: Induced BitState Bool (((Bool, Bool), Bool), Bool)
wireTrace = KP.proc @Bit @(Bit :** Bit :** Bit :** Bit) \input -> Sqt.do
  old <- Kleisli (inducedBit flipBit)
  new <- Kleisli (inducedBit readBit)
  (input, old, old, new)

kleisliBit :: (forall scope. Choose BitState scope 0) -> KP.TermP (Induced BitState) sc d '[] Bit
kleisliBit m = Sqt.operation $ KleisliForget (inducedBit m)

adjunctionTests :: TestTree
adjunctionTests =
  testGroup
    "Terms over an adjunction"
    [ testProperty "call by value shares the result, call by name repeats the flip" do
        let states = [False, True]
        expect "by value" [(not s, (s, s)) | s <- states] [index byValue () s | s <- states]
        expect "by value from the output" [index byValue () s | s <- states] [index byValueBackwards () s | s <- states]
        expect "by name" [(s, (s, not s)) | s <- states] [index byName () s | s <- states]
    , testProperty "run exposes the environment of the value endpoint" do
        let ask :: Reader (OP Bool) () Bool
            ask = Reader fst
            query = Sqt.operation @(KleisliFree (Reader (OP Bool))) @(Sqt.G Bool) (KleisliFree ask)
        expect
          "both environments"
          [True, False]
          [case Sqt.runClosed query of Kleisli (Reader r) -> r (flag, ()) | flag <- [True, False]]
    , testProperty "thunk binding and cobinding compose in the same environment" do
        let bump, scale :: Reader (OP Bool) Int Int
            bump = Reader \(flag, x) -> if flag then x + 1 else x
            scale = Reader \(flag, x) -> if flag then 2 * x else 3 * x
            program = runExpr @(KleisliFree (Reader (OP Bool))) @(Sqt.Dn (Sqt.G Int)) @(Sqt.G Int) \x -> Sqt.do
              y <- thunk (liftExpr @(Sqt.G Int) (KleisliFree bump) x)
              liftExpr @(Sqt.G Int) (KleisliFree scale) y
            backwards = Sqt.runCoexpr @(KleisliFree (Reader (OP Bool))) @(Sqt.Dn (Sqt.G Int)) @(Sqt.G Int) \k -> Sqt.do
              j <- k Sqt.>- Kleisli scale
              j Sqt.>- Kleisli bump
            report :: Reader (OP Bool) Int (Int, Bool)
            report = Reader \(flag, x) -> (if flag then x + 1 else x, flag)
            open = Sqt.runCoexpr @(KleisliFree (Reader (OP Bool))) @(Sqt.Dn (Sqt.G Int)) @(Sqt.G Int :** Sqt.G Bool) \(k, l) -> Sqt.do
              j <- k Sqt.>- Kleisli scale
              (j, l) Sqt.>- Kleisli report
            composed = Coinduced (KleisliFree scale) P.. Coinduced (KleisliFree bump)
            table :: Reader (OP Bool) Int Int -> [Int]
            table (Reader f) = [f (flag, 5) | flag <- [True, False]]
        case (program, unCoinduced composed) of
          (KleisliFree actual, KleisliFree expected) -> do
            expect "Reader" (table (scale P.. bump)) (table expected)
            expect "Sqt.do" (table expected) (table actual)
            case backwards of { KleisliFree f -> expect "cobind" (table expected) (table f) }
            case open of
              KleisliFree (Reader f) -> expect "captured output" [(12, True), (15, False)] [f (flag, 5) | flag <- [True, False]]
    , testProperty "stack binding carries the captured output on the right" do
        let route = Sqt.runCoexpr @(->) @(Sqt.G Int :** Sqt.G Bool) @(Sqt.G Int :** Sqt.G Bool) \(k, l) -> Sqt.do
              j <- Sqt.liftCoexpr @(Sqt.G Int) ((+ 1) :: Int -> Int) k
              (j, l)
        expect "stack" (6, True) (route (5, True))
    , testProperty "cobinding receives a tuple of stacks implicitly" do
        let route = Sqt.runCoexpr @(KleisliFree (->)) @(Sqt.Dn (Sqt.G Int :** Sqt.G Bool)) @(Sqt.G Int :** Sqt.G Bool) \(k, l) -> Sqt.do
              j <- k Sqt.>- Kleisli ((+ 1) :: Int -> Int)
              (j, l)
        case route of
          KleisliFree f -> expect "implicit receive" (6, True) (f (5, True))
    , testProperty "cobinding a raw and a shifted input preserves the tensor pattern" do
        let route = Sqt.runCoexpr @(KleisliFree (->)) @(Sqt.Dn (Sqt.G Int :** Sqt.G Bool)) @(Sqt.G Int :** Sqt.G Bool) \(k, l) -> Sqt.do
              (x, y) <- Sqt.liftCoexpr @(F (KL Int)) (KleisliFree ((+ 1) :: Int -> Int)) k ** (l Sqt.>- Kleisli not)
              (x, y)
        case route of
          KleisliFree f -> expect "mixed inputs" (6, False) (f (5, True))
    , testProperty "rec feeds a stack back on the right" do
        let step :: (Bool, Int) -> (Int, Int)
            step (flag, u) = (2 * u, if flag then 6 else 3)
            route = Sqt.runCoexpr @(KleisliFree (->)) @(Sqt.Dn (Sqt.G Bool)) @(Sqt.G Int) \k -> Sqt.do
              rec (input, j) <- (k, j) Sqt.>- Kleisli step
              input
            -- k, input and j reserve ids 0–2 before the inner bind.
            atDepth :: forall {sc} d p g s (a :: Sqt.Form p s). Sqt.Coexpr @p sc d g a -> Sqt.Coexpr @p sc d g a
            atDepth = id
            nested = Sqt.runCoexpr @(KleisliFree (->)) @(Sqt.Dn (Sqt.G Bool)) @(Sqt.G Int) \k -> Sqt.do
              rec (input, j) <- Sqt.do
                    next <- k Sqt.>- Kleisli (succ @Int)
                    (next, atDepth @4 j) Sqt.>- Kleisli step
              atDepth @3 input
        case nested of
          KleisliFree f -> expect "reserved ids" [13, 7] (map f [True, False])
        case route of
          KleisliFree f -> expect "coinduced rec" [12, 6] (map f [True, False])
    , testProperty "coLoop feeds the left output back and keeps the result port open" do
        let step :: (Int, Bool) -> (Int, Int)
            step (u, flag) = (if flag then 6 else 3, 2 * u)
            direct = Sqt.runCoexpr @(KleisliFree (->)) @(Sqt.Dn (Sqt.G Bool)) @(Sqt.G Int) \k ->
              Sqt.coLoop @(Sqt.G Int) @(Sqt.G Bool) \j -> (j, k) Sqt.>- Kleisli step
            stack = Sqt.runCoexpr @(->) @(Sqt.Dn (Sqt.G Bool)) @(Sqt.G Int) \k ->
              Sqt.coLoop @(Sqt.G Int) @(Sqt.G Bool) \j ->
                Sqt.liftCoexpr @(Sqt.G (Int, Bool)) step (j, k)
        case direct of
          KleisliFree f -> expect "coinduced feedback" [12, 6] (map f [True, False])
        expect "stack feedback" [12, 6] (map stack [True, False])
    , testProperty "state and its induced Kleisli adjunction agree on open computations" $ do
        let direct = stateTrace @BitState flipBit readBit
            kleisli = stateTrace @(KleisliForget (Induced BitState)) (kleisliBit flipBit) (kleisliBit readBit)
            table f = [f x s | x <- [False, True], s <- [False, True]]
            expected x s = (not s, (((x, s), s), not s))
        expect "product/exponential" (table expected) (table direct)
        expect "Kleisli" (table expected) (table kleisli)
        expect "ordinary proc" (table expected) (table (index wireTrace))
    , testProperty "liftExpr feeds a pure tuple to a value morphism" $ do
        let program = Sqt.runExpr @BitState @(Bit :** Bit) @Bit \(x, y) -> Sqt.liftExpr (uncurry (&&)) (x, y)
        expect "both" True (program (True, True))
        expect "one" False (program (True, False))
    , testProperty "liftExpr feeds a pure tuple to a state operation" $ do
        let write = Costar \(s, (x, y)) -> (x, (s, y))
            program = Sqt.runExpr @BitState @Bit @(Up (Bit :** Bit)) \x ->
              Sqt.liftExpr write (x, x)
        expect "update and return" (True, (False, True)) (index program True False)
    , testProperty "tensor shares the input state while bind threads it" do
        let tupled = runExpr @BitState @I @(Up Bit :** Up Bit) (\() -> (flipBit, flipBit))
            paired = runExpr @BitState @I @(Up Bit :** Up Bit) (\() -> flipBit ** flipBit)
            states = [False, True]
        expect "tuple denotes tensor" [index paired () s | s <- states] [index tupled () s | s <- states]
        expect "two outputs" [((not s, s), (not s, s)) | s <- states] [index paired () s | s <- states]
        expect "one output" [(s, (s, not s)) | s <- states] [index (twice flipBit) () s | s <- states]
        let threaded = Sqt.runClosed (kleisliBit flipBit ** kleisliBit flipBit)
        expect "Kleisli pairing threads state" [index (twice flipBit) () s | s <- states] [threaded () s | s <- states]
    , testProperty "Kleisli pairing for State agrees with left-to-right binds" $ do
        let flipIt, readIt :: KP.TermP (State Bool) sc d '[] Bit
            flipIt = Sqt.operation $ KleisliForget (State \(s, ()) -> (not s, s))
            readIt = Sqt.operation $ KleisliForget (State \(s, ()) -> (s, s))
            sequential, reversed :: KP.TermP (State Bool) sc 0 '[] (Bit :** Bit)
            sequential = Sqt.do
              old <- flipIt
              new <- readIt
              (old, new)
            reversed = Sqt.do
              before <- readIt
              old <- flipIt
              (old, before)
            table :: (() -> Bool -> (Bool, (Bool, Bool))) -> [(Bool, (Bool, Bool))]
            table m = [m () s | s <- [False, True]]
        expect "flip before reading" [(True, (False, True)), (False, (True, False))] (table (Sqt.runClosed sequential))
        expect "read before flipping" [(True, (False, False)), (False, (True, True))] (table (Sqt.runClosed reversed))
        expect "tensor" (table (Sqt.runClosed sequential)) (table (Sqt.runClosed (flipIt ** readIt)))
    , testProperty "the same double shift in two adjunctions" $ do
        let plainShift = Sqt.runExpr @(->) @Bit \x -> thunk (give x)
            stateShift = Sqt.runExpr @BitState @Bit \x -> thunk (give x)
            bits = [True, False]
        expect "identity" bits [plainShift a | a <- bits]
        expect "state" [(s, a) | a <- bits, s <- bits] [stateShift a s | a <- bits, s <- bits]
    , testProperty "identity binds negative tensors and embedded results" $ do
        let raw :: Expr @(->) sc d '[] (Sqt.G Bool)
            raw = Sqt.operation $ const True
            program :: Sqt.Monadic @(->) sc 0 '[] (Bit :** Bit)
            program = Sqt.do
              (x, y) <- (raw, constant False)
              (y, x)
        expect "swap" (False, True) (Sqt.runClosed program ())
    , testProperty "identity gives ordinary pairing" $
        expect "pair" (True, True) (twice (constant True) ())
    , testProperty "one Sequent block binds a computation and a tuple of values" $
        expect "mixed" False (Sqt.runClosed mixed ())
    , testProperty "a value bind can return an identity computation" $ do
        let result :: Choose (->) sc 0
            result = Sqt.do
              x <- liftExpr @Bit @Bit not (\() -> True)
              give x
        expect "identity" False (Sqt.runClosed result ())
    , testProperty "pure patterns only rewire values" $
        expect "swap" (True, False) (Sqt.runClosed (give (swapPure (Sqt.assemble (bit False, bit True)))) ())
    , testProperty "a tuple pattern runs the state computation once" $
        expect "swapped" (False, (True, False)) (Sqt.runClosed (swapChoices flipBit) () False)
    , testProperty "tuple patterns preserve continuation order" $
        expect
          "answers"
          [(False, False), (True, False), (False, True), (True, True)]
          (Sqt.runClosed (swapChoices both) () (: []))
    , testProperty "returning unit keeps the state change" $ do
        let tick :: Sqt.Monadic @BitState sc 0 '[] I
            tick = Sqt.do
              _ <- flipBit
              ()
        expect "tick" (True, ()) (Sqt.runClosed tick () False)
    , testProperty "returning a thunk leaves its computation suspended" $ do
        let stored :: Sqt.Monadic @BitState sc 0 '[] (Sqt.Thunk Bit)
            stored = Sqt.do
              _ <- flipBit
              thunk flipBit
            (state, resume) = Sqt.runClosed stored () False
        expect "only the first flip ran" True state
        expect "resume the stored flip" (False, True) (resume state)
    , testProperty "a thunk in a triple stays suspended until force" $
        expect "state" (True, ((False, True), False)) (index delayed () False)
    , testProperty "state is threaded past the captured variable" $
        expect "state" (False, (False, True)) (index (twice flipBit) () False)
    , testProperty "Sequent processes a bound value without repeating its effect" $
        expect "inverted" (False, False) (Sqt.runClosed invert () True)
    , testProperty "CPS re-enters the continuation with each choice" $
        expect "answers" [(False, False), (False, True), (True, False), (True, True)] (index (twice both) () (: []))
    , testProperty "identity gives an ordinary product of sums" $
        expect "ordinary Sequent" [plain False, plain True] [alternatives (constant b) () | b <- [False, True]]
    , testProperty "ordinary Sequent infers both projections of a value product" $ do
        let left = Sqt.runSqt @(Bit :** Bit) @Bit \(x, y) -> Sqt.exl (Sqt.with x y)
            right = Sqt.runSqt @(Bit :** Bit) @Bit \(x, y) -> Sqt.exr (Sqt.with x y)
        expect "left" True (left (True, False))
        expect "right" False (right (True, False))
    , testProperty "an embedded function can be applied to a tuple" $ do
        let program = Sqt.runExpr @BitState @(F ((Bool, Bool) -> Bool) :** Bit :** Bit) @Bit \((f, x), y) -> f ! (x, y)
        expect "tuple argument" True (program ((uncurry (/=), True), False))
    , testProperty "a closure can return a suspended state operation" $ do
        let program = Sqt.runExpr @BitState @(Bit :** Bit) @(Up (Bit :** Bit :** Bit)) \(x, arg) -> Sqt.do
              f <- Sqt.lam @Bit \y -> thunk Sqt.do
                old <- flipBit
                (x, y, old)
              pending <- f ! arg
              _ <- flipBit
              force pending
        expect "captured bit, argument and old state" (False, ((True, False), True)) (index program (True, False) False)
    , testProperty "stateful case runs only the chosen branch" $ do
        expect "flip" (True, (False, True)) (index chooseState (False, Left True) False)
        expect "keep" (False, (True, False)) (index chooseState (False, Right True) False)
    , testProperty "with returns the updated state in each alternative" $
        expect "state" ((True, Left False), (True, Right False)) (index (alternatives flipBit) () False)
    , testProperty "a CPS consumer selects which alternative to observe" $ do
        let observe = index (alternatives both) ()
            report = either (\x -> [(False, x)]) (\x -> [(True, x)])
        expect "first" [(False, False), (False, True)] (observe (Left report))
        expect "second" [(True, False), (True, True)] (observe (Right report))
    , testProperty "forcing a thunk restores its computation" $
        expect "force" (Sqt.runClosed flipBit () True) (Sqt.runClosed (force (thunk flipBit)) () True)
    ]
