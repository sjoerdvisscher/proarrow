{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Call by push value in "Proarrow.Tools.SMC": values are pure, and effects live in computations,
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
import Proarrow.Tools.SMC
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
import Proarrow.Tools.SMC qualified as SMC
import Proarrow.Tools.SMC.Examples (Bit, BitState, Choose, alternatives, bindT, both, delayed, flipBit, twice)

-- | The category: functions, with the actions @m ()@ as the answer object.
type K m = CPS (m () :: Type)

-- | A value type.
type V m a = F (C a) :: DialogueForm (K m) SMC.P

-- | A computation that produces an @a@: a term of it is @(a -> m ()) -> m ()@.
type Comp m a = Up (V m a)

-- | A computation for its effect alone.
type Eff m = Up (I :: DialogueForm (K m) SMC.P)

-- | Suspend an action until its continuation is supplied.
action :: forall m a. (Monad m) => m a -> Pole (C () :: K m) (OP (C (a -> m ())))
action m = Pole (Cps \((), k) () -> m >>= k)

act :: forall m a d. (Monad m) => m a -> Expr @Pole d '[] (Comp m a)
act = SMC.operation . action

act_ :: forall m d. (Monad m) => m () -> Expr @Pole d '[] (Eff m)
act_ = SMC.operation . action

effect :: forall m a d g e. (Monad m) => (a -> m ()) -> Expr @Pole d g (V m a) -> Expr @Pole e g (Eff m)
effect f = liftExpr @(Eff m) (Pole (Cps \(a, k) () -> f a >>= k))

val :: forall m a. a -> Unit ~> (C a :: K m)
val a = Cps (const a)

-- | Run a closed computation with a final continuation.
run :: (Unit ~> Dual (Dual (C a :: K m))) -> (a -> m ()) -> m ()
run (Cps p) k = p () k

-- * Programs

-- | Read in order, then share the pure sum between the message and the result.
addT :: forall m. (Monad m) => m Int -> m Int -> (String -> m ()) -> Unit ~> Dual (Dual (C Int :: K m))
addT readX readY say = SMC.runClosed @Pole @(Comp m Int) $ SMC.do
  x <- act readX
  y <- act readY
  s <- liftExpr @(V m Int) (Cps (uncurry (+))) (x, y)
  effect (say . ("sum " ++) . show) s
  give s

-- | Pair two thunks, then force them in reverse order.
reversedT :: forall m. (Monad m) => m () -> m () -> Unit ~> Dual (Dual (C () :: K m))
reversedT a b = SMC.runClosed @Pole @(Eff m) $ SMC.do
  (first, second) <- (thunk (act_ a), thunk (act_ b))
  force second
  force first

-- | Discarding a thunk leaves its effect suspended.
droppedT :: forall m. (Monad m) => m () -> Unit ~> Dual (Dual (C () :: K m))
droppedT a = SMC.runClosed @Pole @(Eff m) $ SMC.do
  _unused <- thunk (act_ a)
  give ()

-- | A stored computation runs at each force.
storedT :: forall m. (Monad m) => m () -> Unit ~> Dual (Dual (C () :: K m))
storedT a = SMC.runClosed @Pole @(Eff m) $ SMC.do
  t <- thunk (act_ a)
  force t
  force t

-- | Store a computation function and supply two different arguments.
twiceT :: forall m. (Monad m) => (Int -> m ()) -> Unit ~> Dual (Dual (C () :: K m))
twiceT say = SMC.runClosed @Pole @(Eff m) $ SMC.do
  f <- thunk (SMC.lamC @(V m Int) (effect say))
  SMC.applyC (force f) (val @m 1)
  SMC.applyC (force f) (val @m 2)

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
    "Call by push value (Proarrow.Tools.SMC)"
    [ adjunctionTests
    , testProperty "actions run in the order of the binds, and the result comes last" $
        check
          "wrong effects"
          ( logOf (addT (tell "read x" >> pure 1) (tell "read y" >> pure 2) tell) (("return " ++) . show)
              == ["read x", "read y", "sum 3", "return 3"]
          )
    , testProperty "give assembles values reused across computation binds" $ do
        let program = SMC.runClosed @Pole @(Up (V W Int :** V W Int)) $ SMC.do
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
        let program = SMC.runClosed @Pole @(Eff W) $ SMC.do
              t <- thunk (act_ (tell "run"))
              () <- act_ (tell "bound")
              force t
        expect "bind first" ["bound", "run", "done"] (logOf program (const "done"))
    , testProperty "a shifted term runs once and binds its result" $ do
        let readPair :: Expr @Pole d '[] (Up (V W Int :** V W Int))
            readPair = SMC.operation $ action (tell "read" >> pure (2, 3))
            program = SMC.runClosed @Pole @(Comp W Int) $ SMC.do
              (x, y) <- readPair
              give (liftExpr @(V W Int) (Cps (uncurry (+))) (x, y))
            nested =
              SMC.runClosed @Pole @(Comp W Int) $
                liftExpr @(Comp W Int) consume (thunk readPair, thunk (act_ (tell "tick")))
            consume = runExpr @Pole @(SMC.Thunk (V W Int :** V W Int) :** SMC.Dn (Eff W)) @(Comp W Int) \(pair, tick) -> SMC.do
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
  :: forall {c} (p :: c +-> Type)
   . (Corepresentable p, Strong Tensor (Induced p))
  => (forall d. Choose p d) -> SMC.Monadic @p 0 '[] (Bit :** Bit)
swapChoices choose = SMC.do
  (x, y) <- SMC.operation @p @(Up (Bit :** Bit)) (twice choose)
  ((), (z, w)) <- ((), (x, y))
  (w, z)

-- Pure matching works without either representation of p.
swapPure
  :: forall {c} (p :: c +-> Type)
   . (P.Profunctor p) => Expr @p 0 '[] (Bit :** Bit) -> Expr @p 0 '[] (Bit :** Bit)
swapPure v = SMC.do
  (x, y) <- v
  (y, x)

-- A pure map can act on the result of a state operation.
invert :: Choose BitState 0
invert = SMC.do
  x <- flipBit
  SMC.liftExpr @(F _) not x

constant :: Bool -> Choose (->) d
constant b = give (bit b)

bit :: Bool -> Expr @(->) d '[] Bit
bit b = SMC.assemble (\() -> b)

-- The identity interpretation makes both computation and value arrows ordinary functions.
mixed :: Choose (->) 0
mixed = SMC.do
  x <- constant True
  (y, ()) <- (x, ())
  liftExpr @Bit not y

type PlainSum = F Bool SMC.:|| F Bool
plain :: Bool -> (Either Bool Bool, Either Bool Bool)
plain = SMC.toSMC @Bit @(PlainSum :&& PlainSum) \x -> SMC.with @PlainSum @PlainSum (SMC.inl x) (SMC.inr x)

-- Both branches receive the captured value. Only the left branch
-- changes the state. Neither branch needs an explicit return address.
chooseState :: BitState (Bool, Either Bool Bool) (Bool, (Bool, Bool))
chooseState = SMC.runExpr @BitState @(Bit :** PlainSum) @(Up (Bit :** Bit)) \(x, choice) ->
  SMC.caseOf
    choice
    ( \b -> SMC.do
        _ <- flipBit
        (x, b)
    )
    (\b -> give (b, x))

-- Compare the product/exponential adjunction with the Kleisli adjunction
-- of its induced promonad. Suspend a read before the flip, force it after,
-- and use the old bit twice without repeating the flip.
stateTrace
  :: forall {c} (p :: SMC.Model c Type)
   . (Representable p, Corepresentable p, Strong Tensor (Induced p))
  => (forall d. SMC.Monadic @p d '[] Bit)
  -> (forall d. SMC.Monadic @p d '[] Bit)
  -> Bool
  -> SMC.V @p (SMC.Thunk (Bit :** Bit :** Bit :** Bit))
stateTrace flipIt readIt = SMC.runExpr @p @Bit \input -> thunk SMC.do
  later <- thunk readIt
  old <- flipIt
  new <- force later
  (input, old, old, new)

readBit :: Choose BitState d
readBit = SMC.operation $ Costar \(s, ()) -> (s, s)

inducedBit :: Choose BitState 0 -> Induced BitState () Bool
inducedBit m = Induced (SMC.runExpr @BitState @I @(Up Bit) (\() -> m))

-- No tensor of state transitions is needed to sequence these arrows.
wireTrace :: Induced BitState Bool (((Bool, Bool), Bool), Bool)
wireTrace = KP.proc @Bit @(Bit :** Bit :** Bit :** Bit) \input -> SMC.do
  old <- Kleisli (inducedBit flipBit)
  new <- Kleisli (inducedBit readBit)
  (input, old, old, new)

kleisliBit :: Choose BitState 0 -> KP.TermP (Induced BitState) d '[] Bit
kleisliBit m = SMC.operation $ KleisliForget (inducedBit m)

adjunctionTests :: TestTree
adjunctionTests =
  testGroup
    "Terms over an adjunction"
    [ testProperty "run exposes the environment of the value endpoint" do
        let ask :: Reader (OP Bool) () Bool
            ask = Reader fst
            query = SMC.operation @(KleisliFree (Reader (OP Bool))) @(SMC.G Bool) (KleisliFree ask)
        expect
          "both environments"
          [True, False]
          [case SMC.runClosed query of Kleisli (Reader r) -> r (flag, ()) | flag <- [True, False]]
    , testProperty "thunk binding and cobinding compose in the same environment" do
        let bump, scale :: Reader (OP Bool) Int Int
            bump = Reader \(flag, x) -> if flag then x + 1 else x
            scale = Reader \(flag, x) -> if flag then 2 * x else 3 * x
            program = runExpr @(KleisliFree (Reader (OP Bool))) @(SMC.Dn (SMC.G Int)) @(SMC.G Int) \x -> SMC.do
              y <- thunk (liftExpr @(SMC.G Int) (KleisliFree bump) x)
              liftExpr @(SMC.G Int) (KleisliFree scale) y
            backwards = SMC.runCoexpr @(KleisliFree (Reader (OP Bool))) @(SMC.Dn (SMC.G Int)) @(SMC.G Int) \k -> SMC.do
              j <- k SMC.>- Kleisli scale
              j SMC.>- Kleisli bump
            report :: Reader (OP Bool) Int (Int, Bool)
            report = Reader \(flag, x) -> (if flag then x + 1 else x, flag)
            open = SMC.runCoexpr @(KleisliFree (Reader (OP Bool))) @(SMC.Dn (SMC.G Int)) @(SMC.G Int :** SMC.G Bool) \(k, l) -> SMC.do
              j <- k SMC.>- Kleisli scale
              (j, l) SMC.>- Kleisli report
            composed = Coinduced (KleisliFree scale) P.. Coinduced (KleisliFree bump)
            table :: Reader (OP Bool) Int Int -> [Int]
            table (Reader f) = [f (flag, 5) | flag <- [True, False]]
        case (program, unCoinduced composed) of
          (KleisliFree actual, KleisliFree expected) -> do
            expect "Reader" (table (scale P.. bump)) (table expected)
            expect "SMC.do" (table expected) (table actual)
            case backwards of { KleisliFree f -> expect "cobind" (table expected) (table f) }
            case open of
              KleisliFree (Reader f) -> expect "captured output" [(12, True), (15, False)] [f (flag, 5) | flag <- [True, False]]
    , testProperty "stack binding carries the captured output on the right" do
        let route = SMC.runCoexpr @(->) @(SMC.G Int :** SMC.G Bool) @(SMC.G Int :** SMC.G Bool) \(k, l) -> SMC.do
              j <- SMC.liftCoexpr @(SMC.G Int) ((+ 1) :: Int -> Int) k
              (j, l)
        expect "stack" (6, True) (route (5, True))
    , testProperty "cobinding receives a tuple of stacks implicitly" do
        let route = SMC.runCoexpr @(KleisliFree (->)) @(SMC.Dn (SMC.G Int :** SMC.G Bool)) @(SMC.G Int :** SMC.G Bool) \(k, l) -> SMC.do
              j <- k SMC.>- Kleisli ((+ 1) :: Int -> Int)
              (j, l)
        case route of
          KleisliFree f -> expect "implicit receive" (6, True) (f (5, True))
    , testProperty "cobinding a raw and a shifted input preserves the tensor pattern" do
        let route = SMC.runCoexpr @(KleisliFree (->)) @(SMC.Dn (SMC.G Int :** SMC.G Bool)) @(SMC.G Int :** SMC.G Bool) \(k, l) -> SMC.do
              (x, y) <- SMC.liftCoexpr @(F (KL Int)) (KleisliFree ((+ 1) :: Int -> Int)) k ** (l SMC.>- Kleisli not)
              (x, y)
        case route of
          KleisliFree f -> expect "mixed inputs" (6, False) (f (5, True))
    , testProperty "rec feeds a stack back on the right" do
        let step :: (Bool, Int) -> (Int, Int)
            step (flag, u) = (2 * u, if flag then 6 else 3)
            route = SMC.runCoexpr @(KleisliFree (->)) @(SMC.Dn (SMC.G Bool)) @(SMC.G Int) \k -> SMC.do
              rec (input, j) <- (k, j) SMC.>- Kleisli step
              input
            -- k, input and j reserve ids 0–2 before the inner bind.
            atDepth :: forall d p g s (a :: SMC.Form p s). SMC.Coexpr @p d g a -> SMC.Coexpr @p d g a
            atDepth = id
            nested = SMC.runCoexpr @(KleisliFree (->)) @(SMC.Dn (SMC.G Bool)) @(SMC.G Int) \k -> SMC.do
              rec (input, j) <- SMC.do
                    next <- k SMC.>- Kleisli (succ @Int)
                    (next, atDepth @4 j) SMC.>- Kleisli step
              atDepth @3 input
        case nested of
          KleisliFree f -> expect "reserved ids" [13, 7] (map f [True, False])
        case route of
          KleisliFree f -> expect "coinduced rec" [12, 6] (map f [True, False])
    , testProperty "coLoop feeds the left output back and keeps the result port open" do
        let step :: (Int, Bool) -> (Int, Int)
            step (u, flag) = (if flag then 6 else 3, 2 * u)
            direct = SMC.runCoexpr @(KleisliFree (->)) @(SMC.Dn (SMC.G Bool)) @(SMC.G Int) \k ->
              SMC.coLoop @(SMC.G Int) @(SMC.G Bool) \j -> (j, k) SMC.>- Kleisli step
            stack = SMC.runCoexpr @(->) @(SMC.Dn (SMC.G Bool)) @(SMC.G Int) \k ->
              SMC.coLoop @(SMC.G Int) @(SMC.G Bool) \j ->
                SMC.liftCoexpr @(SMC.G (Int, Bool)) step (j, k)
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
        let program = SMC.runExpr @BitState @(Bit :** Bit) @Bit \(x, y) -> SMC.liftExpr (uncurry (&&)) (x, y)
        expect "both" True (program (True, True))
        expect "one" False (program (True, False))
    , testProperty "liftExpr feeds a pure tuple to a state operation" $ do
        let write = Costar \(s, (x, y)) -> (x, (s, y))
            program = SMC.runExpr @BitState @Bit @(Up (Bit :** Bit)) \x ->
              SMC.liftExpr write (x, x)
        expect "update and return" (True, (False, True)) (index program True False)
    , testProperty "tensor shares the input state while bind threads it" do
        let tupled = runExpr @BitState @I @(Up Bit :** Up Bit) (\() -> (flipBit, flipBit))
            paired = runExpr @BitState @I @(Up Bit :** Up Bit) (\() -> flipBit ** flipBit)
            states = [False, True]
        expect "tuple denotes tensor" [index paired () s | s <- states] [index tupled () s | s <- states]
        expect "two outputs" [((not s, s), (not s, s)) | s <- states] [index paired () s | s <- states]
        expect "one output" [(s, (s, not s)) | s <- states] [index (twice flipBit) () s | s <- states]
        let threaded = SMC.runClosed (kleisliBit flipBit ** kleisliBit flipBit)
        expect "Kleisli pairing threads state" [index (twice flipBit) () s | s <- states] [threaded () s | s <- states]
    , testProperty "Kleisli pairing for State agrees with left-to-right binds" $ do
        let flipIt, readIt :: KP.TermP (State Bool) d '[] Bit
            flipIt = SMC.operation $ KleisliForget (State \(s, ()) -> (not s, s))
            readIt = SMC.operation $ KleisliForget (State \(s, ()) -> (s, s))
            sequential, reversed :: KP.TermP (State Bool) 0 '[] (Bit :** Bit)
            sequential = SMC.do
              old <- flipIt
              new <- readIt
              (old, new)
            reversed = SMC.do
              before <- readIt
              old <- flipIt
              (old, before)
            table m = [SMC.runClosed m () s | s <- [False, True]]
        expect "flip before reading" [(True, (False, True)), (False, (True, False))] (table sequential)
        expect "read before flipping" [(True, (False, False)), (False, (True, True))] (table reversed)
        expect "tensor" (table sequential) (table (flipIt ** readIt))
    , testProperty "the same double shift in two adjunctions" $ do
        let plainShift = SMC.runExpr @(->) @Bit \x -> thunk (give x)
            stateShift = SMC.runExpr @BitState @Bit \x -> thunk (give x)
            bits = [True, False]
        expect "identity" bits [plainShift a | a <- bits]
        expect "state" [(s, a) | a <- bits, s <- bits] [stateShift a s | a <- bits, s <- bits]
    , testProperty "identity binds negative tensors and embedded results" $ do
        let raw :: Expr @(->) d '[] (SMC.G Bool)
            raw = SMC.operation $ const True
            program :: SMC.Monadic @(->) 0 '[] (Bit :** Bit)
            program = SMC.do
              (x, y) <- (raw, constant False)
              (y, x)
        expect "swap" (False, True) (SMC.runClosed program ())
    , testProperty "identity gives ordinary pairing" $
        expect "pair" (True, True) (twice (constant True) ())
    , testProperty "one SMC block binds a computation and a tuple of values" $
        expect "mixed" False (SMC.runClosed mixed ())
    , testProperty "a value bind can return an identity computation" $ do
        let result :: Choose (->) 0
            result = SMC.do
              x <- liftExpr @Bit @Bit not (\() -> True)
              give x
        expect "identity" False (SMC.runClosed result ())
    , testProperty "pure patterns only rewire values" $
        expect "swap" (True, False) (SMC.runClosed (give (swapPure (SMC.assemble (bit False, bit True)))) ())
    , testProperty "a tuple pattern runs the state computation once" $
        expect "swapped" (False, (True, False)) (SMC.runClosed (swapChoices flipBit) () False)
    , testProperty "tuple patterns preserve continuation order" $
        expect
          "answers"
          [(False, False), (True, False), (False, True), (True, True)]
          (SMC.runClosed (swapChoices both) () (: []))
    , testProperty "returning unit keeps the state change" $ do
        let tick :: SMC.Monadic @BitState 0 '[] I
            tick = SMC.do
              _ <- flipBit
              ()
        expect "tick" (True, ()) (SMC.runClosed tick () False)
    , testProperty "returning a thunk leaves its computation suspended" $ do
        let stored :: SMC.Monadic @BitState 0 '[] (SMC.Thunk Bit)
            stored = SMC.do
              _ <- flipBit
              thunk flipBit
            (state, resume) = SMC.runClosed stored () False
        expect "only the first flip ran" True state
        expect "resume the stored flip" (False, True) (resume state)
    , testProperty "a thunk in a triple stays suspended until force" $
        expect "state" (True, ((False, True), False)) (index delayed () False)
    , testProperty "state is threaded past the captured variable" $
        expect "state" (False, (False, True)) (index (twice flipBit) () False)
    , testProperty "SMC processes a bound value without repeating its effect" $
        expect "inverted" (False, False) (SMC.runClosed invert () True)
    , testProperty "CPS re-enters the continuation with each choice" $
        expect "answers" [(False, False), (False, True), (True, False), (True, True)] (index (twice both) () (: []))
    , testProperty "identity gives an ordinary product of sums" $
        expect "ordinary SMC" [plain False, plain True] [alternatives (constant b) () | b <- [False, True]]
    , testProperty "ordinary SMC infers both projections of a value product" $ do
        let left = SMC.toSMC @(Bit :** Bit) @Bit \(x, y) -> SMC.exl (SMC.with x y)
            right = SMC.toSMC @(Bit :** Bit) @Bit \(x, y) -> SMC.exr (SMC.with x y)
        expect "left" True (left (True, False))
        expect "right" False (right (True, False))
    , testProperty "an embedded function can be applied to a tuple" $ do
        let program = SMC.runExpr @BitState @(F ((Bool, Bool) -> Bool) :** Bit :** Bit) @Bit \(f, x, y) -> f ! (x, y)
        expect "tuple argument" True (program ((uncurry (/=), True), False))
    , testProperty "a closure can return a suspended state operation" $ do
        let program = SMC.runExpr @BitState @(Bit :** Bit) @(Up (Bit :** Bit :** Bit)) \(x, arg) -> SMC.do
              f <- SMC.lam @Bit \y -> thunk SMC.do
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
        expect "force" (SMC.runClosed flipBit () True) (SMC.runClosed (force (thunk flipBit)) () True)
    ]
