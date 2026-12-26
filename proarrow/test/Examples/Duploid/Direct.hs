{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Direct-style cuts over the negative fragment of SMC.
-- See Direct.md for the two readings of a single computation.
module Examples.Duploid.Direct (test) where

import Control.Arrow qualified as A
import Data.Kind (Type)
import Data.List (transpose)
import Data.Monoid (Sum (..))
import Data.Type.Equality (type (~))

import Proarrow.Category.Instance.Duploid qualified as D
import Proarrow.Category.Instance.Kleisli (Kleisli (..), KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Cut (orderedCut, unitCutN)
import Proarrow.Category.Monoidal.Strength (first', preone, second')
import Proarrow.Core (CAT)
import Proarrow.Core qualified as P
import Proarrow.Functor (FromProfunctor (..))
import Proarrow.Monoid (CommutativeMonoid)
import Proarrow.Profunctor.Instance.Arrow ()
import Proarrow.Profunctor.Instance.Costar (pattern Costar)
import Proarrow.Profunctor.Instance.HaskValue (HaskValue (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Representable (Representable (index))
import Proarrow.Promonad.Writer (Writer (..))
import Proarrow.Testing (expect)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.SMC (Expr, Form, N, P, SYN (..), mu, receive, (<|), (|>), type F, type G)
import Proarrow.Tools.SMC qualified as S
import Proarrow.Tools.SMC.Examples (Bit, BitState, flipBit)
import Proarrow.Tools.SMC.Internal.Context (CoContext, Context, Env, Local)
import Proarrow.Tools.SMC.Internal.Pattern (muTilde)
import Proarrow.Tools.SMC.Internal.Sequent
  ( In
  , Judgement (..)
  , Out
  , Sequent
  , Single
  , covar
  , cutNegative
  , cutPositive
  , plug
  , var
  )
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude
  ( Bool (..)
  , Eq
  , Integer
  , Monoid
  , Semigroup
  , Show
  , String
  , all
  , and
  , concat
  , const
  , filter
  , fst
  , length
  , map
  , not
  , snd
  , uncurry
  , ($)
  , (&&)
  , (.)
  , (==)
  , (||)
  )

same :: S.Monadic 0 '[] (Bit :** Bit :: Form BitState P)
same = S.do
  x <- flipBit
  (x, x)

again :: S.Monadic 0 '[] (Bit :** Bit :: Form BitState P)
again = S.do
  m <- S.thunk flipBit
  x <- S.force m
  y <- S.force m
  (x, y)

-- Both sorts of variables can be live at once. The middle flip
-- runs after the suspension was bound and before it is resumed.
mixed :: S.Monadic 0 '[] (Bit :** Bit :** Bit :: Form BitState P)
mixed = S.do
  x <- flipBit
  k <- S.thunk flipBit
  y <- flipBit
  z <- S.force k
  (x, y, z)

-- Each cut also works with only its half of the adjunction.
type Log = HaskValue [String] :: CAT Type
type Logged = Bit :: Form (KleisliForget Log) P

corepresentableOnly :: Log () Bool
corepresentableOnly = KP.proc @I @Bit \() -> program
  where
    event :: S.Monadic d '[] Logged
    event = S.operation $ KleisliForget (HaskValue ["event"])
    program :: S.Monadic 0 '[] Logged
    program = S.do
      x <- event
      S.give x

type Record = G Bool :: Form (Writer [String]) N

representableOnly :: Expr 0 '[] Record
representableOnly = S.do
  k <- S.thunk event
  S.force k
  where
    event :: Expr d '[] Record
    event = S.operation $ Writer (\() -> (["event"], True))

type Query = G Bool :: Form BitState N

-- All total arrows of the indicated finite types.
type Producer = Bool -> (Bool, Bool)
type Middle = (Bool, Bool) -> Bool
type Consumer = (Bool, Bool -> Bool) -> Bool

bits :: [Bool]
bits = [False, True]

tables :: [a] -> [Bool -> a]
tables xs = [\b -> if b then y else x | x <- xs, y <- xs]

producers :: [Producer]
producers = tables [(s, a) | s <- bits, a <- bits]

middles :: [Middle]
middles = [uncurry g | g <- tables (tables bits)]

consumers :: [Consumer]
consumers = [\(s, k) -> h s (k False) (k True) | h <- tables (tables (tables bits))]

produceBit :: Producer -> S.Monadic d '[] (Bit :: Form BitState P)
produceBit f = S.operation $ Costar (f . fst)

ask :: Middle -> Expr d g (Bit :: Form BitState P) -> Expr d g Query
ask g x = S.liftExpr @Query (Costar g) x

consumeBit :: Consumer -> Expr d g (Dn Query) -> Expr d g Query
consumeBit h k = S.liftExpr @Query (Costar h) k

-- The negative cut encloses the positive cut.
outside :: Producer -> Middle -> Consumer -> Expr 0 '[] Query
outside f g h = S.do
  k <- S.thunk (S.do x <- produceBit f; ask g x)
  consumeBit h k

-- The positive cut encloses the negative cut.
inside :: Producer -> Middle -> Consumer -> Expr 0 '[] Query
inside f g h = S.do
  x <- produceBit f
  k <- S.thunk (ask g x)
  consumeBit h k

-- For the two-sided cuts present ordinary categories by their homs.
type VBit = F Bool
type StateQuery = G Bool :: Form BitState N
type Reply a = G a

runPlain
  :: (Env g ~ a, Env e ~ b)
  => Sequent (->) d (g :: Context (->)) (e :: CoContext (->)) -> a -> b
runPlain (Sequent f) = f

-- Bind the same variable and covariable in opposite orders. The body
-- uses both, while the result leaves only the last output free.
boundCuts :: Producer -> Middle -> Consumer -> ([Bool], [Bool])
boundCuts f g h = (observeResult outer, observeResult inner)
  where
    outer = mu \done -> S.do
      k <- S.input (S.liftCoexpr @(Dn Query) (Costar h) done)
      x <- S.output (produceBit f)
      ask g x |> k

    inner = mu \done -> S.do
      x <- S.output (produceBit f)
      k <- S.input (S.liftCoexpr @(Dn Query) (Costar h) done)
      ask g x |> k

    observeResult :: Expr 0 '[] Query -> [Bool]
    observeResult m = [S.runClosed m () s | s <- bits]

type StateObj = D.DUPLOID BitState
type Start = D.P () :: StateObj
type Val = D.P Bool :: StateObj
type End = D.N Bool :: StateObj

-- Compare both binder orders with CBPV and Duploid in both initial states,
-- then check whether the two orders give the same answer.
compareCuts :: Producer -> Middle -> Consumer -> (Bool, Bool)
compareCuts f g h = (boundCuts f g h == (l, r) && l == run (z D.◦ (y D.• x)) && r == run ((z D.◦ y) D.• x), l == r)
  where
    x :: D.Duploid Start Val
    x = D.Duploid (Costar (f . fst))
    y :: D.Duploid Val End
    y = D.Duploid (Costar g)
    z :: D.Duploid End End
    z = D.Duploid (Costar h)
    run :: D.Duploid Start End -> [Bool]
    run (D.Duploid (Costar k)) = [k (s, ()) | s <- bits]
    l = [S.runClosed (outside f g h) () s | s <- bits]
    r = [S.runClosed (inside f g h) () s | s <- bits]

-- In this model a value preserves the state and ignores it.
isValue :: Producer -> Bool
isValue f = and [f s == (s, snd (f False)) | s <- bits]

-- A stack coming from a computation morphism has the form q (k s).
isLinear :: Consumer -> Bool
isLinear h = and [h (s, k) == h (False, \_ -> k s) | s <- bits, k <- tables bits]

readBit :: Expr d '[] Query
readBit = S.operation $ Costar fst

saved :: S.Monadic 0 '[] (Dn Query)
saved = S.do
  _ <- flipBit
  S.give (S.thunk readBit)

resumed :: Expr 0 '[] Query
resumed = S.do
  k <- saved
  S.force k

resaved :: S.Monadic 0 '[] (Dn Query)
resaved = S.give (S.thunk resumed)

observe :: S.Monadic 0 '[] (Dn Query) -> [(Bool, Bool, Bool)]
observe m = [(s', f False, f True) | s <- [False, True], let (s', f) = S.runClosed m () s]

type W = Writer [String]
type Obj = D.DUPLOID (KleisliForget W)

tick :: [String] -> W () Bool
tick log = Writer (\() -> (log, True))

tickP :: [String] -> D.Duploid (D.P () :: Obj) (D.P Bool)
tickP log = D.Duploid (KleisliForget (tick log))

positivePair :: ([String], (Bool, Bool))
positivePair = case tickP ["left"] M.** tickP ["right"] of
  D.Duploid f -> index f ((), ())

tickN :: [String] -> S.Monadic @(KleisliForget W) d '[] Bit
tickN log = S.operation $ KleisliForget (tick log)

negativePair :: [String] -> [String] -> ([String], (Bool, Bool))
negativePair l r = S.runClosed (tickN l S.** tickN r) ()

separate :: [String] -> [String] -> (([String], Bool), ([String], Bool))
separate l r =
  S.runExpr @(KleisliForget W) @I @(S.Thunk Bit :** S.Thunk Bit) (\() -> (S.thunk (tickN l), S.thunk (tickN r))) ()

producePair :: Writer [String] Bool (Bool, Bool)
producePair = Writer \x -> (["produce"], (x, not x))

compareBits :: Writer [String] (Bool, Bool) Bool
compareBits = Writer \(a, z) -> (["compare"], a == z)

-- In the writer interpretation the two outputs can travel as a returned pair.
withOutputDo :: Writer [String] (Bool, Bool) (Bool, Bool)
withOutputDo = KP.proc @(VBit :** VBit) @(VBit :** VBit) \(x, z) -> S.do
  (kept, a) <- Kleisli producePair S.-< x
  result <- Kleisli compareBits S.-< (a, z)
  (kept, result)

-- The first output bypasses the body, which captures z and binds the second.
withOutput :: Writer [String] (Bool, Bool) (Bool, Bool)
withOutput = P.dimap swap swap (orderedCut @W @Bool @Bool @Bool (P.rmap swap producePair) (P.lmap swap compareBits))
  where
    swap (a, b) = (b, a)

-- Keep one output and capture one input across the two cuts.
through :: (Bool, Bool) -> (Bool, Bool)
through = S.runExpr @(->) @(VBit :** VBit) @(Up VBit :** Reply Bool) \(x, z) ->
  mu \(kept, done) -> S.do
    a <- S.produce \next ->
      (kept, next) <| S.liftExpr @(Up VBit :** Up VBit) (\b -> (b, not b)) x
    k <- S.consume \q ->
      done <| S.liftExpr @(Reply Bool) (\(b, c) -> b && not c) (q, z)
    S.give a |> k

-- Each purchase sends its receipt to a separate port and its price
-- to the same till. Exchanging the purchases preserves the total.
newtype Cents = Cents Integer
  deriving stock (Eq, Show)
  deriving (Semigroup, Monoid) via Sum Integer

instance CommutativeMonoid Cents

-- Reuse one destination. Each use contributes to the same output.
fold :: forall m. (CommutativeMonoid m) => [m] -> m
fold xs = S.runCoexpr @(->) @I @(G m) (go xs) ()
  where
    go [] k = S.empty @(G m) k
    go (y : ys) k = S.liftCoexpr @I (y,) (k, go ys k)

-- Explicit multiplication uses k once and fixes the order of the inputs.
foldOrdered :: forall m. (Monoid m) => [m] -> m
foldOrdered xs = S.runCoexpr @(->) @I @(G m) (go xs) ()
  where
    go [] k = S.empty k
    go (y : ys) k = go ys (S.liftCoexpr @(G m) (y,) (S.append k))

-- Each step sends the head and the result of the recursive cut to k.
foldDo :: forall m. (CommutativeMonoid m) => [m] -> m
foldDo xs = S.runClosed (go xs) ()
  where
    go :: [m] -> S.Monadic @(->) d '[] (F m)
    go [] = mu \_ -> () <| S.operation P.id
    go (y : ys) = mu \k -> S.do
      rest <- S.output (go ys)
      (k <| S.give (const y)) S.** (k <| S.give rest)

-- Allocate one covariable for the entire recursion.
foldShared :: forall m. (CommutativeMonoid m) => [m] -> m
foldShared xs = S.runClosed @(->) @(Up (F m)) (mu (go xs)) ()
  where
    go [] k = S.empty @(Up (F m)) k <| S.operation P.id
    go (y : ys) k = (k <| S.give (const y)) S.** go ys k

type Purchase = G String :** G Cents

checkout :: (String, Cents) -> (String, Cents) -> ((String, String), Cents)
checkout a b = route (a, b)
  where
    route = S.runCoexpr @(->) @(Purchase :** Purchase) @((G String :** G String) :** G Cents)
      \(first, second, till) -> ((first, till), (second, till))

checkoutCut :: (String, Cents) -> (String, Cents) -> ((String, String), Cents)
checkoutCut a b = S.runClosed @(->) @((G String :** G String) :** G Cents) program ()
  where
    purchases :: Expr @(->) d '[] (Purchase :** Purchase)
    purchases = S.operation $ const (a, b)
    program = mu \(first, second, till) ->
      ((first, till), (second, till)) <| purchases

test :: TestTree
test =
  testGroup
    "Direct"
    [ testProperty "ordered fold preserves the order of a noncommutative monoid" do
        expect "empty" "" (foldOrdered [])
        expect "order" "abc" (foldOrdered ["a", "b", "c"])
        expect "reverse" "cba" (foldOrdered ["c", "b", "a"])
    , testProperty "fold sends every element to the same covariable" do
        let prices = [Cents 250, Cents 375, Cents 250]
        expect "empty" (Cents 0) (fold [])
        expect "singleton" (Cents 250) (fold [Cents 250])
        expect "shared till" (Cents 875) (fold prices)
        let baskets = [[], [Cents 250], prices]
        expect "recursive cuts" (map fold baskets) (map foldDo baskets)
        expect "shared stack" (map fold baskets) (map foldShared baskets)
    , testProperty "rec combines the feedback and the external payment at one covariable" do
        let addFee :: Cents -> (Cents, Cents)
            addFee total = (total, Cents 25)
            charge = S.runCoexpr @(KleisliFree (->)) @(Dn (G Cents)) @(G Cents) \receipt -> S.do
              rec till <- (receipt, till) S.>- Kleisli addFee
              till
        case charge of
          KleisliFree f -> expect "payment and fee" (Cents 275) (f (Cents 250))
    , testProperty "checkout keeps separate receipts and shares the till" do
        let tea = ("tea", Cents 250)
            cake = ("cake", Cents 375)
            inputs = [(tea, cake), (cake, tea), (tea, tea)]
        expect "stack and cut" (map (uncurry checkoutCut) inputs) (map (uncurry checkout) inputs)
        expect "two purchases" (("tea", "cake"), Cents 625) (checkout tea cake)
        expect "exchange" (("cake", "tea"), Cents 625) (checkout cake tea)
        expect "same purchase twice" (("tea", "tea"), Cents 500) (checkout tea tea)
    , testProperty "stack tuples associate to the left and accept the unit" do
        let request :: Expr @(->) d '[] ((G Bool :** I) :** G Bool)
            request = S.operation $ const ((True, ()), False)
            swap :: Expr @(->) 0 '[] (G Bool :** G Bool)
            swap = mu \(k, l) -> request |> (l, (), k)
        expect "swap" (False, True) (S.runClosed swap ())
    , testProperty "negative patterns bind stacks in order and skip the unit" $ do
        let swap = S.runCoexpr @Log @(G Bool :** G Bool) @((G Bool :** I) :** G Bool) \(k, (), l) -> (l, k)
        expect "pure body" ((False, ()), True) (swap (True, False))
        let partial :: Judgement Log 1 (Single (G Bool)) (Single (G Bool :** G [Bool]))
            partial = mu fst
        expect "unused component" (True, []) (unSequent partial True)
        let finish :: S.Coexpr @(->) 1 (Local 0 (Reply (Bool, Bool))) (Dn (Reply (Bool, Bool)))
            finish = Sequent (A.second not)
            result :: S.Coexpr @(->) 0 (Local 0 (Reply (Bool, Bool))) (Dn (Reply Bool :** Reply Bool))
            result = muTilde \q -> S.do
              (k, l) <- S.input finish
              S.force q |> (l, k)
        expect "embedded pair" (False, False) (unSequent result (True, False))
    , testProperty "a constant stack fills one port in the opposite category" $ do
        let (Op addTrue) =
              S.runCoexpr @(Id :: CAT (OPPOSITE Type)) @(G (OP Bool) :** G (OP Bool)) @(G (OP Bool))
                (,Op (const True))
        expect "constant port" [(False, True), (True, True)] (map addTrue bits)
    , testProperty "the same unit arrow supplies a value or a stack" $ do
        let scalar = P.id :: () -> ()
            value = S.runExpr @Log @I @(F ()) (\() -> scalar)
            stack = S.runCoexpr @Log @(G ()) @I (\() -> scalar)
        expect "value" () (value ())
        expect "stack" () (stack ())
    , testProperty "sharing a stack in the opposite category copies its input" $ do
        let share :: Judgement (Id :: CAT (OPPOSITE Type)) 0 (Single (G (OP Bool) :** G (OP Bool))) (Single (G (OP Bool)))
            share = mu \k -> k S.** k
            (Op copy) = unSequent share
        expect "shared" [(False, False), (True, True)] (map copy bits)
    , testProperty "collage composition connects a value, a command and a stack" $ do
        let v :: Expr @BitState 3 (Local 0 VBit) VBit
            v = Sequent not
            m :: Judgement BitState 3 (Single VBit) (Single StateQuery)
            m = Sequent (Costar (uncurry (&&)))
            k :: S.Coexpr @BitState 3 (Local 2 StateQuery) StateQuery
            k = Sequent not
            observeBit :: Sequent BitState 3 (Local i VBit) (Local j StateQuery) -> [Bool]
            observeBit (Sequent (((Costar f)))) = [f (s, x) | s <- bits, x <- bits]
            value = Sequent not :: Judgement BitState 3 (Single VBit) (Single VBit)
            stack = Sequent not :: Judgement BitState 3 (Single StateQuery) (Single StateQuery)
        expect "values" bits (map (unSequent (plug v value)) bits)
        expect "stacks" bits (map (unSequent (plug stack k)) bits)
        expect "before" (observeBit (cutPositive (S.give v) (plug m k))) (observeBit (plug (plug v m) k))
        expect "after" (observeBit (cutNegative (plug v m) (receive k))) (observeBit (plug v (plug m k)))
        let expected = [not (s && not x) | s <- bits, x <- bits]
        expect "left to right" expected (observeBit (plug v m |> k))
        expect "right to left" expected (observeBit (plug m k <| v))
    , testProperty "a pure stack requires no representation of the interpretation" $ do
        let invert :: S.Coexpr @Log 2 (Local 1 (G Bool)) (G Bool)
            invert = Sequent not
            identity :: Judgement Log 1 (Single (G Bool)) (Single (G Bool))
            identity = mu (\k -> k)
        expect "stack" [True, False] (map (unSequent invert) bits)
        expect "identity" bits (map (unSequent identity) bits)
    , testProperty "a sequent pattern uses SMC tuple and unit wiring" $ do
        let swap :: Judgement Log 1 (Single ((Bit :** I) :** Bit)) (Single (Bit :** Bit))
            swap = muTilde \(x, (), y) -> y S.** x
        expect "pure body" (False, True) (unSequent swap ((True, ()), False))
        let Writer swapWriter = KP.proc @I @(Bit :** Bit) \() -> S.do
              (x, y) <-
                S.operation @(KleisliForget W) @(Up (Bit :** Bit)) (KleisliForget (Writer (\() -> (["start"], (True, False)))))
              (y, x)
        expect "writer body" (["start"], (False, True)) (swapWriter ())
    , testProperty "positive outputs stay pure in a writer interpretation" $ do
        let invert :: Expr @(KleisliForget W) 1 (Local 0 Bit) Bit
            invert = Sequent not
            both :: Sequent (KleisliForget W) 2 (Local 0 Bit) '[ '(1, Bit), '(0, Bit)]
            both = Sequent (\x -> (x, unSequent invert x))
        expect "two value ports" [(False, True), (True, False)] (map (unSequent both) bits)
    , testProperty "abstractions expose fresh ports independently of a cut" $ do
        let consumer :: Judgement (->) 3 (Single Bit) (Single (Up Bit))
            consumer = muTilde S.give
            producer :: Judgement (->) 3 (Single (Dn (Up Bit))) (Single (Up Bit))
            producer = mu receive
        expect "positive identity" bits (map (unSequent consumer) bits)
        expect "negative identity" bits (map (unSequent producer) bits)
    , testProperty "a cut in each direction preserves the other input and output" $ do
        let start :: forall out. (Bool -> (Bool, Bool)) -> Out (->) 2 (Local 0 VBit) (Local out (Up VBit)) (Up VBit)
            start f = Sequent f
            finish :: forall out. In (->) 3 (Local 1 VBit) (Local out (Reply Bool)) (Dn (Up VBit))
            finish = Sequent (\(z, a) -> a && not z)
            right :: Sequent (->) 2 '[ '(1, VBit), '(0, VBit)] '[ '(1, Up VBit), '(0, Reply Bool)]
            right = S.do
              x <- S.output (start @1 (\x -> (not x, x)))
              k <- S.input (finish @0)
              plug (S.give x) k
            left :: Sequent (->) 2 '[ '(1, VBit), '(0, VBit)] '[ '(1, Reply Bool), '(0, Up VBit)]
            left = S.do
              x <- S.output (start @0 (\x -> (x, not x)))
              k <- S.input (finish @1)
              plug (S.give x) k
            inputs = [(x, z) | x <- bits, z <- bits]
        expect "fresh ports" (map (runPlain right) inputs) (map through inputs)
        expect "keep the original" [(x, not x && not z) | (x, z) <- inputs] (map (runPlain right) inputs)
        expect "keep the complement" [(x && not z, not x) | (x, z) <- inputs] (map (runPlain left) inputs)
    , testProperty "nested binders with the same formula keep the outer variable and covariable" $ do
        let start :: Bool -> Expr @(->) depth '[] (Up VBit)
            start b = Sequent (const b)
            finish :: forall out depth. Bool -> S.Coexpr @(->) depth (Local out (Reply [Bool])) (Dn (Reply [Bool]))
            finish b = Sequent (b :)
            inputs :: Expr @(->) 0 '[] (Up VBit)
            inputs = mu \done -> S.do
              x <- S.output (start True)
              _ <- S.output (start False)
              S.give x |> done
            outputs :: S.Coexpr @(->) 2 '[ '(1, Reply [Bool]), '(0, Reply [Bool])] (Dn (Reply [Bool]))
            outputs = muTilde \q -> S.do
              k <- S.input (finish @1 True)
              _ <- S.input (finish @0 False)
              S.force q |> k
        expect "outer input" True (S.runClosed inputs ())
        expect "outer output" ([True, True], [False]) (unSequent outputs [True])
    , testProperty "unused ports preserve the remaining context on either side" $ do
        let start :: Expr @(->) 3 '[] (Up VBit)
            start = Sequent (\() -> True)
            finish :: S.Coexpr @(->) 3 (Local 2 (Reply [Bool])) (Dn (Reply [Bool]))
            finish = Sequent (True :)
            empty :: Sequent (->) depth ('[] :: Context (->)) ('[] :: CoContext (->))
            empty = Sequent preone
            keep :: Sequent (->) depth (Local 0 VBit) (Local 0 (Reply Bool))
            keep = Sequent not
        expect "empty input" () (runPlain (S.output start S.>>= const empty) ())
        expect "empty output" [True] (runPlain (S.input finish S.>>= const empty) ())
        expect "discard input" False (runPlain (S.output start S.>>= const keep) True)
        expect "introduce output" ([True], False) (runPlain (S.input finish S.>>= const keep) True)
    , testProperty "discarding the value still runs the producer" $ do
        let Writer run = KP.proc @I @Bit \() -> S.do
              _ <- tickN ["start"]
              tickN ["finish"]
        expect "both effects" (["start", "finish"], True) (run ())
    , testProperty "the two shifted lifts express the same state-dependent command" $ do
        let choose s x = not s || x
            Costar fromStack = S.runExpr @BitState @Bit @Query
              \x -> S.liftUp @Query (uncurry choose) x
            Costar fromValue = S.runCoexpr @BitState @Bit @Query
              \k -> S.liftDn @Bit (\a s -> choose s a) k
            cases = [(s, a) | s <- bits, a <- bits]
        expect "stack arrow" [choose s a | (s, a) <- cases] (map fromStack cases)
        expect "value arrow" (map fromStack cases) (map fromValue cases)
    , testProperty "the sequent identities give a value and force a suspension" $ do
        let Costar giveBit = S.runExpr @BitState @Bit @(Up Bit) \x -> S.give x
            Costar forceBit = S.runExpr @BitState @(Dn Query) @Query \k -> S.force k
            Costar receiveBit = S.runCoexpr @BitState @(Dn Query) @Query receive
            Costar receivePair = S.runCoexpr @BitState @(Dn (Query :** Query)) @(Query :** Query)
              \(left, right) -> receive (right, left)
            Costar variable = unSequent (var @0 @(Bit :: Form BitState P))
            Costar covariable = unSequent (covar @0 @Query)
            both :: S.Coexpr @BitState 0 '[ '(2, Query), '(1, Query)] Query
            both = Sequent (\x -> (x, not x))
            Costar resumeBoth = unSequent (receive both)
            values = [(s, a) | s <- bits, a <- bits]
            suspensions = [(s, f) | s <- bits, f <- tables bits]
        expect "var" (map giveBit values) (map variable values)
        expect "covar" (map forceBit suspensions) (map covariable suspensions)
        expect "tuple of stacks" [(not s, s) | s <- bits] [receivePair (s, \x -> (x, not x)) | s <- bits]
        expect "force and receive" (map forceBit suspensions) (map receiveBit suspensions)
        expect "receive" [(f s, not (f s)) | (s, f) <- suspensions] (map resumeBoth suspensions)
    , testProperty "binding the last output keeps the first and captures a variable" do
        let inputs = [(x, z) | x <- bits, z <- bits]
            expected = [(["produce", "compare"], (x, not x == z)) | (x, z) <- inputs]
        expect "open cut" expected (map (index withOutput) inputs)
        expect "do bind" expected (map (index withOutputDo) inputs)
    , testProperty "a positive cut shares the returned bit" $
        expect "same" (True, (False, False)) (S.runClosed same () False)
    , testProperty "a negative cut lets each use run the flip" $
        expect "again" (False, (False, True)) (S.runClosed again () False)
    , testProperty "a suspended variable survives a positive bind" $
        expect "three flips" (True, ((False, True), False)) (S.runClosed mixed () False)
    , testProperty "the individual cuts need only one side of the adjunction" $ do
        case corepresentableOnly of
          HaskValue events -> expect "positive" ["event"] events
        expect "negative" (["event"], True) (S.runClosed representableOnly ())
    , testProperty "both binder orders agree with CBPV and duploid cuts" $ do
        let grid = [[[compareCuts f g h | g <- middles] | h <- consumers] | f <- producers]
            results = concat (concat grid)
            safe = map (map (all snd)) grid
        expect "triples" 65536 (length results)
        expect "all interpretations" True (all fst results)
        expect "observably different bracketings" 35072 (length (filter (not . snd) results))
        expect "safe for every consumer" (map isValue producers) (map and safe)
        expect "safe for every producer" (map isLinear consumers) (map and (transpose safe))
    , testProperty "resuspending moves an effect under the thunk" $ do
        expect "saved" [(True, False, True), (False, False, True)] (observe saved)
        expect "resaved" [(False, True, False), (True, True, False)] (observe resaved)
    , testProperty "negative unit cut shares the incoming state" $ do
        let flipOnce = S.runExpr @BitState @I @(Up Bit) (\() -> flipBit)
            paired = unitCutN @BitState @() fst flipOnce flipOnce
        expect "same state" [((not s, s), (not s, s)) | s <- bits] [index paired ((), ()) s | s <- bits]
        expect "SMC tensor" [index paired ((), ()) s | s <- bits] [S.runClosed (flipBit S.** flipBit) () s | s <- bits]
    , testProperty "duploid and Kleisli SMC pairing agree on effect order" $ do
        let arrow name = FromProfunctor (Writer (\() -> ([name], True)))
            pair = unFromProfunctor (arrow "left" A.*** arrow "right")
        expect "Arrow" positivePair (index pair ((), ()))
        expect "positive" (["left", "right"], (True, True)) positivePair
        expect "negative" positivePair (negativePair ["left"] ["right"])
    , testProperty "only the two ports that cross a command need restricted naturality" $ do
        let mark :: String -> Writer [String] Bool Bool
            mark name = Writer \x -> ([name], not x)
            f = Writer \x -> (["f"], (not x, x))
            g = Writer \(z, a) -> (["g"], a == z)
            run m = index m (False, True)
            cut = orderedCut @(Writer [String]) @Bool @Bool @Bool
            both = cut f g
            j = second' @Bool (mark "j")
            k = first' @Bool (mark "k")
        expect "producer input" (run (both P.. second' @Bool (mark "i"))) (run (cut (f P.. mark "i") g))
        expect "consumer output" (run (first' @Bool (mark "l") P.. both)) (run (cut f (mark "l" P.. g)))
        expect "producer output inside" (["f", "j", "g"], (True, False)) (run (cut (j P.. f) g))
        expect "producer output outside" (["f", "g", "j"], (True, False)) (run (j P.. both))
        expect "consumer input inside" (["f", "k", "g"], (False, True)) (run (cut f (g P.. k)))
        expect "consumer input outside" (["k", "f", "g"], (False, True)) (run (both P.. k))
        let pureJ = second' @Bool (P.arr not)
            pureK = first' @Bool (P.arr not)
        expect "pure residuals" (run (pureJ P.. both P.. pureK)) (run (cut (pureJ P.. f) (g P.. pureK)))
    , testProperty "a suspended tensor loses the provenance of the logs" $ do
        expect "two slots" ((["tick"], True), ([], True)) (separate ["tick"] [])
        expect "opposite slots" (([], True), (["tick"], True)) (separate [] ["tick"])
        expect "combined" (negativePair [] ["tick"]) (negativePair ["tick"] [])
    ]
