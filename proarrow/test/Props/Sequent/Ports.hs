{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Wiring, fresh ports and sharing in open sequents.
module Props.Sequent.Ports (test) where

import Control.Arrow qualified as A
import Data.Kind (Type)
import Data.Monoid (Sum (..))
import Data.Type.Equality (type (~))

import Proarrow.Category.Instance.Duploid qualified as D
import Proarrow.Category.Instance.Kleisli (Kleisli (..), KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Strength (preone)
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
import Proarrow.Tools.Sequent (Expr, Form, N, P, SYN (..), mu, receive, (<|), (|>), type F, type G)
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples (Bit, BitState, checkout, fold, through)
import Proarrow.Tools.Sequent.Internal.Context (CoContext, Context, Env, Local)
import Proarrow.Tools.Sequent.Internal.Model (unrotate)
import Proarrow.Tools.Sequent.Internal.Pattern (muTilde)
import Proarrow.Tools.Sequent.Internal.Sequent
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
  , const
  , fst
  , map
  , not
  , uncurry
  , ($)
  , (&&)
  , (||)
  )

-- Each bind also works with only its half of the adjunction.
type Log = HaskValue [String] :: CAT Type
type Event = A.Kleisli ((,) [String])
type Logged = Bit :: Form (KleisliForget Event) P

corepresentableOnly :: Event () Bool
corepresentableOnly = KP.proc @I @Bit \() -> program
  where
    event :: Sqt.Monadic sc d '[] Logged
    event = Sqt.operation $ KleisliForget (A.Kleisli (\() -> (["event"], True)))
    program :: Sqt.Monadic sc 0 '[] Logged
    program = Sqt.do
      x <- event
      Sqt.give x

type Record = G Bool :: Form (Writer [String]) N

representableOnly :: Expr sc 0 '[] Record
representableOnly = Sqt.do
  k <- Sqt.thunk event
  Sqt.force k
  where
    event :: Expr sc d '[] Record
    event = Sqt.operation $ Writer (\() -> (["event"], True))

type Query = G Bool :: Form BitState N

bits :: [Bool]
bits = [False, True]

tables :: [a] -> [Bool -> a]
tables xs = [\b -> if b then y else x | x <- xs, y <- xs]

-- For the two-sided cuts present ordinary categories by their homs.
type VBit = F Bool
type Reply a = G a

runPlain
  :: (Env g ~ a, Env e ~ b)
  => Sequent (->) sc d (g :: Context (->)) (e :: CoContext (->)) -> a -> b
runPlain (Sequent f) = f

type Scalar p sc d = Sequent p sc d ('[] :: Context p) ('[] :: CoContext p)
type W = Writer [String]
type Obj = D.DUPLOID (KleisliForget W)

tick :: [String] -> W () Bool
tick log = Writer (\() -> (log, True))

tickP :: [String] -> D.Duploid (D.P () :: Obj) (D.P Bool)
tickP log = D.Duploid (KleisliForget (tick log))

positivePair :: ([String], (Bool, Bool))
positivePair = case tickP ["left"] M.** tickP ["right"] of
  D.Duploid f -> index f ((), ())

tickN :: [String] -> Sqt.Monadic @(KleisliForget W) sc d '[] Bit
tickN log = Sqt.operation $ KleisliForget (tick log)

negativePair :: [String] -> [String] -> ([String], (Bool, Bool))
negativePair l r = Sqt.runClosed (tickN l Sqt.** tickN r) ()

separate :: [String] -> [String] -> (([String], Bool), ([String], Bool))
separate l r =
  Sqt.runExpr @(KleisliForget W) @I @(Sqt.Thunk Bit :** Sqt.Thunk Bit)
    (\() -> (Sqt.thunk (tickN l), Sqt.thunk (tickN r)))
    ()

-- Each purchase sends its receipt to a separate port and its price
-- to the same till. Exchanging the purchases preserves the total.
newtype Cents = Cents Integer
  deriving stock (Eq, Show)
  deriving (Semigroup, Monoid) via Sum Integer

instance CommutativeMonoid Cents

type Purchase = G String :** G Cents

checkoutCut :: (String, Cents) -> (String, Cents) -> ((String, String), Cents)
checkoutCut a b = Sqt.runClosed @(->) @((G String :** G String) :** G Cents) program ()
  where
    purchases :: Expr @(->) sc d '[] (Purchase :** Purchase)
    purchases = Sqt.operation $ const (a, b)
    program :: Expr @(->) sc 0 '[] ((G String :** G String) :** G Cents)
    program = mu \((first, second), till) ->
      ((first, till), (second, till)) <| purchases

test :: TestTree
test =
  testGroup
    "Open ports"
    [ testProperty "one destination receives the whole list" do
        let shared xs = fold (map const xs) ()
        expect "empty" (Cents 0) (shared [])
        expect "singleton" (Cents 250) (shared [Cents 250])
        expect "shared till" (Cents 875) (shared [Cents 250, Cents 375, Cents 250])
    , testProperty "rec combines the feedback and the external payment at one covariable" do
        let addFee :: Cents -> (Cents, Cents)
            addFee total = (total, Cents 25)
            charge = Sqt.runCoexpr @(KleisliFree (->)) @(Dn (G Cents)) @(G Cents) \receipt -> Sqt.do
              rec till <- (receipt, till) Sqt.$- Kleisli addFee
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
        let request :: Expr @(->) sc d '[] ((G Bool :** I) :** G Bool)
            request = Sqt.operation $ const ((True, ()), False)
            swap :: Expr @(->) sc 0 '[] (G Bool :** G Bool)
            swap = mu \(k, l) -> request |> (l, (), k)
        expect "swap" (False, True) (Sqt.runClosed swap ())
    , testProperty "negative patterns bind stacks in order and skip the unit" $ do
        let swap = Sqt.runCoexpr @Log @(G Bool :** G Bool) @((G Bool :** I) :** G Bool) \((k, ()), l) -> (l, k)
        expect "pure body" ((False, ()), True) (swap (True, False))
        let partial :: Judgement Log () 1 (Single (G Bool)) (Single (G Bool :** G [Bool]))
            partial = mu fst
        expect "unused component" (True, []) (unSequent partial True)
        let finish :: Sqt.Coexpr @(->) () 1 (Local 0 (Reply (Bool, Bool))) (Dn (Reply (Bool, Bool)))
            finish = Sequent (A.second not)
            result :: Sqt.Coexpr @(->) () 0 (Local 0 (Reply (Bool, Bool))) (Dn (Reply Bool :** Reply Bool))
            result = muTilde \q -> Sqt.do
              (k, l) <- Sqt.input finish
              Sqt.force q |> (l, k)
        expect "embedded pair" (False, False) (unSequent result (True, False))
    , testProperty "a constant stack fills one port in the opposite category" $ do
        let (Op addTrue) =
              Sqt.runCoexpr @(Id :: CAT (OPPOSITE Type)) @(G (OP Bool) :** G (OP Bool)) @(G (OP Bool))
                (,Op (const True))
        expect "constant port" [(False, True), (True, True)] (map addTrue bits)
    , testProperty "the same unit arrow supplies a value or a stack" $ do
        let scalar = P.id :: () -> ()
            value = Sqt.runExpr @Log @I @(F ()) (\() -> scalar)
            stack = Sqt.runCoexpr @Log @(G ()) @I (\() -> scalar)
        expect "value" () (value ())
        expect "stack" () (stack ())
    , testProperty "sharing a stack in the opposite category copies its input" $ do
        let share :: Judgement (Id :: CAT (OPPOSITE Type)) () 0 (Single (G (OP Bool) :** G (OP Bool))) (Single (G (OP Bool)))
            share = mu \k -> k Sqt.** k
            (Op copy) = unSequent share
        expect "shared" [(False, False), (True, True)] (map copy bits)
    , testProperty "closed expressions and coexpressions compose at a fresh depth" $ do
        let x :: Expr @W sc 0 '[] Bit
            x = Sequent (const True)
            k :: Sqt.Coexpr @W sc 0 '[] Bit
            k = Sequent (Writer \b -> (if b then ["yes"] else ["no"], ()))
            cmd :: Scalar W sc 0
            cmd = plug (Sqt.closed x) (Sqt.closed k)
            before, after :: Scalar (Sqt.OpModel W) () 3
            before = Sqt.opSequent (Sqt.closed cmd)
            after = Sqt.closed (Sqt.opSequent cmd)
            observe :: Scalar (Sqt.OpModel W) () 3 -> ([String], ())
            observe s = case unrotate (unSequent s) of Writer f -> f ()
        expect "closed command" (["yes"], ()) (observe before)
        expect "closed after rotation" (observe before) (observe after)
    , testProperty "collage composition connects a value, a command and a stack" $ do
        let v :: Expr @BitState () 3 (Local 0 VBit) VBit
            v = Sequent not
            m :: Sqt.Morphism @BitState () 3 VBit Query
            m = Sqt.closed (Sequent (Costar (uncurry (&&))))
            k :: Sqt.Coexpr @BitState () 3 (Local 2 Query) Query
            k = Sequent not
            observeBit :: Sequent BitState () 3 (Local i VBit) (Local j Query) -> [Bool]
            observeBit (Sequent (Costar f)) = [f (s, x) | s <- bits, x <- bits]
            value = Sqt.closed (Sequent not) :: Sqt.Morphism @BitState () 3 VBit VBit
            stack = Sqt.closed (Sequent not) :: Sqt.Morphism @BitState () 3 Query Query
        expect "values" bits (map (unSequent (plug v value)) bits)
        expect "stacks" bits (map (unSequent (plug stack k)) bits)
        expect "before" (observeBit (cutPositive (Sqt.give v) (plug m k))) (observeBit (plug (plug v m) k))
        expect "after" (observeBit (cutNegative (plug v m) (receive k))) (observeBit (plug v (plug m k)))
        let expected = [not (s && not x) | s <- bits, x <- bits]
        expect "left to right" expected (observeBit (plug v m |> k))
        expect "right to left" expected (observeBit (plug m k <| v))
    , testProperty "abstractions expose fresh ports independently of a cut" $ do
        let consumer :: Judgement (->) () 3 (Single Bit) (Single (Up Bit))
            consumer = muTilde Sqt.give
            producer :: Judgement (->) () 3 (Single (Dn (Up Bit))) (Single (Up Bit))
            producer = mu receive
        expect "positive identity" bits (map (unSequent consumer) bits)
        expect "negative identity" bits (map (unSequent producer) bits)
    , testProperty "a cut in each direction preserves the other input and output" $ do
        let start :: forall out. (Bool -> (Bool, Bool)) -> Out (->) () 2 (Local 0 VBit) (Local out (Up VBit)) (Up VBit)
            start f = Sequent f
            finish :: forall out. In (->) () 3 (Local 1 VBit) (Local out (Reply Bool)) (Dn (Up VBit))
            finish = Sequent (\(z, a) -> a && not z)
            right :: Sequent (->) () 2 '[ '(1, VBit), '(0, VBit)] '[ '(1, Up VBit), '(0, Reply Bool)]
            right = Sqt.do
              x <- Sqt.output (start @1 (\x -> (not x, x)))
              k <- Sqt.input (finish @0)
              plug (Sqt.give x) k
            left :: Sequent (->) () 2 '[ '(1, VBit), '(0, VBit)] '[ '(1, Reply Bool), '(0, Up VBit)]
            left = Sqt.do
              x <- Sqt.output (start @0 (\x -> (x, not x)))
              k <- Sqt.input (finish @1)
              plug (Sqt.give x) k
            inputs = [(x, z) | x <- bits, z <- bits]
        expect "fresh ports" (map (runPlain right) inputs) (map through inputs)
        expect "keep the original" [(x, not x && not z) | (x, z) <- inputs] (map (runPlain right) inputs)
        expect "keep the complement" [(x && not z, not x) | (x, z) <- inputs] (map (runPlain left) inputs)
    , testProperty "nested binders with the same formula keep the outer variable and covariable" $ do
        let start :: Bool -> Expr @(->) sc depth '[] (Up VBit)
            start b = Sequent (const b)
            finish :: forall {sc} out depth. Bool -> Sqt.Coexpr @(->) sc depth (Local out (Reply [Bool])) (Dn (Reply [Bool]))
            finish b = Sequent (b :)
            inputs :: Expr @(->) sc 0 '[] (Up VBit)
            inputs = mu \done -> Sqt.do
              x <- Sqt.output (start True)
              _ <- Sqt.output (start False)
              Sqt.give x |> done
            outputs :: Sqt.Coexpr @(->) () 2 '[ '(1, Reply [Bool]), '(0, Reply [Bool])] (Dn (Reply [Bool]))
            outputs = muTilde \q -> Sqt.do
              k <- Sqt.input (finish @1 True)
              _ <- Sqt.input (finish @0 False)
              Sqt.force q |> k
        expect "outer input" True (Sqt.runClosed inputs ())
        expect "outer output" ([True, True], [False]) (unSequent outputs [True])
    , testProperty "unused ports preserve the remaining context on either side" $ do
        let start :: Expr @(->) () 3 '[] (Up VBit)
            start = Sequent (\() -> True)
            finish :: Sqt.Coexpr @(->) () 3 (Local 2 (Reply [Bool])) (Dn (Reply [Bool]))
            finish = Sequent (True :)
            empty :: Sequent (->) sc depth ('[] :: Context (->)) ('[] :: CoContext (->))
            empty = Sequent preone
            keep :: Sequent (->) sc depth (Local 0 VBit) (Local 0 (Reply Bool))
            keep = Sequent not
        expect "empty input" () (runPlain (Sqt.output start Sqt.>>= const empty) ())
        expect "empty output" [True] (runPlain (Sqt.input finish Sqt.>>= const empty) ())
        expect "discard input" False (runPlain (Sqt.output start Sqt.>>= const keep) True)
        expect "introduce output" ([True], False) (runPlain (Sqt.input finish Sqt.>>= const keep) True)
    , testProperty "bare commands preserve Writer log order" $ do
        let record :: String -> Scalar W sc d
            record name = Sequent (Writer (\() -> ([name], ())))
            program :: Scalar W () 0
            program = Sqt.do
              record "first"
              record "second"
            Writer run = unSequent program
            Writer repeated = unSequent (Sqt.for_ ["first", "second"] record :: Scalar W () 0)
        expect "effect order" (["first", "second"], ()) (run ())
        expect "iteration order" (run ()) (repeated ())
    , testProperty "both Kleisli models pair commands with no open ports" $ do
        let record name = Writer (\() -> ([name], ()))
            send :: String -> Scalar (KleisliForget W) () 0
            send name = Sequent (KleisliForget (record name))
            collect :: String -> Scalar (KleisliFree W) () 0
            collect name = Sequent (KleisliFree (record name))
            KleisliForget (Writer forward) = unSequent (send "first" Sqt.** send "second")
            KleisliFree (Writer backward) = unSequent (collect "first" Sqt.** collect "second")
            KleisliForget (Writer sends) = unSequent (Sqt.for_ ["first", "second"] send)
            KleisliFree (Writer collects) = unSequent (Sqt.for_ ["first", "second"] collect)
        expect "KleisliForget" (["first", "second"], ()) (forward ())
        expect "KleisliForget iteration" (forward ()) (sends ())
        expect "KleisliFree iteration" (backward ()) (collects ())
        expect "KleisliFree" (["first", "second"], ()) (backward ())
    , testProperty "discarding the value still runs the producer" $ do
        let Writer run = KP.proc @I @Bit \() -> Sqt.do
              _ <- tickN ["start"]
              tickN ["finish"]
        expect "both effects" (["start", "finish"], True) (run ())
    , testProperty "the two shifted lifts express the same state-dependent command" $ do
        let choose s x = not s || x
            Costar fromStack = Sqt.runExpr @BitState @Bit @Query
              \x -> Sqt.liftUp @Query (uncurry choose) x
            Costar fromValue = Sqt.runCoexpr @BitState @Bit @Query
              \k -> Sqt.liftDn @Bit (\a s -> choose s a) k
            cases = [(s, a) | s <- bits, a <- bits]
        expect "stack arrow" [choose s a | (s, a) <- cases] (map fromStack cases)
        expect "value arrow" (map fromStack cases) (map fromValue cases)
    , testProperty "the sequent identities give a value and force a suspension" $ do
        let Costar giveBit = Sqt.runExpr @BitState @Bit @(Up Bit) \x -> Sqt.give x
            Costar forceBit = Sqt.runExpr @BitState @(Dn Query) @Query \k -> Sqt.force k
            Costar receiveBit = Sqt.runCoexpr @BitState @(Dn Query) @Query receive
            Costar receivePair = Sqt.runCoexpr @BitState @(Dn (Query :** Query)) @(Query :** Query)
              \(left, right) -> receive (right, left)
            Costar variable = unSequent (var @0 @(Bit :: Form BitState P))
            Costar covariable = unSequent (covar @0 @Query)
            both :: Sqt.Coexpr @BitState () 0 '[ '(2, Query), '(1, Query)] Query
            both = Sequent (\x -> (x, not x))
            Costar resumeBoth = unSequent (receive both)
            values = [(s, a) | s <- bits, a <- bits]
            suspensions = [(s, f) | s <- bits, f <- tables bits]
        expect "var" (map giveBit values) (map variable values)
        expect "covar" (map forceBit suspensions) (map covariable suspensions)
        expect "tuple of stacks" [(not s, s) | s <- bits] [receivePair (s, \x -> (x, not x)) | s <- bits]
        expect "force and receive" (map forceBit suspensions) (map receiveBit suspensions)
        expect "receive" [(f s, not (f s)) | (s, f) <- suspensions] (map resumeBoth suspensions)
    , testProperty "the individual binds need only one side of the adjunction" $ do
        case corepresentableOnly of
          A.Kleisli event -> expect "positive" (["event"], True) (event ())
        expect "negative" (["event"], True) (Sqt.runClosed representableOnly ())
    , testProperty "duploid and Kleisli Sequent pairing agree on effect order" $ do
        let arrow name = FromProfunctor (Writer (\() -> ([name], True)))
            pair = unFromProfunctor (arrow "left" A.*** arrow "right")
        expect "Arrow" positivePair (index pair ((), ()))
        expect "positive" (["left", "right"], (True, True)) positivePair
        expect "negative" positivePair (negativePair ["left"] ["right"])
    , testProperty "a suspended tensor loses the provenance of the logs" $ do
        expect "two slots" ((["tick"], True), ([], True)) (separate ["tick"] [])
        expect "opposite slots" (([], True), (["tick"], True)) (separate [] ["tick"])
        expect "combined" (negativePair [] ["tick"]) (negativePair ["tick"] [])
    ]
