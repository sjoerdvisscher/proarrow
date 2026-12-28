{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}

-- | Put an effect in the negative category by composing with its
-- Kleisli embedding. Composition only needs the left adjoint.
module Examples.Duploid.Transform where

import Control.Arrow (Kleisli (..))
import Data.IORef (modifyIORef', newIORef, readIORef)
import Data.Kind (Type)
import Proarrow.Adjunction (AdjComonad, AdjMonad, counitRep, extendRep)
import Proarrow.Category.Instance.Kleisli (KleisliForget (..))
import Proarrow.Category.Instance.Kleisli qualified as K
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (MonoidalProfunctor ((**)))
import Proarrow.Category.Monoidal.Strength (premon)
import Proarrow.Core (CAT, CategoryOf (..), Promonad (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Arrow ()
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.HaskValue (HaskValue (..))
import Proarrow.Profunctor.Instance.Induced (Induced (..))
import Proarrow.Profunctor.Instance.Pairing (PairingP (..))
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.State qualified as State
import Proarrow.Promonad.Writer (Writer (..))
import Proarrow.Testing (expect)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent (SYN (..), type F, type G)
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples qualified as T
import Proarrow.Tools.Sequent.Internal.Sequent (Expr, Judgement (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Test.Tasty.Providers (IsTest (..), singleTest, testFailed, testPassed)
import Prelude (Bool (..), IO, Int, String, not, pure, reverse, show, snd, ($), (+), (++), (<$>), (==))

type Effect p q = p :.: K.KleisliForget q
type Transform p q = AdjMonad (Effect p q)

-- The two outer factors disappear by corepresentability. The only
-- remaining arrow is q between objects mapped by the left adjoint.
wrap
  :: forall p q a b
   . (Corepresentable p, Promonad q, Ob a, Ob b)
  => q (p %% a) (p %% b) -> Transform p q a b
wrap f = corepUniv @(Effect p q) :.: CorepStar (K.Kleisli f)

unwrap
  :: (Corepresentable p, Promonad q)
  => Transform p q a b -> q (p %% a) (p %% b)
unwrap (m :.: CorepStar k) = K.unKleisli (k . coindex m)

-- Dually, put q in the positive category and compose with the
-- co-Kleisli embedding. Only the right adjoint is needed to compose.
type Coeffect p q = K.KleisliFree q :.: p
type CoTransform p q = AdjComonad (Coeffect p q)

wrapCo
  :: forall p q a b
   . (Representable p, Promonad q, Ob a, Ob b)
  => q (p % a) (p % b) -> CoTransform p q a b
wrapCo f = RepCostar (K.Kleisli f) :.: repUniv @(Coeffect p q)

unwrapCo
  :: (Representable p, Promonad q)
  => CoTransform p q a b -> q (p % a) (p % b)
unwrapCo (RepCostar k :.: m) = K.unKleisli (index m . k)

-- StoreT Bool over the environment comonad (Int, -).
type Store = Coeffect T.BitState (Reader (OP Int))

peek :: (Bool, (Int, Bool -> a)) -> a
peek = counitRep @Store

refocus :: ((Bool, (Int, Bool -> a)) -> b) -> (Bool, (Int, Bool -> a)) -> (Bool, (Int, Bool -> b))
refocus = extendRep @Store

tick :: String -> Bool -> Writer [String] () Bool
tick label b = Writer (\() -> ([label], b))

pairAction :: Expr @(KleisliForget (Writer [String])) sc d '[] (Up T.Bit :** Up I :** Up T.Bit)
pairAction = Sqt.assemble (K.Kleisli (tick "left" False) Sqt.-< (), Sqt.give (), K.Kleisli (tick "right" True) Sqt.-< ())

swapAction :: Writer [String] () (Bool, Bool)
swapAction = KP.proc @I @(F (Bool, Bool)) \() -> Sqt.do
  (x, (), y) <- pairAction
  (y, x)

type Log = HaskValue [String] :: CAT Type

logEvents :: Log a b -> [String]
logEvents (HaskValue xs) = xs

logged :: KP.TermP Log sc 0 '[] (T.Bit :** T.Bit)
logged = Sqt.do
  x <- choose "first"
  y <- choose "second"
  (x, y)
  where
    choose :: String -> KP.TermP Log sc d '[] T.Bit
    choose name = Sqt.operation $ KleisliForget (HaskValue [name])

-- Unpacking, dropping a component and reusing the other one should
-- leave the two log entries intact.
reused :: KP.TermP Log sc 0 '[] (T.Bit :** T.Bit)
reused = Sqt.do
  (x, _) <- logged
  (x, x)

plain :: Log () (Bool, Bool)
plain = KP.proc @Sqt.I @(Sqt.F Bool Sqt.:** Sqt.F Bool) \() -> Sqt.do
  x <- K.Kleisli (HaskValue ["first"] :: Log () Bool)
  y <- K.Kleisli (HaskValue ["second"] :: Log () Bool)
  x Sqt.** y

-- The effect is in the answer. Each invocation can emit a different
-- log, even when both calls use the very same continuation.
type SearchLog = PairingP (K.KleisliForget (Writer [String])) (K.KL [(Bool, Bool)])

chooseBoth :: T.Choose SearchLog sc d
chooseBoth =
  Sqt.operation $
    Pairing
      ( K.KleisliForget
          ( Writer \((), k) ->
              let (l, xs) = k False
                  (r, ys) = k True
              in (l ++ r, xs ++ ys)
          )
      )

-- SearchLog goes from Hask to its opposite. Keep the result polarised.
swapped :: Sqt.Expr @SearchLog sc 0 '[] (Up (T.Bit :** T.Bit))
swapped = Sqt.do
  (x, y) <- Sqt.operation @SearchLog @(Up (T.Bit :** T.Bit)) (T.twice chooseBoth)
  (y, x)

type StateIO = Effect T.BitState (Kleisli IO)

-- The IO endpoint has no structural tensor. Cut in the base
-- category using the promonad induced by the composite adjunction.
step :: (Bool -> IO ()) -> Induced StateIO () Bool
step record = Induced (cotabulate (K.Kleisli (Kleisli transition)))
  where
    transition (s, ()) = do
      record s
      pure (not s, s)

data CheckIO = CheckIO
instance IsTest CheckIO where
  testOptions = pure []
  run _ CheckIO _ = do
    ref <- newIORef []
    let flipBit = step (\s -> modifyIORef' ref (s :))
        twice = KP.proc @I @(T.Bit :** T.Bit) \() -> Sqt.do
          x <- K.Kleisli flipBit
          y <- K.Kleisli flipBit
          (x, y)
    result <- index twice () False
    events <- reverse <$> readIORef ref
    pure
      if (result, events) == ((False, (False, True)), [False, True])
        then testPassed ""
        else testFailed (show (result, events))

test :: TestTree
test =
  testGroup
    "Promonads on either side of an adjunction"
    [ singleTest "state over IO keeps both effects in order" CheckIO
    , testProperty "the continuation logs each pair at the point of invocation" $ do
        let pairs = [(False, False), (False, True), (True, False), (True, True)]
            observe xy = ([show xy], [xy])
        expect "ContT over Writer" (show <$> pairs, pairs) (index (T.twice chooseBoth) () observe)
    , testProperty "a cross-category computation can return a permuted pair" $ do
        let pairs = [(False, False), (True, False), (False, True), (True, True)]
            observe xy = ([show xy], [xy])
        expect "swapped" (show <$> pairs, pairs) (Sqt.runClosed swapped () observe)
    , testProperty "a raw profunctor maps a result without a representation" $ do
        let primitive :: Log (Int, Bool) (Bool, Int)
            primitive = HaskValue ["input"]
            program = Sqt.runExpr @Log @(F (Int, Bool)) @(G Int) \x -> Sqt.liftExpr snd (Sqt.liftExpr @(G _) primitive x)
        case program of
          HaskValue events -> expect "log" ["input"] events
    , testProperty "unit binds sequence Writer effects in statement order" $ do
        let logUnit :: String -> KP.TermP (Writer [String]) sc d '[] I
            logUnit label = Sqt.operation $ KleisliForget (Writer (\() -> ([label], ())))
            program :: Writer [String] Bool Bool
            program = KP.proc @T.Bit @T.Bit \x -> Sqt.do
              logUnit "first"
              () <- logUnit "second"
              K.Kleisli (Writer (["last"],)) Sqt.-< x
            tickT :: String -> Bool -> KP.TermP (Writer [String]) sc d '[] T.Bit
            tickT label b = K.Kleisli (tick label b) Sqt.-< ()
            actions :: KP.TermP (Writer [String]) sc 0 '[] T.Bit
            actions = Sqt.do
              Sqt.operation @(KleisliForget (Writer [String])) @(Up I) $
                KleisliForget (Writer (\() -> (["first"], ())))
              tickT "second" False
              tickT "last" True
        expect "order and captured value" (["first", "second", "last"], True) (index program True)
        expect "unit and discarded bit" (index program True) (Sqt.runClosed actions ())
    , testProperty "the Kleisli pattern swaps the values and preserves effect order" $ do
        let original = KP.proc @I @(T.Bit :** I :** T.Bit) (\() -> pairAction)
            (events, ((x, ()), y)) = index original ()
        expect "tensor order" ["left", "right"] events
        expect "swap" (events, (y, x)) (index swapAction ())
    , testProperty "a raw Kleisli result binds alone or alongside a shifted result" $ do
        let raw :: Expr @(KleisliForget (Writer [String])) sc d '[] (G (K.KL Bool))
            raw = Sqt.operation $ KleisliForget (tick "raw" True)
            single :: Writer [String] () Bool
            single = KP.proc @I @T.Bit \() -> Sqt.do
              x <- raw
              Sqt.liftExpr @T.Bit not x
            paired :: Writer [String] () (Bool, Bool)
            paired = KP.proc @I @(T.Bit :** T.Bit) \() -> Sqt.do
              (x, y) <- (raw, K.Kleisli (tick "shift" False) Sqt.-< ())
              (x, y)
        expect "single" (["raw"], False) (index single ())
        expect "tensor" (["raw", "shift"], (True, False)) (index paired ())
    , testProperty "a negative product returns to Sequent as one reader action" $ do
        let readBit :: (Bool -> Bool) -> KP.TermP (Reader (OP Bool)) sc d '[] T.Bit
            readBit f = K.Kleisli (Reader (\(b, ()) -> f b)) Sqt.-< ()
            both :: Reader (OP Bool) () (Bool, Bool)
            both = KP.proc @I @(F (Bool, Bool)) \() -> Sqt.with (readBit id) (readBit not)
            swappedProduct :: Reader (OP Bool) () (Bool, Bool)
            swappedProduct = KP.proc @I @(F (Bool, Bool)) \() -> Sqt.do
              (x, y) <- Sqt.with (readBit id) (readBit not)
              (y, x)
        case swappedProduct of
          Reader f -> expect "bound product" (True, False) (f (False, ()))
        case both of
          Reader f -> do
            expect "false" (False, True) (f (False, ()))
            expect "true" (True, False) (f (True, ()))
    , testProperty "HaskValue appends in execution order" $ do
        let f, g :: Log () ()
            f = HaskValue ["first"]
            g = HaskValue ["second"]
            expected = ["first", "second"]
        expect "composition" expected (logEvents (g . f))
        expect "tensor" expected (logEvents (f ** g))
        expect "premon" expected (logEvents (premon f g))
        expect "proc" expected (logEvents plain)
        case logged of
          Sequent (KleisliForget (HaskValue actual)) -> expect "log" expected actual
    , testProperty "a pattern copies a result without repeating its action" $
        case (logged, reused) of
          ( Sequent (KleisliForget (HaskValue before))
            , Sequent (KleisliForget (HaskValue after))
            ) -> expect "log" before after
    , testProperty "a non-representable promonad composes under state" $ do
        let a, b :: Log (Bool, Int) (Bool, Int)
            a = HaskValue ["first"]
            b = HaskValue ["second"]
            enter :: Log (Bool, Int) (Bool, Int) -> Transform T.BitState Log Int Int
            enter = wrap
        expect "composition" (logEvents (b . a)) (logEvents (unwrap (enter b . enter a)))
        expect "unit" [] (logEvents (unwrap (id :: Transform T.BitState Log Int Int)))
    , testProperty "the dual composes without corepresentability of the effect" $ do
        let a, b :: Log (Bool -> Int) (Bool -> Int)
            a = HaskValue ["first"]
            b = HaskValue ["second"]
            enter :: Log (Bool -> Int) (Bool -> Int) -> CoTransform T.BitState Log Int Int
            enter = wrapCo
        expect "composition" (logEvents (b . a)) (logEvents (unwrapCo (enter b . enter a)))
        expect "unit" [] (logEvents (unwrapCo (id :: CoTransform T.BitState Log Int Int)))
    , testProperty "store over an environment extracts and extends at each position" $ do
        let values False = 3 :: Int
            values True = 7
            store = (True, (10, values))
            inspect w@(_, (offset, _)) = offset + peek w
            (position, (environment, results)) = refocus inspect store
        expect "extract" 7 (peek store)
        expect "position and environment" (True, 10) (position, environment)
        expect "extend" (13, 17) (results False, results True)
    , testProperty "state agrees with the existing StateT" $ do
        let action :: Transform T.BitState (->) () Bool
            action = wrap (\(s, ()) -> (s, s))
            update :: Transform T.BitState (->) Bool ()
            update = wrap (\(_, s) -> (s, ()))
        expect "get" (State.runStateT State.get (True, ())) (unwrap action (True, ()))
        expect "put" (State.runStateT State.put (False, True)) (unwrap update (False, True))
    ]
