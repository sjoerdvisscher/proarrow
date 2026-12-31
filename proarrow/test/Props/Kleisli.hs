{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Props.Kleisli where

import Data.Kind (Type)
import Data.Typeable (type (:~:) (..))
import Data.Void (Void)
import GHC.Generics (Generic)
import Test.Falsify.Generator (Function (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (.))

import Proarrow.Adjunction (AdjComonad (..), AdjMonad (..), bindN, bindP)
import Proarrow.Category.Enriched.Thin (Holds, Objects)
import Proarrow.Category.Enriched.Thin.Composition (Closure)
import Proarrow.Category.Instance.Bool (BOOL (..), Booleans)
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid, fromLinear, fromThunkable, toLinear, toThunkable)
import Proarrow.Category.Instance.Kleisli (KLEISLI (..), Kleisli (..), KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Coclosed ()
import Proarrow.Category.Monoidal.Rev (Rev (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, Strong (..), first', premon, second')
import Proarrow.Colimit.BinaryCoproduct (COPROD (..), Coprod (..))
import Proarrow.Core (CAT, CategoryOf (..), Promonad (..), UN, type (+->))
import Proarrow.Functor (Prelude (..))
import Proarrow.Limit.BinaryProduct (PROD)
import Proarrow.Profunctor.Corepresentable (coindex, cotabulate)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Star (Star, unStar)
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), index, tabulate)
import Proarrow.Promonad qualified as P
import Proarrow.Promonad.Cont (Cont (..))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.Writer (Writer (..), WriterT (..), runWriterT)

import Proarrow.Testing
  ( SomeProfunctorElt (..)
  , Testable (..)
  , TestableProfunctor (..)
  , TestableType (..)
  , TestableTypeP
  , TestingEqShow (..)
  , expect
  , genSomeDef
  , invmap
  )
import Proarrow.Testing.Laws
import Props.Hask ()

-- Keep the carrier abstract so these laws cannot rely on its tensor.
kleisliCoproducts :: forall (p :: CAT Type). (P.Monad p, TestableProfunctor p, TestableTypeP p) => TestTree
kleisliCoproducts = testBinaryCoproducts @(KLEISLI p) (\r -> r)

kleisliProducts :: forall (p :: CAT Type). (P.Comonad p, TestableProfunctor p, TestableTypeP p) => TestTree
kleisliProducts = testBinaryProducts @(KLEISLI p) (\r -> r)

test :: TestTree
test =
  testGroup
    "Kleisli"
    [ testProperty "Writer and WriterT append logs in execution order" do
        let writeLog :: String -> Writer [String] () String
            writeLog name = Writer (\() -> ([name], name))
            left = writeLog "left"
            right = writeLog "right"
            liftLog :: Writer [String] () String -> WriterT [String] (->) () String
            liftLog w = WriterT (id :.: w)
            expected = (["left", "right"], ("left", "right"))
            Writer sequenced = second' @String right . first' @() left
            Kleisli (Writer leftFirst) = M.second @(KL String) (Kleisli right) . M.first @(KL ()) (Kleisli left)
            Kleisli (Writer rightFirst) = M.first @(KL String) (Kleisli left) . M.second @(KL ()) (Kleisli right)
            sequencedT = second' @String (liftLog right) . first' @() (liftLog left)
            Op (Writer opposite) = Op left M.** Op right
            Rev (Op (Writer reversed)) = premon (Rev (Op left)) (Rev (Op right))
            Writer paired = premon left right
            Writer tensored = left M.** right
        expect "strengths" expected (sequenced ((), ()))
        expect "Kleisli left first" expected (leftFirst ((), ()))
        expect "Kleisli right first" (["right", "left"], ("left", "right")) (rightFirst ((), ()))
        expect "opposite" expected (opposite ((), ()))
        expect "reversed tensor" (["right", "left"], ("right", "left")) (reversed ((), ()))
        expect "premon" expected (paired ((), ()))
        expect "tensor" expected (tensored ((), ()))
        expect "WriterT strengths" expected (runWriterT sequencedT ((), ()))
        expect "WriterT" expected (runWriterT (liftLog left M.** liftLog right) ((), ()))
    , testProperty "AdjMonad pairs like the composite on coproducts" do
        let liftSum :: (a -> b) -> AdjMonad (Id :: CAT (COPROD Type)) (COPR a) (COPR b)
            liftSum f = AdjMonad (Id (Coprod f))
            composite :: (a -> b) -> (Id :.: CorepStar (Id :: CAT (COPROD Type))) (COPR a) (COPR b)
            composite f = Id (Coprod f) :.: CorepStar id
            Coprod direct = index (liftSum not M.** liftSum (+ 1))
            Coprod original = index (composite not M.** composite (+ 1))
        mapM_ (\x -> expect "coproduct" (original x) (direct x)) [Left True, Right (3 :: Int)]
    , testProperty "AdjComonad pairs like the composite on products" do
        let liftProd :: (a -> b) -> AdjComonad Id a b
            liftProd f = AdjComonad (Id f)
            composite :: (a -> b) -> (RepCostar Id :.: Id) a b
            composite f = RepCostar id :.: Id f
            direct = coindex (liftProd not M.** liftProd (+ 1))
            original = coindex (composite not M.** composite (+ 1))
        expect "product" (original (True, 3 :: Int)) (direct (True, 3))
    , testProperty "Star and Costar sequence state changes from left to right" do
        let tick () s = (not s, s)
            f = tabulate tick :: AdjMonad (Star ((->) Bool)) () Bool
            g = tabulate tick :: AdjMonad (Costar ((,) Bool)) () Bool
            expected = (False, (False, True))
        expect "Star" expected (index (premon f f) ((), ()) False)
        expect "Costar" expected (index (premon g g) ((), ()) False)
    , testProperty "Star and Costar preserve the store at every position" do
        let peek (s, k) = k (not s)
            f = cotabulate peek :: AdjComonad (Star ((->) Bool)) Bool Bool
            g = cotabulate peek :: AdjComonad (Costar ((,) Bool)) Bool Bool
            store = (False, \s -> (s, not s))
        expect "Star" (True, False) (coindex (premon f f) store)
        expect "Costar" (True, False) (coindex (premon g g) store)
    , testProperty "both Kleisli presentations preserve the order of effects" do
        let step :: String -> Writer [String] Int Int
            step name = Writer (\x -> ([name], x + 1))
            f = step "f"
            g = step "g"
            pos x = AdjMonad (KleisliForget x)
            neg x = AdjComonad (KleisliFree x)
            AdjMonad (KleisliForget (Writer pairP)) = premon (pos f) (pos g)
            AdjComonad (KleisliFree (Writer pairN)) = premon (neg f) (neg g)
            KleisliForget (Writer positive) = bindP (KleisliForget f) (KleisliForget (second' @Bool g))
            KleisliFree (Writer negative) = bindN (KleisliFree (first' @Bool f)) (KleisliFree g)
        expect "positive pairing" (["f", "g"], (4, 6)) (pairP (3, 5))
        expect "negative pairing" (["f", "g"], (4, 6)) (pairN (3, 5))
        expect "captured input" (["f", "g"], (True, 5)) (positive (True, 3))
        expect "captured output" (["f", "g"], (5, True)) (negative (3, True))
    , testProperty "Reader pairs the same way for a noncocommutative environment" do
        -- In Hask^op splitting the environment is list concatenation.
        let readLog :: String -> Reader (OP (OP [String])) (OP ()) (OP ())
            readLog name = Reader (Op (\() -> ([name], ())))
            left = readLog "left"
            right = readLog "right"
            Reader (Op paired) = second' @(OP ()) right . first' @(OP ()) left
            Reader (Op tensored) = left M.** right
        expect "strengths" ["right", "left"] (fst (paired ((), ())))
        expect "tensor" (paired ((), ())) (tensored ((), ()))
    , testGroup
        "Maybe monad"
        [ testCategory @(KLEISLI (Star (Prelude Maybe)))
        , testInitialObject @(KLEISLI (Star (Prelude Maybe)))
        , testMonoidal @(KLEISLI (Star (Prelude Maybe))) (\r -> r)
        , testSymMonoidal @(KLEISLI (Star (Prelude Maybe))) (\r -> r)
        , testCommutativeMonoid @(KL () :: KLEISLI (Star (Prelude Maybe))) (\r -> r)
        , testCopyDiscard @(KLEISLI (Star (Prelude Maybe))) (\r -> r)
        , kleisliCoproducts @(Star (Prelude Maybe))
        , testProperty "KleisliForget turns a partial function into a Kleisli arrow" do
            let f :: Duploid (P Bool :: DUPLOID (KleisliForget (Star (Prelude Maybe)))) (N (KL Bool))
                f = fromThunkable (\b -> Prelude (if b then Just False else Nothing))
                Kleisli g = toLinear f
            expect "failure" Nothing (unPrelude (unStar g False))
            expect "success" (Just False) (unPrelude (unStar g True))
        ]
    , testGroup
        "Continuation promonad"
        [ testProperty "the first abort wins, so interchange fails" do
            let abort :: Bool -> Cont Bool () ()
                abort answer = Cont \_ _ -> answer
                run :: Cont Bool ((), ()) ((), ()) -> Bool
                run (Cont h) = h (const False) ((), ())
                skip = id :: Cont Bool () ()
            expect "left first" False (run (abort False M.** abort True))
            expect "right first" True (run ((abort False M.** skip) . (skip M.** abort True)))
        , testCategory @(KLEISLI (Cont Void))
        , testInitialObject @(KLEISLI (Cont Void))
        , kleisliCoproducts @(Cont Void)
        , testGroup
            "Bool continuation laws"
            [ kleisliCoproducts @(Cont Bool)
            , testRepresentable @(Cont Bool) (\r -> r)
            , testClosed @(PROD (OPPOSITE (KLEISLI (Cont Bool)))) (\r -> r) (\r -> r)
            ]
        ]
    , testGroup
        "Pair comonad"
        [ testCategory @(KLEISLI (Costar (Prelude Pair)))
        , testTerminalObject @(KLEISLI (Costar (Prelude Pair)))
        , -- No initial object: that lifts for a 'Monad', and @'Costar' f@ is a comonad. It did
          -- hold here because @'Pair' 'Void'@ is itself empty, which is a fact about 'Pair' rather
          -- than about comonads.
          kleisliProducts @(Costar (Prelude Pair))
        , testProperty "KleisliFree turns a function on pairs into a co-Kleisli arrow" do
            let f :: Duploid (P (KL Bool) :: DUPLOID (KleisliFree (Costar (Prelude Pair)))) (N Bool)
                f = fromLinear (\(Prelude (Pair (_, b))) -> b)
                Kleisli (Costar g) = toThunkable f
            expect "second" True (g (Prelude (Pair (False, True))))
        , testCommutativePromonad @(Costar (Prelude Pair)) (\r -> r)
        , testCartesian @(KLEISLI (Costar (Prelude Pair))) (\r -> r) (\r -> r)
        , testMonoidal @(KLEISLI (Costar (Prelude Pair))) (\r -> r)
        ]
    ]

instance (TestableTypeP p, Promonad p, TestOb a, TestOb b) => TestableType (Kleisli (a :: KLEISLI (p :: Type +-> Type)) b) where
  gen = invmap Kleisli unKleisli (gen @(p (UN KL a) (UN KL b)))
instance (TestingEqShow (p a b), Promonad p) => TestingEqShow (Kleisli (KL a :: KLEISLI (p :: Type +-> Type)) (KL b)) where
  eqP (Kleisli l) (Kleisli r) = eqP l r
  showP (Kleisli f) = "Kleisli (" ++ showP f ++ ")"
instance
  (TestableProfunctor p, TestableTypeP p, Promonad p)
  => TestableProfunctor (Kleisli :: CAT (KLEISLI (p :: Type +-> Type)))
  where
  genProfunctorElt nm = do
    SomeP p <- genProfunctorElt @p nm
    pure $ SomeP (Kleisli p)

instance (TestableProfunctor p, TestableTypeP p, Promonad p) => Testable (KLEISLI (p :: Type +-> Type)) where
  type TestOb a = (Ob a, TestOb (UN KL a))
  obFromTestOb r = r
  showOb @(KL a) = "KL " ++ showOb @_ @a
  genSome = genSomeDef @'[KL Bool, KL (), KL (Maybe Bool)]

newtype Pair a = Pair {unPair :: (a, a)}
  deriving (Eq, Show, Functor, Generic)
  deriving anyclass (Function)
instance (TestableType a) => TestableType (Pair a) where
  gen = invmap Pair unPair gen
instance (TestingEqShow a) => TestingEqShow (Pair a) where
  eqP (Pair (l1, l2)) (Pair (r1, r2)) = liftA2 (&&) (eqP l1 r1) (eqP l2 r2)
  showP (Pair (x, y)) = "Pair " ++ showP x ++ " " ++ showP y

instance Strong M.Tensor (Costar (Prelude Pair)) where
  act f = id M.** f
instance Strong RightTensor (Costar (Prelude Pair)) where
  act f = f M.** id
instance Freyd (Costar (Prelude Pair))
instance M.CommutativePromonad (Costar (Prelude Pair))

instance Promonad (Costar (Prelude Pair)) where
  id = Costar \(Prelude (Pair (x, _))) -> x
  Costar f . Costar g = Costar (\(Prelude (Pair (a, b))) -> f (Prelude (Pair (g (Prelude (Pair (a, b))), g (Prelude (Pair (b, b)))))))

instance (TestOb a, TestOb b) => TestableType (Cont Void a b) where
  gen = invmap Cont runCont gen
instance (TestOb a, TestOb b) => TestingEqShow (Cont Void a b) where
  eqP (Cont l) (Cont r) = eqP l r
  showP (Cont f) = "Cont (" ++ showP f ++ ")"
instance TestableProfunctor (Cont Void)

instance (TestOb a, TestOb b) => TestableType (Cont Bool a b) where
  gen = invmap Cont runCont gen
instance (TestOb a, TestOb b) => TestingEqShow (Cont Bool a b) where
  eqP (Cont l) (Cont r) = eqP l r
  showP (Cont f) = "Cont (" ++ showP f ++ ")"
instance TestableProfunctor (Cont Bool)

-- * The Kleisli category of a decidable promonad is enumerable

-- | Its objects are those of the base, numbered the same way.
objectsKleisli :: Objects (KLEISLI Booleans) :~: '[KL FLS, KL TRU]
objectsKleisli = Refl

-- | So it can be searched: the closure of the walking arrow's own hom still only goes upwards.
-- This only typechecks because the Kleisli category is enumerable.
kleisliReaches :: Holds (Closure (Kleisli :: CAT (KLEISLI Booleans))) (KL FLS) (KL TRU) :~: TRU
kleisliReaches = Refl

kleisliNoWayBack :: Holds (Closure (Kleisli :: CAT (KLEISLI Booleans))) (KL TRU) (KL FLS) :~: FLS
kleisliNoWayBack = Refl
