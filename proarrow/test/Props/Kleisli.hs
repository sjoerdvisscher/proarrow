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

import Proarrow.Category.Enriched.Thin (Holds, Objects)
import Proarrow.Category.Enriched.Thin.Composition (Closure)
import Proarrow.Category.Instance.Bool (BOOL (..), Booleans)
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid, fromLinear, fromThunkable, toLinear, toThunkable)
import Proarrow.Category.Instance.Kleisli (KLEISLI (..), Kleisli (..), KleisliForget, KleisliFree)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Coclosed ()
import Proarrow.Category.Monoidal.Rev (Rev (..))
import Proarrow.Category.Monoidal.Strength (first', premon, second')
import Proarrow.Core (CAT, CategoryOf (..), Promonad (..), UN, type (+->))
import Proarrow.Functor (Prelude (..))
import Proarrow.Limit.BinaryProduct (PROD)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Star (Star, unStar)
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
            sequencedT = second' @String (liftLog right) . first' @() (liftLog left)
            Op (Writer opposite) = Op left M.** Op right
            Rev (Op (Writer reversed)) = premon (Rev (Op left)) (Rev (Op right))
            Writer paired = premon left right
            Writer tensored = left M.** right
        expect "strengths" expected (sequenced ((), ()))
        expect "opposite" expected (opposite ((), ()))
        expect "reversed tensor" (["right", "left"], ("right", "left")) (reversed ((), ()))
        expect "premon" expected (paired ((), ()))
        expect "tensor" expected (tensored ((), ()))
        expect "WriterT strengths" expected (runWriterT sequencedT ((), ()))
        expect "WriterT" expected (runWriterT (liftLog left M.** liftLog right) ((), ()))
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
        [ testCategory @(KLEISLI (Cont Void))
        , -- No terminal object, products or 'testCartesian' here: those lift to the co-Kleisli
          -- category of a 'Comonad', and @'Cont' r@ is a monad, not a comonad. They did hold at
          -- @'Cont' 'Void'@, but only because every hom-set in this group is a singleton (see the
          -- note below), not for any reason that generalises.
          testInitialObject @(KLEISLI (Cont Void))
        , kleisliCoproducts @(Cont Void)
        , testClosed @(KLEISLI (Cont Void)) (\r -> r) (\r -> r)
        , testGroup
            "Bool continuation laws"
            [ kleisliCoproducts @(Cont Bool)
            , testRepresentable @(Cont Bool) (\r -> r)
            , testClosed @(PROD (OPPOSITE (KLEISLI (Cont Bool)))) (\r -> r) (\r -> r)
            ]
        , -- The Void tests are close to vacuous: @Cont Void a b@ is @(b -> Void) -> (a -> Void)@,
          -- and every object in the palette is inhabited, so every hom-set here is a singleton and
          -- every law holds trivially. The Bool group above checks representation and the
          -- coproduct-based coclosed structure with a non-empty answer type.
          testMonoidal @(KLEISLI (Cont Void)) (\r -> r)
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
