{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE OverloadedLists #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Props.FinRel where

import Data.Type.Nat (Nat (..), Nat0, Nat1, Nat2, Nat3, SNatI, snat, snatToNat)
import Test.Falsify.Generator (Function (..), elem)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (elem, repeat)

import Proarrow.Adjunction (AdjComonad, AdjMonad, Adjunction)
import Proarrow.Category.Instance.FinRel (Bitstring, FINREL (..), FinRel (..))
import Proarrow.Category.Instance.Kleisli (KleisliForget, KleisliFree)
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Premonoidal (..))
import Proarrow.Category.Monoidal.Chirality (turn)
import Proarrow.Category.Monoidal.Cut (NegativeCut, PositiveCut)
import Proarrow.Category.Monoidal.Dialogue (Pole (..))
import Proarrow.Core (CAT, (\\), type (+->), type (~>))
import Proarrow.Core qualified as P
import Proarrow.Profunctor.Corepresentable (coindex, cotabulate, withObCorep, type (%%))
import Proarrow.Profunctor.Instance.Composition (type (:.:))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Pairing (PairingP (..), fromPole, swapPairing, toPole)
import Proarrow.Profunctor.Representable (CorepStar, RepCostar, index, tabulate, withObRep, type (%))
import Proarrow.Promonad.Reader (Reader)
import Proarrow.Promonad.Writer (Writer (..))

import Proarrow.Testing
  ( SomeOf (..)
  , SomeProfunctorElt (..)
  , TestObIsOb
  , Testable (..)
  , TestableProfunctor (..)
  , TestableType (..)
  , TestingEqShow (..)
  , expect
  , genNamed
  , genOb
  , genSomeDef
  , invmap
  , testObFromOb
  , withTestOb2Def
  , pattern GenNonEmpty
  )
import Proarrow.Testing.Laws
import Props.Hask ()
import Props.Mat ()

test :: TestTree
test =
  testGroup
    "FinRel"
    [ testCategory @FINREL
    , testCuts @(Id :: CAT FINREL) "Identity cuts"
    , testCuts @(Pole @FINREL) "Pole cuts"
    , testCuts @WriterPairing "Writer pairing cuts"
    , testDagger @FINREL
    , testTerminalObject @FINREL
    , testInitialObject @FINREL
    , testBinaryProducts_ @FINREL
    , testBinaryCoproducts_ @FINREL
    , testMonoidal_ @FINREL
    , testGroup
        "Identity preserves the tensor"
        [ testStrongMonoidalRep @(Id :: CAT FINREL) (\ @a @b -> withTestOb2Def @a @b) (\ @a @b -> withTestOb2Def @a @b) (\r -> r)
        , testStrongMonoidalCorep @(Id :: CAT FINREL)
            (\ @a @b -> withTestOb2Def @a @b)
            (\ @a @b -> withTestOb2Def @a @b)
            (\r -> r)
        ]
    , testSymMonoidal_ @FINREL
    , testDistributive_ @FINREL
    , testClosed_ @FINREL
    , testDialogue_ @FINREL
    , testStarAutonomous_ @FINREL
    , testIsoMix_ @FINREL
    , testCompactClosed_ @FINREL
    , testTraced_ @FINREL
    , testGroup
        "AdjMonad KleisliForget"
        [ testPromonad @AdjMonadWriter
        , testRepresentable_ @AdjMonadWriter
        , testMonStrong_ @AdjMonadWriter
        , testFreyd_ @AdjMonadWriter
        , testProperty "co-Yoneda preserves composition" do
            Some @a <- genOb @FINREL
            Some @b <- genOb @FINREL
            Some @c <- genOb @FINREL
            withObRep @AdjMonadWriter @b $ withObRep @AdjMonadWriter @c do
              f <- tabulate @AdjMonadWriter @b @a <$> genNamed "f"
              g <- tabulate @AdjMonadWriter @c @b <$> genNamed "g"
              let f' = tabulate @(Forget :.: CorepStar Forget) @b @a (index f)
                  g' = tabulate @(Forget :.: CorepStar Forget) @c @b (index g)
              expect "same composition" True =<< eqP (index (g' P.. f')) (index (g P.. f))
        ]
    , testGroup
        "AdjComonad KleisliFree"
        [ testPromonad @AdjComonadWriter
        , testCorepresentable_ @AdjComonadWriter
        , testMonStrong_ @AdjComonadWriter
        , testFreyd_ @AdjComonadWriter
        , testProperty "co-Yoneda preserves composition" do
            Some @a <- genOb @FINREL
            Some @b <- genOb @FINREL
            Some @c <- genOb @FINREL
            withObCorep @AdjComonadWriter @a $ withObCorep @AdjComonadWriter @b do
              f <- cotabulate @AdjComonadWriter @a @b <$> genNamed "f"
              g <- cotabulate @AdjComonadWriter @b @c <$> genNamed "g"
              let f' = cotabulate @(RepCostar Free :.: Free) @a @b (coindex f)
                  g' = cotabulate @(RepCostar Free :.: Free) @b @c (coindex g)
              expect "same composition" True =<< eqP (coindex (g' P.. f')) (coindex (g P.. f))
        ]
    , testGroup
        "Pole"
        [ testAdjunction_ @(Pole @FINREL)
        , testChirality_ @(Pole @FINREL)
        , testProperty "turn exchanges the inputs of the underlying pairing" do
            SomeP f@(Pole _) <- genProfunctorElt @(Pole @FINREL) "f"
            expect "exchange" True =<< eqP (turn f) (toPole (swapPairing (fromPole f)))
        ]
    , testGroup
        "Writer pairing"
        [ testProfunctor @WriterPairing
        , testAdjunction_ @WriterPairing
        , testGroup "AdjMonad" [testFreyd_ @(AdjMonad WriterPairing)]
        , testGroup "AdjComonad" [testFreyd_ @(AdjComonad WriterPairing)]
        , testChirality_ @WriterPairing
        ]
    , -- the tensor-hom (currying) adjunction @(FR Nat2 '**' -) ⊣ (FR Nat2 '~~>' -)@
      testAdjunction_ @(Reader (OP (FR Nat2)) :: FINREL +-> FINREL)
    , testMonStrong_ @(Reader (OP (FR Nat2)) :: FINREL +-> FINREL)
    , testGroup "Writer" [testCommutativePromonad @(Writer (FR Nat2) :: FINREL +-> FINREL) (\ @a @b -> withTestOb2Def @a @b)]
    , testGroup
        "Reader"
        [ testCommutativePromonad @(Reader (OP (FR Nat2)) :: FINREL +-> FINREL) (\ @a @b -> withTestOb2Def @a @b)
        , testFreyd_ @(Reader (OP (FR Nat2)) :: FINREL +-> FINREL)
        ]
    , testGroup "Id" [testFreyd_ @(Id :: CAT FINREL)]
    , testMonCostrong_ @FinRel
    , testGroup "Id -| Id" [testProadjunction @(Id :: CAT FINREL) @Id]
    , testGroup "Writer -| Reader" [testProadjunction @(Writer (FR Nat2) :: FINREL +-> FINREL) @(Reader (OP (FR Nat2)))]
    , testGroup "Id procomonad" [testProcomonad @(Id :: CAT FINREL)]
    , testGroup "Writer procomonad" [testProcomonad @(Writer (FR Nat2) :: FINREL +-> FINREL)]
    , testGroup "Reader procomonad" [testProcomonad @(Reader (OP (FR Nat2)) :: FINREL +-> FINREL)]
    , testHypergraph_ @FINREL
    , testCopyDiscard_ @FINREL
    , testCommutativeMonoid_ @(FR Nat0)
    , testCommutativeMonoid_ @(FR Nat1)
    , testCommutativeMonoid_ @(FR Nat2)
    , testCommutativeMonoid_ @(FR Nat3)
    , -- morphism addition on a homset: a commutative monoid that is not Frobenius
      testCommutativeMonoid @(Id (FR Nat2) (FR Nat2)) (\r -> r)
    , testComonoid_ @(FR Nat0)
    , testComonoid_ @(FR Nat1)
    , testComonoid_ @(FR Nat2)
    , testComonoid_ @(FR Nat3)
    ]

instance Testable FINREL where
  showOb @(FR a) = show $ snatToNat $ snat @a
  genSome = genSomeDef @'[FR Z, FR (S Z), FR (S (S Z)), FR (S (S (S Z)))]
  genSomeSmall = genSomeDef @'[FR Z, FR (S Z), FR (S (S Z))]

instance (TestOb a, TestOb b) => TestableType (FinRel a b) where
  gen = invmap FinRel unFinRel gen
instance (TestOb a, TestOb b) => TestingEqShow (FinRel a b) where
  eqP (FinRel l) (FinRel r) = pure $ l == r
  showP (FinRel m) = show m
instance TestableProfunctor FinRel

instance (SNatI r, TestOb a, TestOb b) => TestingEqShow (Reader (OP (FR r)) a b) where
  eqP l r = eqP (coindex l) (coindex r) \\ coindex l
  showP m = showP (coindex m) \\ coindex m

instance (SNatI r) => TestableProfunctor (Reader (OP (FR r)) :: FINREL +-> FINREL) where
  genProfunctorElt nm = do
    Some @a <- genOb
    Some @b <- genOb
    withObCorep @(Reader (OP (FR r))) @a do
      m <- genNamed @(Reader (OP (FR r)) %% a ~> b) nm
      pure (SomeP (cotabulate @(Reader (OP (FR r))) @a @b m))

instance (SNatI r, TestOb a, TestOb b) => TestingEqShow (Writer (FR r) a b) where
  eqP l r = eqP (index l) (index r) \\ index l
  showP m = showP (index m) \\ index m

instance (SNatI r) => TestableProfunctor (Writer (FR r) :: FINREL +-> FINREL) where
  genProfunctorElt nm = do
    Some @a <- genOb
    Some @b <- genOb
    withObRep @(Writer (FR r)) @b do
      m <- genNamed @(a ~> Writer (FR r) % b) nm
      pure (SomeP (tabulate @(Writer (FR r)) @b @a m))

instance TestableProfunctor (Id :: CAT FINREL)

-- | A hom @a '~>' b@ wrapped as the identity profunctor 'Id' is a value of kind 'Type'; in a
-- biproduct category it is a commutative monoid under morphism addition. It is testable whenever
-- the underlying hom is.
instance (TestableType (a ~> b)) => TestableType (Id a b) where
  gen = invmap Id unId gen

instance (TestingEqShow (a ~> b)) => TestingEqShow (Id a b) where
  eqP (Id l) (Id r) = eqP l r
  showP (Id f) = showP f
instance Function (Id a b) where
  function = error "Function (Id a b): unused"

instance (SNatI n) => TestingEqShow (Bitstring n)
instance (SNatI n) => TestableType (Bitstring n) where
  gen = GenNonEmpty $ elem [minBound .. maxBound]

instance (TestOb a, TestOb b) => TestingEqShow (Pole @FINREL a b) where
  eqP (Pole f) (Pole g) = eqP f g \\ f
  showP (Pole f) = showP f \\ f

instance (TestOb a, TestOb b) => TestableType ((Pole @FINREL) a b) where
  gen = withOb2 @FINREL @a @(P.UN OP b) (invmap Pole (\(Pole f) -> f) gen)

instance TestableProfunctor (Pole @FINREL)

type WriterPairing = PairingP (Writer (FR Nat2)) (FR Nat1)

instance (TestOb a, TestOb b) => TestingEqShow (WriterPairing a b) where
  eqP (Pairing (Writer f)) (Pairing (Writer g)) = eqP f g \\ f
  showP (Pairing (Writer f)) = showP f \\ f

instance (TestOb a, TestOb b) => TestableType (WriterPairing a b) where
  gen = withOb2 @FINREL @a @(P.UN OP b) (invmap (Pairing . Writer) (\(Pairing (Writer f)) -> f) gen)

instance TestableProfunctor WriterPairing

type Forget = KleisliForget (Writer (FR Nat2))
type Free = KleisliFree (Writer (FR Nat2))
type AdjMonadWriter = AdjMonad Forget
type AdjComonadWriter = AdjComonad Free

instance (Adjunction (adj :: n +-> FINREL), TestOb a, TestOb b) => TestingEqShow (AdjMonad adj a b) where
  eqP l r = eqP (index l) (index r) \\ index l
  showP m = showP (index m) \\ index m

instance (Adjunction (adj :: n +-> FINREL)) => TestableProfunctor (AdjMonad adj) where
  genProfunctorElt nm = do
    Some @a <- genOb @FINREL
    Some @b <- genOb @FINREL
    withObRep @(AdjMonad adj) @b do
      m <- genNamed @(a ~> AdjMonad adj % b) nm
      pure (SomeP (tabulate @(AdjMonad adj) @b @a m))

instance (Adjunction (adj :: FINREL +-> n), TestOb a, TestOb b) => TestingEqShow (AdjComonad adj a b) where
  eqP l r = eqP (coindex l) (coindex r) \\ coindex l
  showP m = showP (coindex m) \\ coindex m

instance (Adjunction (adj :: FINREL +-> n)) => TestableProfunctor (AdjComonad adj) where
  genProfunctorElt nm = do
    Some @a <- genOb @FINREL
    Some @b <- genOb @FINREL
    withObCorep @(AdjComonad adj) @a do
      m <- genNamed @(AdjComonad adj %% a ~> b) nm
      pure (SomeP (cotabulate @(AdjComonad adj) @a @b m))

instance (Adjunction (adj :: OPPOSITE FINREL +-> n), TestOb a, TestOb b) => TestingEqShow (AdjComonad adj a b) where
  eqP l r = eqP (coindex l) (coindex r) \\ coindex l
  showP m = showP (coindex m) \\ coindex m

instance (Adjunction (adj :: OPPOSITE FINREL +-> n)) => TestableProfunctor (AdjComonad adj) where
  genProfunctorElt nm = do
    Some @a <- genOb @(OPPOSITE FINREL)
    Some @b <- genOb @(OPPOSITE FINREL)
    withObCorep @(AdjComonad adj) @a do
      m <- genNamed @(AdjComonad adj %% a ~> b) nm
      pure (SomeP (cotabulate @(AdjComonad adj) @a @b m))

testCuts
  :: forall {c} (p :: c +-> FINREL)
   . ( PositiveCut p
     , NegativeCut p
     , TestableProfunctor p
     , TestObIsOb c
     )
  => String -> TestTree
testCuts name =
  testObFromOb @(Unit :: c) $
    testGroup
      name
      [ testPositiveCut @p
          (\ @a @b -> withTestOb2Def @a @b)
          (\ @a @b -> withTestOb2Def @a @b)
          (\ @a r -> withObCorep @p @a (testObFromOb @(p %% a) r))
      , testNegativeCut @p
          (\ @a @b -> withTestOb2Def @a @b)
          (\ @a @b -> withTestOb2Def @a @b)
          (\ @b r -> obFromTestOb @_ @b (withObRep @p @b r))
      ]
