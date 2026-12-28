{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE OverloadedLists #-}
{-# LANGUAGE QualifiedDo #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Props.FinRel where

import Data.Type.Nat (Nat (..), Nat0, Nat1, Nat2, Nat3, SNatI, snat, snatToNat)
import Test.Falsify.Generator (Function (..), elem)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (elem, repeat)

import Proarrow.Adjunction (Adjunction)
import Proarrow.Category.Instance.FinRel (Bitstring, FINREL (..), FinRel (..))
import Proarrow.Category.Instance.Kleisli (Kleisli (..), KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal.Cut (NegativeCut, PositiveCut)
import Proarrow.Category.Monoidal.Dialogue (Pole (..))
import Proarrow.Category.Monoidal.Rev (REV)
import Proarrow.Category.Monoidal.Strength (Freyd, premon)
import Proarrow.Core (CAT, (\\), type (+->), type (~>))
import Proarrow.Core qualified as P
import Proarrow.Profunctor.Corepresentable (coindex, cotabulate, withObCorep, type (%%))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Induced
  ( Coinduced (..)
  , Induced (..)
  , fromAdjComonad
  , fromAdjMonad
  , toAdjComonad
  , toAdjMonad
  )
import Proarrow.Profunctor.Instance.Pairing (PairingP (..))
import Proarrow.Profunctor.Representable (index, tabulate, withObRep, type (%))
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
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Internal.Sequent (Judgement (..))
import Props.Hask ()
import Props.Mat ()

test :: TestTree
test =
  testGroup
    "FinRel"
    [ testCategory @FINREL
    , testDagger @FINREL
    , testTerminalObject @FINREL
    , testInitialObject @FINREL
    , testBinaryProducts_ @FINREL
    , testBinaryCoproducts_ @FINREL
    , testMonoidal_ @FINREL
    , testSymMonoidal_ @FINREL
    , testDistributive_ @FINREL
    , testClosed_ @FINREL
    , testGroup "left closure" [testClosed_ @(REV FINREL)]
    , testGroup "right coclosure on the opposite" [testClosed_ @(OPPOSITE (OPPOSITE FINREL))]
    , testGroup "left coclosure on the opposite" [testClosed_ @(REV (OPPOSITE (OPPOSITE FINREL)))]
    , testDialogue_ @FINREL
    , testStarAutonomous_ @FINREL
    , testIsoMix_ @FINREL
    , testCompactClosed_ @FINREL
    , testTraced_ @FINREL
    , -- the tensor-hom (currying) adjunction @(FR Nat2 '**' -) ⊣ (FR Nat2 '~~>' -)@
      testAdjunction_ @(Reader (OP (FR Nat2)) :: FINREL +-> FINREL)
    , testGroup "Writer pairing" [testProfunctor @WriterPairing, testAdjunction_ @WriterPairing]
    , testGroup
        "KleisliFree"
        [ testCoinduced @(KleisliFree (Writer (FR Nat2))) "KleisliFree"
        , testMonStrong_ @(Coinduced (KleisliFree (Writer (FR Nat2))))
        , testFreyd_ @(Coinduced (KleisliFree (Writer (FR Nat2))))
        ]
    , testCoinduced @(Reader (OP (FR Nat2))) "Reader"
    , testInduced @(Pole @FINREL) "Pole"
    , testInduced @WriterPairing "Pairing"
    , testInduced @(KleisliForget (Writer (FR Nat2))) "Kleisli"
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
    , testCuts @(Id :: CAT FINREL) "Identity cuts"
    , testCuts @(Pole @FINREL) "Pole cuts"
    , testCuts @WriterPairing "Writer pairing cuts"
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

testCuts
  :: forall {c} (p :: c +-> FINREL)
   . ( PositiveCut p
     , NegativeCut p
     , Freyd (Induced p)
     , Freyd (Coinduced p)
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
      , testProperty "open bind agrees with left-to-right premonoidal pairing" $
          withObRep @(Induced p) @(FR Nat2) do
            f <- tabulate @(Induced p) @(FR Nat2) @Unit <$> genNamed "f"
            g <- tabulate @(Induced p) @(FR Nat2) @Unit <$> genNamed "g"
            let operation :: Induced p Unit (FR Nat2) -> Sqt.Expr @p sc d '[] (Sqt.Up (Sqt.F (FR Nat2)))
                operation m = Sqt.operation (unInduced m)
                program :: Sqt.Expr @p () 0 '[] (Sqt.Up (Sqt.F (FR Nat2) Sqt.:** Sqt.F (FR Nat2)))
                program = Sqt.do
                  x <- operation f
                  y <- operation g
                  (x, y)
                expected = P.lmap (leftUnitorInv @FINREL @Unit) (premon f g)
            case program of
              Sequent m -> expect "pair" True =<< eqP expected (Induced m)
      , testGroup "Coinduced" [testPromonad @(Coinduced p), testMonStrong_ @(Coinduced p), testFreyd_ @(Coinduced p)]
      ]

instance (TestOb a, TestOb b) => TestingEqShow (Pole @FINREL a b) where
  eqP (Pole f) (Pole g) = eqP f g \\ f
  showP (Pole f) = showP f \\ f

instance TestableProfunctor (Pole @FINREL) where
  genProfunctorElt nm = do
    Some @x <- genOb @FINREL
    Some @y <- genOb @FINREL
    withOb2 @FINREL @x @y do
      f <- genNamed @(x ** y ~> Unit) nm
      pure (SomeP (Pole @x @y f))

-- Generate the uncurried relation independently of both transposes.
type WriterPairing = PairingP (Writer (FR Nat2)) (FR Nat1)

instance (TestOb a, TestOb b) => TestingEqShow (WriterPairing a b) where
  eqP (Pairing (Writer f)) (Pairing (Writer g)) = eqP f g \\ f
  showP (Pairing (Writer f)) = showP f \\ f

instance TestableProfunctor WriterPairing where
  genProfunctorElt nm = do
    Some @x <- genOb @FINREL
    Some @y <- genOb @FINREL
    withOb2 @FINREL @x @y do
      f <- genNamed @(x ** y ~> FR Nat2 ** FR Nat1) nm
      pure (SomeP (Pairing @x @y (Writer f)))

instance (Adjunction (adj :: n +-> FINREL), TestOb a, TestOb b) => TestingEqShow (Induced adj a b) where
  eqP l r = eqP (index l) (index r) \\ index l
  showP m = showP (index m) \\ index m

instance (Adjunction (adj :: n +-> FINREL)) => TestableProfunctor (Induced adj) where
  genProfunctorElt nm = do
    Some @a <- genOb @FINREL
    Some @b <- genOb @FINREL
    withObRep @(Induced adj) @b do
      m <- genNamed @(a ~> Induced adj % b) nm
      pure (SomeP (tabulate @(Induced adj) @b @a m))

testInduced :: forall {n} (p :: n +-> FINREL). (Adjunction p, Freyd (Induced p)) => String -> TestTree
testInduced name =
  testGroup
    name
    [ testPromonad @(Induced p)
    , testMonStrong_ @(Induced p)
    , testFreyd_ @(Induced p)
    , testRepresentable_ @(Induced p)
    , testProperty "proc agrees with left-to-right premonoidal pairing" $
        withObRep @(Induced p) @(FR Nat2) do
          f <- tabulate @(Induced p) @(FR Nat2) @Unit <$> genNamed "f"
          g <- tabulate @(Induced p) @(FR Nat2) @Unit <$> genNamed "g"
          let program :: Induced p Unit (FR Nat2 ** FR Nat2)
              program = KP.proc @Sqt.I @(Sqt.F (FR Nat2) Sqt.:** Sqt.F (FR Nat2)) \() -> Sqt.do
                x <- Kleisli f
                y <- Kleisli g
                (x, y)
              expected = P.lmap (leftUnitorInv @FINREL @Unit) (premon f g)
          expect "pair" True =<< eqP expected program
    , testProperty "co-Yoneda round trip" do
        SomeP f <- genProfunctorElt @(Induced p) "f"
        expect "co-Yoneda" True =<< eqP (fromAdjMonad (toAdjMonad f)) f
    ]

instance (TestObIsOb c, Adjunction (adj :: c +-> n), TestOb a, TestOb b) => TestingEqShow (Coinduced adj a b) where
  eqP l r = testObFromOb @(Coinduced adj %% a) (eqP (coindex l) (coindex r)) \\ coindex l
  showP m = testObFromOb @(Coinduced adj %% a) (showP (coindex m)) \\ coindex m

instance (TestObIsOb c, Adjunction (adj :: c +-> n)) => TestableProfunctor (Coinduced adj) where
  genProfunctorElt nm = do
    Some @a <- genOb @c
    Some @b <- genOb @c
    obFromTestOb @c @a $ withObCorep @(Coinduced adj) @a $ testObFromOb @(Coinduced adj %% a) do
      m <- genNamed @(Coinduced adj %% a ~> b) nm
      pure (SomeP (cotabulate @(Coinduced adj) @a @b m))

testCoinduced :: forall {n} (p :: FINREL +-> n). (Adjunction p) => String -> TestTree
testCoinduced name =
  testGroup
    ("Coinduced " ++ name)
    [ testPromonad @(Coinduced p)
    , testCorepresentable_ @(Coinduced p)
    , testProperty "co-Yoneda preserves composition" do
        Some @a <- genOb @FINREL
        Some @b <- genOb @FINREL
        Some @c <- genOb @FINREL
        withObCorep @(Coinduced p) @a $ withObCorep @(Coinduced p) @b do
          f <- cotabulate @(Coinduced p) @a @b <$> genNamed "f"
          g <- cotabulate @(Coinduced p) @b @c <$> genNamed "g"
          expect "round trip" True =<< eqP (fromAdjComonad (toAdjComonad f)) f
          expect "composition" True =<< eqP (fromAdjComonad (toAdjComonad g P.. toAdjComonad f)) (g P.. f)
    ]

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
