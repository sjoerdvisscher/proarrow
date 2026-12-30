{-# OPTIONS_GHC -Wno-orphans #-}

module Props.Cps where

import Data.Kind (Type)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (curry, uncurry, (**), (.))

import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..))
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..), uncurry, uncurryL)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..), uncurryDual)
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Colimit.NaturalNumbers qualified as N
import Proarrow.Core (CAT, CategoryOf (..), Promonad ((.)), UN, obj)
import Proarrow.Profunctor.Representable (index, tabulate)
import Proarrow.Testing
  ( SomeProfunctorElt (..)
  , Testable (..)
  , TestableProfunctor (..)
  , TestableType (..)
  , TestingEqShow (..)
  , expect
  , genSomeDef
  , invmap
  )
import Proarrow.Testing.Laws
import Props.Hask ()

-- | The dialogue category of 'Type' with answer object 'Bool', whose dual is @a -> Bool@, and the
-- isomix one with answer object @()@, whose dual @a -> ()@ is a point.
test :: TestTree
test =
  testGroup
    "CPS"
    [ testGroup
        "answer Bool"
        [ testCategory @(CPS Bool)
        , testProperty "recursion starts at the parameter and steps once per successor" do
            let z = unCps (N.zero @(CPS Bool)) ()
                next = unCps (N.succ @(CPS Bool))
                iterateN = unCps (N.nnoUniv @(CPS Bool) (Cps (id @Int)) (Cps (+ 3)))
            expect "zero" 2 (iterateN (2, z))
            expect "two" 8 (iterateN (2, next (next z)))
        , testMonoidal @(CPS Bool) (\r -> r)
        , testSymMonoidal @(CPS Bool) (\r -> r)
        , testClosed @(CPS Bool) (\r -> r) (\r -> r)
        , testGroup
            "Duploid"
            [ testProperty "left-to-right tensor can violate interchange" (expect "tensor order" True tensorOrder)
            , testProperty "abstract a negative port and transpose twice" (expect "dialogue" True duploid)
            , testProperty "double negation and closure preserve continuation behaviour" (expect "involutions" True star)
            ]
        , testDialogue @(CPS Bool) (\r -> r) (\r -> r)
        ]
    , -- the dialogue laws are the same instance as at Bool; only the isomix structure is new
      testGroup "answer ()" [testIsoMix @(CPS ()) (\r -> r) (\r -> r)]
    ]

instance (TestOb a, TestOb b) => TestableType (Cps (C a :: CPS (r :: Type)) (C b)) where
  gen = invmap Cps unCps (gen @(a -> b))
instance (TestOb a, TestOb b) => TestingEqShow (Cps (C a :: CPS (r :: Type)) (C b)) where
  eqP (Cps l) (Cps r) = eqP l r
  showP (Cps f) = "Cps (" ++ showP f ++ ")"
instance TestableProfunctor (Cps :: CAT (CPS (r :: Type))) where
  genProfunctorElt nm = do
    SomeP f <- genProfunctorElt @(->) nm
    pure (SomeP (Cps f))

instance Testable (CPS (r :: Type)) where
  type TestOb a = (Ob a, TestOb (UN C a))
  obFromTestOb r = r
  showOb @(C a) = "C " ++ showOb @_ @a
  genSome = genSomeDef @'[C Bool, C (), C (Maybe Bool)]

type Bit = C Bool :: CPS Bool

bits :: [Bool]
bits = [False, True]

-- All functions out of Bool, given the possible results.
tables :: [a] -> [Bool -> a]
tables xs = [\b -> if b then t else f | f <- xs, t <- xs]

-- All 256 computations on a bit with a Boolean answer.
effects :: [Bool -> (Bool -> Bool) -> Bool]
effects = [\x k -> t x (k False) (k True) | t <- tables (tables (tables bits))]

sameOn :: [x] -> [y] -> (x -> y -> Bool) -> (x -> y -> Bool) -> Bool
sameOn xs ys f g = all (\x -> all (\y -> f x y == g x y) ys) xs

type D = DUPLOID (Pole @(CPS Bool))
type V = P Bit :: D
type K = N (OP Bit) :: D

-- Abstracting a negative port must preserve the whole computation,
-- even when it ignores or duplicates its continuation.
duploid :: Bool
duploid = all check effects
  where
    check t =
      let f = Duploid (tabulate @Pole (Cps t)) :: Duploid V V
          p = Duploid (Pole (Cps (\((x, k), ()) () -> t x k))) :: Duploid (V ** K) (Dual Unit)
          g = curryDual @D @V @K p
      in (case g of Duploid h -> sameOn bits (tables bits) (unCps (index h)) t)
           && (case dual f of Duploid h -> sameOn (tables bits) bits (unCps (index h)) (\k x -> t x k))
           && (case dual (dual f) of Duploid h -> sameOn bits (tables bits) (unCps (index h)) t)
           && (case uncurryDual @K g of Duploid (Pole h) -> sameOn bits (tables bits) (\x k -> unCps h ((x, k), ()) ()) t)

-- The left computation decides the answer before the right can run.
-- The two orders witness why tensor cannot satisfy interchange here.
tensorOrder :: Bool
tensorOrder = not (answer together) && answer separately
  where
    together = abort False ** abort True
    separately = (abort False ** obj @V) . (obj @V ** abort True)
    abort :: Bool -> Duploid V V
    abort b = Duploid (tabulate @Pole (Cps (\_ _ -> b)))
    answer :: Duploid (V ** V) (V ** V) -> Bool
    answer f = case f of
      Duploid h -> unCps (index h) (False, False) (const False)

-- A positive result can run its continuation arbitrarily. Check that
-- abstraction over a live argument preserves that behaviour.
star :: Bool
star =
  positive (doubleNeg @D @V . doubleNegInv @D @V)
    && positive (doubleNegInv @D @V . doubleNeg @D @V)
    && negative (doubleNeg @D @K . doubleNegInv @D @K)
    && negative (doubleNegInv @D @K . doubleNeg @D @K)
    && all check effects
  where
    positive :: Duploid V V -> Bool
    positive (Duploid h) = sameOn bits (tables bits) (unCps (index h)) (\x k -> k x)
    negative :: Duploid K K -> Bool
    negative (Duploid h) = sameOn (tables bits) bits (unCps (index h)) (\k x -> k x)
    check t =
      let run (x, y) k = t x (\z -> k (z == y))
          f = Duploid (tabulate @Pole (Cps run)) :: Duploid (V ** V) V
          fun = curry @D @V @V f
          pairs = [(x, y) | x <- bits, y <- bits]
          agrees :: Duploid (V ** V) V -> Bool
          agrees (Duploid h) = sameOn pairs (tables bits) (unCps (index h)) run
      in agrees (uncurry @V @V fun)
           && agrees (uncurryL @V @V (curryL @D @V @V f))
           && agrees (dualInv @D @V @(V ** V) (dual f))
           && ( case curry @D @V @V (uncurry @V @V fun) of
                  Duploid h -> sameOn pairs (tables bits) (\(x, y) k -> unCps (index h) x (y, k)) run
              )
