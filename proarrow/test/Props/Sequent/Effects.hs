{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Binding and sequencing effects through the Kleisli model.
module Props.Sequent.Effects (tests) where

import Control.Arrow qualified as A
import Data.Bool (bool)
import Data.Kind (Type)
import Proarrow.Category.Instance.Kleisli (Kleisli (..), KleisliForget (..))
import Props.Mat ()
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, mappend, mempty, (**), (.))

import Proarrow.Category.Monoidal (Premonoidal (..))
import Proarrow.Core (CAT, Profunctor, Promonad (..), type (~>))
import Proarrow.Functor (Prelude (..))
import Proarrow.Profunctor.Instance.Arrow (Arr (..))
import Proarrow.Profunctor.Instance.Star (unStar, pattern Star)
import Proarrow.Testing (expect, genNamed)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent (SYN (..), ifThenElse, (-$), (-<), type F)
import Proarrow.Tools.Sequent qualified as Sqt

-- The target promonad can remain abstract when lifting a base-category constant.
pureConstantT
  :: forall {sc} {k} (p :: CAT k) (b :: k) d
   . (Promonad p) => (Unit ~> b) -> KP.TermP p sc d '[] (F b)
pureConstantT = Sqt.give

-- Reuse both the input and a bound value across later binds, then mix all their depths.
reuseAcrossBindsT
  :: (A.Arrow arr)
  => arr Int Int
  -> arr Int Int
  -> arr (Int, Int) Int
  -> arr Int ((Int, Int), (Int, Int))
reuseAcrossBindsT first second combine = unArr $ KP.proc @(F Int) @(F ((Int, Int), (Int, Int))) \n -> Sqt.do
  x <- Kleisli (Arr first) -$ n
  y <- Kleisli (Arr second) -$ x
  z <- Kleisli (Arr combine) -$ (x, n)
  ((n, x), (y, z))

injectLeftT :: (A.Arrow arr) => arr Int Int -> arr Int (Either Int Bool)
injectLeftT f = unArr $ KP.proc @(F Int) @(F Int :|| F Bool) \x -> Sqt.do
  y <- Kleisli (Arr f) -$ x
  Sqt.inl @_ @(F Bool) y

injectRightT :: (A.Arrow arr) => arr Bool Bool -> arr Bool (Either Int Bool)
injectRightT f = unArr $ KP.proc @(F Bool) @(F Int :|| F Bool) \x -> Sqt.do
  y <- Kleisli (Arr f) -$ x
  Sqt.inr @(F Int) y

closed :: p Unit b -> KP.TermP p sc d '[] (F b)
closed f = Sqt.operation (KleisliForget f)

tests :: [TestTree]
tests =
  [ testProperty "reuse across binds preserves variable identities and runs each effect once" $ do
      n <- genNamed @Int "input"
      let first = A.Kleisli (\x -> (["first"], x + 1))
          second = A.Kleisli (\x -> (["second"], x * 2))
          combine = A.Kleisli (\(x, input) -> (["combine"], x - input))
          run :: Int -> ([String], ((Int, Int), (Int, Int)))
          run = A.runKleisli (reuseAcrossBindsT first second combine)
      expect "values and effects" (["first", "second", "combine"], ((n, n + 1), (2 * (n + 1), 1))) (run n)
  , testProperty "inputs and bound wires stay pure in an effectful proc" $ do
      let step :: (Profunctor p) => Sqt.Expr @(p :: Sqt.Model c Type) sc d g (F Int) -> Sqt.Expr @p sc d g (F Int)
          step x = (+ 1) Sqt.-< x
          action = Arr (A.Kleisli (\x -> (["run"], (x, x + 10))))
          run :: Int -> ([String], (Int, Int))
          run = A.runKleisli $ unArr $ KP.proc @(F Int) @(F (Int, Int)) \input -> Sqt.do
            (x, y) <- Kleisli action -$ step input
            z <- step x
            Kleisli (Arr (A.Kleisli (["finish"],))) -$ (step z, step y)
      expect "values and effects" (["run", "finish"], (4, 13)) (run 1)
  , testProperty "constant occurrences run independently and a bound constant runs once" $ do
      let c = Arr (A.Kleisli (\() -> (["constant"], 7 :: Int)))
          lastConstant = Arr (A.Kleisli (\() -> (["last"], 9 :: Int)))
          independent :: () -> ([String], (Int, Int))
          independent = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> (Kleisli c -$ ()) Sqt.** (Kleisli c -$ ())
          ordered :: Int -> ([String], ((Int, Int), Int))
          ordered = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), Int)) \x -> Sqt.do
            y <- Kleisli c
            z <- Kleisli lastConstant
            Sqt.give ((y, x), z)
          tupleBody :: Int -> ([String], (((Int, (Int, Int)), ()), Int))
          tupleBody = A.runKleisli $
            unArr $
              KP.proc @(F Int) @(((F Int :** (F Int :** F Int)) :** I) :** F Int) \input -> Sqt.do
                next <- (+ 1) -< input
                y <- Kleisli c
                z <- Kleisli lastConstant
                ((y, (input, next)), (), z)
          tensor :: () -> ([String], (Int, Int))
          tensor = A.runKleisli $ unArr $ KP.proc @I @(F Int :** F Int) \() -> Sqt.do
            x <- Kleisli c
            y <- Kleisli c
            x Sqt.** y
          bindTensor :: Int -> ([String], ((Int, Int), Int))
          bindTensor = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), Int)) \input -> Sqt.do
            (x, y) <- closed c Sqt.** closed lastConstant
            ((y, input), x)
          recursive :: () -> ([String], (Int, Int))
          recursive = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
            rec x <- Kleisli c
            Sqt.give (x, x)
          shared :: () -> ([String], (Int, Int))
          shared = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
            x <- Kleisli c
            Sqt.give (x, x)
          final :: () -> ([String], Int)
          final = A.runKleisli $ unArr $ KP.proc @I @(F Int) \() -> Sqt.do
            Kleisli c
            Kleisli lastConstant -$ ()
      expect "independent occurrences" (["constant", "constant"], (7, 7)) (independent ())
      expect "binds run in written order" (["constant", "last"], ((7, 3), 9)) (ordered 3)
      expect
        "tuple body combines bound values and units"
        (["constant", "last"], (((7, (3, 4)), ()), 9))
        (tupleBody 3)
      expect "independent tensor" (["constant", "constant"], (7, 7)) (tensor ())
      expect "tensor bind preserves effect order and the outer variable" (["constant", "last"], ((9, 3), 7)) (bindTensor 3)
      expect "recursive constant bind" (["constant"], (7, 7)) (recursive ())
      expect "shared value" (["constant"], (7, 7)) (shared ())
      expect "constant final statement" (["constant", "last"], 9) (final ())
  , testProperty "pure constants lift into promonad terms without adding effects" $ do
      let pureConstant :: () -> Int
          pureConstant () = 7
          effect = Arr (A.Kleisli (\() -> (["effect"], 9 :: Int)))
          before = Arr (A.Kleisli (\n -> (["before"], n + 1 :: Int)))
          wire = Sqt.runSqt @I @(F Int) (\() -> pureConstant -< ())
          pureBody :: () -> ([String], Int)
          pureBody = A.runKleisli $ unArr $ KP.proc @I @(F Int) \() -> pureConstant
          abstractBody :: () -> ([String], Int)
          abstractBody = A.runKleisli $ unArr $ KP.proc @I @(F Int) \() -> pureConstantT pureConstant
          starBody :: () -> ([String], Int)
          starBody = unPrelude . unStar (KP.proc @I @(F Int) (\() -> pureConstant))
          mixed :: Int -> ([String], ((Int, Int), (Int, Int)))
          mixed = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), (Int, Int))) \input -> Sqt.do
            x <- Kleisli before -$ input
            y <- Sqt.assemble @_ @Sqt.P pureConstant
            z <- Kleisli effect
            Sqt.give ((x, y), (pureConstant, z))
          tupleBind :: () -> ([String], (Int, Int))
          tupleBind = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
            z <- Kleisli effect
            (x, y) <- (z, pureConstant)
            Sqt.give (x, y)
          leadingConstant :: () -> ([String], (Int, Int))
          leadingConstant = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
            z <- Kleisli effect
            (x, y) <- (pureConstant, z)
            (x, y)
      expect "empty input respects the value model" 7 (wire ())
      expect "pure result" ([], 7) (pureBody ())
      expect "abstract target" ([], 7) (abstractBody ())
      expect "Star target" ([], 7) (starBody ())
      expect "pure constant alongside a bound result" (["before", "effect"], ((4, 7), (7, 9))) (mixed 3)
      expect "pure component in a tuple bind" (["effect"], (9, 7)) (tupleBind ())
      expect "leading constant keeps the Kleisli interpretation" (["effect"], (7, 9)) (leadingConstant ())
  , testProperty "explicit tensors sequence effects and tuples share bound values" $ do
      let first = Arr (A.Kleisli (\n -> (["first"], n + 1 :: Int)))
          second = Arr (A.Kleisli (\n -> (["second"], n * 2 :: Int)))
          constant = Arr (A.Kleisli (\() -> (["constant"], 7 :: Int)))
          run :: Int -> ([String], ((Int, Int), (Int, Int)))
          run = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), (Int, Int))) \n -> Sqt.do
            x <- Kleisli first -$ n
            (y, z) <- (Kleisli second -$ n) Sqt.** (Kleisli constant -$ ())
            ((x, x), (y, z))
          afterUnits :: () -> ([String], (Int, Int))
          afterUnits = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
            v <- closed constant Sqt.** closed constant
            (((), ()), (x, y)) <- (((), ()), v)
            (x, y)
          six :: () -> ([String], (((((Int, Int), ()), Int), Int), Int))
          six = A.runKleisli $ unArr $ KP.proc @I @(F (((((Int, Int), ()), Int), Int), Int)) \() -> Sqt.do
            v <- Kleisli constant
            values <- (v, v, (), v, v, v)
            (a, b, (), c, d, e) <- values
            Sqt.give (a, b, (), c, d, e)
      expect "effects and shared input" (["first", "second", "constant"], ((4, 4), (6, 7))) (run 3)
      expect "nested units before a value" (["constant", "constant"], (7, 7)) (afterUnits ())
      expect "six components" (["constant"], (((((7, 7), ()), 7), 7), 7)) (six ())
  , testProperty "an explicit tensor preserves mutual feedback and effect order" $ do
      n <- genNamed @Int "input"
      let left = Arr (A.Kleisli (\(x, v) -> (["left"], (take 3 v, x : v))))
          right = Arr (A.Kleisli (\(x, u) -> (["right"], (take 3 u, (x + 1) : u))))
          run :: Int -> ([String], ([Int], [Int]))
          run = A.runKleisli $ unArr $ KP.proc @(F Int) @(F [Int] :** F [Int]) \input -> Sqt.do
            rec ((a, u), (b, v)) <-
                  (Kleisli left -$ (input, v))
                    Sqt.** (Kleisli right -$ (input, u))
            (a, b)
      expect "feedback values and effects" (["left", "right"], ([n + 1, n, n + 1], [n, n + 1, n])) (run n)
  , testGroup
      "Additives"
      [ testProperty "only the selected branch runs with its captured variable" $ do
          let select = Star (Prelude . (["select"],))
              left = Star (\(x, n) -> Prelude (["left"], x + n))
              right = Star (\(b, m) -> Prelude (["right"], bool (negate m) m b))
              run :: ((Either Int Bool, Int), Int) -> ([String], Int)
              run =
                unPrelude
                  . unStar
                    ( KP.proc @((F (Either Int Bool) :** F Int) :** F Int) @(F Int) \((tag, n), m) -> Sqt.do
                        s <- Kleisli select -$ tag
                        if s
                          then \x -> Kleisli left -$ (x, n)
                          else \b -> Kleisli right -$ (b, m)
                    )
          expect "left context" (["select", "left"], 13) (run ((Left 3, 10), 100))
          expect "right context" (["select", "right"], 100) (run ((Right True, 10), 100))
          expect "right payload" (["select", "right"], -100) (run ((Right False, 10), 100))
      , testProperty "pure injections preserve the preceding effect" $ do
          let left :: Int -> ([String], Either Int Bool)
              left = A.runKleisli (injectLeftT (A.Kleisli (["left input"],)))
              right :: Bool -> ([String], Either Int Bool)
              right = A.runKleisli (injectRightT (A.Kleisli (["right input"],)))
          expect "left injection" (["left input"], Left 3) (left 3)
          expect "right injection" (["right input"], Right True) (right True)
      ]
  ]
