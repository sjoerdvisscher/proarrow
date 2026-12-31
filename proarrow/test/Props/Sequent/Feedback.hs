{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Feedback via explicit loops and recursive do.
module Props.Sequent.Feedback (tests) where

import Control.Arrow qualified as A
import Control.Monad.Fix (MonadFix)
import Data.Bifunctor qualified as B
import Proarrow.Category.Instance.Kleisli (Kleisli (..))
import Props.Mat ()
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, mappend, mempty, (**), (.))
import Prelude qualified as P

import Proarrow.Core (Promonad (..))
import Proarrow.Functor (Prelude (..))
import Proarrow.Profunctor.Instance.Arrow (Arr (..))
import Proarrow.Profunctor.Instance.Star (unStar, pattern Star)
import Proarrow.Testing (expect, genNamed)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent (SYN (..), runSqt1, (-$), (-<), type F, type G)
import Proarrow.Tools.Sequent qualified as Sqt

-- The signature checks that feedback needs ArrowLoop without ArrowApply or ArrowChoice.
arrowLoopT
  :: (A.ArrowLoop arr)
  => arr Int Int
  -> arr (Int, [Int]) (Int, [Int])
  -> arr Int Int
  -> arr Int Int
arrowLoopT before body after = unArr $ KP.proc @(F Int) @(F Int) \n -> Sqt.do
  x <- Kleisli (Arr before) -$ n
  y <- Sqt.loop @(F [Int]) @(F Int) \u -> Kleisli (Arr body) -$ (x, u)
  Kleisli (Arr after) -$ y

arrowRecT
  :: (A.ArrowLoop arr)
  => arr Int Int
  -> arr (Int, [Int]) (Int, [Int])
  -> arr Int Int
  -> arr Int Int
arrowRecT before body after = unArr $ KP.proc @(F Int) @(F Int) \n -> Sqt.do
  x <- Kleisli (Arr before) -$ n
  rec (y, u) <- Kleisli (Arr body) -$ (x, u)
  Kleisli (Arr after) -$ y

arrowRecCopyT :: (A.ArrowLoop arr) => arr (Int, [Int]) ([Int], [Int]) -> arr Int ([Int], [Int])
arrowRecCopyT body = unArr $ KP.proc @(F Int) @(F ([Int], [Int])) \n -> Sqt.do
  rec (ys, u) <- Kleisli (Arr body) -$ (n, u)
  B.second (take 3) -< (ys, u)

arrowRecDropT :: (A.ArrowLoop arr) => arr (Int, [Int]) (Int, [Int]) -> arr Int [Int]
arrowRecDropT body = unArr $ KP.proc @(F Int) @(F [Int]) \n -> Sqt.do
  rec (_ignored, u) <- Kleisli (Arr body) -$ (n, u)
  take 3 -< u

arrowRecDiscardT :: (A.ArrowLoop arr) => arr Int Int -> arr Int () -> arr Int ()
arrowRecDiscardT body after = unArr $ KP.proc @(F Int) @(F ()) \n -> Sqt.do
  rec _ignored <- Kleisli (Arr body) -$ n
  Kleisli (Arr after) -$ n

starLoopT
  :: (MonadFix m)
  => (Int -> m Int)
  -> ((Int, [Int]) -> m (Int, [Int]))
  -> (Int -> m Int)
  -> Int
  -> m Int
starLoopT before body after =
  unPrelude
    . unStar
      ( KP.proc @(F Int) @(F Int) \n -> Sqt.do
          x <- Kleisli (Star (Prelude . before)) -$ n
          y <- Sqt.loop @(F [Int]) @(F Int) \u -> Kleisli (Star (Prelude . body)) -$ (x, u)
          Kleisli (Star (Prelude . after)) -$ y
      )

starRecT
  :: (MonadFix m)
  => (Int -> m Int)
  -> ((Int, [Int]) -> m (Int, [Int]))
  -> (Int -> m Int)
  -> Int
  -> m Int
starRecT before body after =
  unPrelude
    . unStar
      ( KP.proc @(F Int) @(F Int) \n -> Sqt.do
          x <- Kleisli (Star (Prelude . before)) -$ n
          rec (y, u) <- Kleisli (Star (Prelude . body)) -$ (x, u)
          Kleisli (Star (Prelude . after)) -$ y
      )

tests :: [TestTree]
tests =
  [ testProperty "loop and rec tie feedback in the plain function model" $ do
      n <- genNamed @Int "input"
      let body :: (Int, [Int]) -> (Int, [Int])
          body (x, u) = (sum (take 3 u), x : u)
          explicit = Sqt.runExpr @(F Int) @(Up (F Int)) \x ->
            Sqt.loop @(F [Int]) @(F Int) \u ->
              Sqt.liftExpr @(Up (F Int :** F [Int])) body (x, u)
          recursive = Sqt.runExpr @(F Int) @(G Int) \x -> Sqt.do
            rec (y, u) <- Sqt.liftExpr @(Up (F Int :** F [Int])) body (x, u)
            Sqt.liftExpr @(G Int) (uncurry (+)) (x, y)
      expect "loop" (3 * n) (explicit n)
      expect "rec with captured input" (4 * n) (recursive n)
  , testProperty "a recursive variable can be used at different depths inside and after the block" $ do
      -- The input and feedback reserve ids 0 and 1. Binding x advances
      -- the body to depth 3, while the continuation starts at depth 2.
      let atDepth3 :: Sqt.Expr @p sc 3 g (a :: Sqt.Form p s) -> Sqt.Expr @p sc 3 g a
          atDepth3 = P.id
          stream :: Int -> [Int]
          stream = unArr $ KP.proc @(F Int) @(F [Int]) \n -> Sqt.do
            rec xs <- Sqt.do
                  x <- Kleisli (Arr (succ @Int)) -$ n
                  Kleisli (Arr (uncurry ((:) @Int))) -$ (x, atDepth3 xs)
            xs
          pureStream = runSqt1 @Int @[Int] \n -> Sqt.do
            rec xs <- Sqt.do
                  x <- succ @Int -< n
                  uncurry ((:) @Int) -< (x, atDepth3 xs)
            xs
      expect "feedback" [5, 5, 5] (take 3 (stream 4))
      expect "value feedback" [5, 5, 5] (take 3 (pureStream 4))
  , testGroup
      "ArrowLoop"
      [ testProperty "lazy feedback preserves surrounding effects and runs the body once" $ do
          n <- genNamed @Int "input"
          let before = A.Kleisli (\x -> (["before"], x + 1))
              body = A.Kleisli (\(x, u) -> (["loop"], (sum (take 3 u), x : u)))
              after = A.Kleisli (\x -> (["after"], x - 2))
              run :: Int -> ([String], Int)
              run = A.runKleisli (arrowLoopT before body after)
          expect "feedback and effects" (["before", "loop", "after"], 3 * (n + 1) - 2) (run n)
      , testProperty "recursive do preserves surrounding effects and runs the body once" $ do
          n <- genNamed @Int "input"
          let before = A.Kleisli (\x -> (["before"], x + 1))
              body = A.Kleisli (\(x, u) -> (["rec"], (sum (take 3 u), x : u)))
              after = A.Kleisli (\x -> (["after"], x - 2))
              run :: Int -> ([String], Int)
              run = A.runKleisli (arrowRecT before body after)
          expect "recursive feedback and effects" (["before", "rec", "after"], 3 * (n + 1) - 2) (run n)
      , testProperty "recursive do copies feedback values and discards unused outputs" $ do
          n <- genNamed @Int "input"
          let copyBody = A.Kleisli (\(x, u) -> (["copy"], (take 2 u, x : u)))
              dropBody = A.Kleisli (\(x, u) -> (["discard"], (x, x : u)))
              runCopy :: Int -> ([String], ([Int], [Int]))
              runCopy = A.runKleisli (arrowRecCopyT copyBody)
              runDrop :: Int -> ([String], [Int])
              runDrop = A.runKleisli (arrowRecDropT dropBody)
              runDiscard :: Int -> ([String], ())
              runDiscard = A.runKleisli (arrowRecDiscardT (A.Kleisli (["unused"],)) (A.Kleisli (\x -> ([show x], ()))))
          expect "feedback also used afterwards" (["copy"], (replicate 2 n, replicate 3 n)) (runCopy n)
          expect "unused output" (["discard"], replicate 3 n) (runDrop n)
          expect "no feedback or used outputs" (["unused", show n], ()) (runDiscard n)
      ]
  , testGroup
      "Star MonadFix"
      [ testProperty "loop and recursive do tie lazy feedback and preserve effect order" $ do
          n <- genNamed @Int "input"
          let before x = (["before"], x + 1)
              body (x, u) = (["body"], (sum (take 3 u), x : u))
              after x = (["after"], x - 2)
              runLoop, runRec :: Int -> ([String], Int)
              runLoop = starLoopT before body after
              runRec = starRecT before body after
              expected = (["before", "body", "after"], 3 * (n + 1) - 2)
          expect "Star loop" expected (runLoop n)
          expect "Star recursive do" expected (runRec n)
      ]
  ]
