{-# LANGUAGE QualifiedDo #-}

-- | The Fin minimum from Jules Hedges' "A first look at programming in Poly".
-- https://julesh.com/posts/2026-06-29-first-look-programming-poly.html
module Examples.Sequent.Fin (test) where

import Data.Kind (Type)
import Examples.Sequent.DuoidalCuts (Command)
import Proarrow.Category.Instance.Prof (Prof (..))
import Proarrow.Core (Profunctor (..), type (+->))
import Proarrow.Profunctor.Instance.Coproduct ((:+:) (..))
import Proarrow.Profunctor.Instance.Day (Day (..), DayUnit (..))
import Proarrow.Profunctor.Instance.Product ((:*:) (..))
import Proarrow.Profunctor.Instance.Terminal (TerminalProfunctor (..))
import Proarrow.Profunctor.Recursive (fixP)
import Proarrow.Testing (expect)
import Proarrow.Tools.Sequent
  ( SYN (..)
  , Top
  , absorb
  , caseOf
  , exl
  , exr
  , inl
  , inr
  , liftExpr
  , runExpr
  , with
  , (**)
  , (-<)
  , type F
  , type (:&&)
  )
import Proarrow.Tools.Sequent qualified as Sqt
import Test.Tasty (TestTree)
import Test.Tasty.Falsify (testProperty)
import Prelude (Int, const, id, mapM_, show, zip, ($), (+), (-))

-- At Type, a DayUnit a b supplies one b. Each successor adds one
-- position. Only the test harness converts between Fin and lists.

type Fin :: Type +-> Type
newtype Fin a b = Fin {unFin :: (TerminalProfunctor :+: (DayUnit :*: Fin)) a b}

instance Profunctor Fin where
  dimap f g (Fin x) = Fin (dimap f g x)
  r \\ _ = r

type N = F Fin
type Layer = Top :|| (I :&& N)

-- Both alternatives use both predecessors. The first takes their heads
-- and eliminates the tensor units. The second recurses on their tails.
min :: Prof (Day Fin Fin) Fin
min = fixP \self -> runExpr @(Command Type) @(N :** N) @N \(m, n) -> caseOf
  (unroll m)
  (\zm -> zero (zm, n))
  \pm -> caseOf
    (unroll n)
    (\zn -> zero (pm, zn))
    \pn ->
      step $
        with
          ( Sqt.do
              exl pm
              exl pn
          )
          (self -< (exr pm, exr pn))
  where
    unroll :: Sqt.Expr @(Command Type) sc d g N -> Sqt.Expr sc d g Layer
    unroll = liftExpr (Prof unFin)
    roll :: Sqt.Expr @(Command Type) sc d g Layer -> Sqt.Expr sc d g N
    roll = liftExpr (Prof Fin)
    zero (x, y) = roll (inl (absorb (x ** y)))
    step x = roll (inr x)

fromList :: [b] -> Fin () b
fromList [] = Fin (InjL TerminalProfunctor)
fromList (x : xs) = Fin (InjR (DayUnit id (const x) :*: fromList xs))

toList :: Fin a b -> [b]
toList (Fin (InjL _)) = []
toList (Fin (InjR (DayUnit _ x :*: xs))) = x () : toList xs

-- A cell is labelled by its row and column. The diagonal must
-- preserve the labels and stop as soon as either axis runs out.
diagonal :: [a] -> [b] -> [(a, b)]
diagonal xs ys = toList (unProf min (Day id (fromList xs) (fromList ys) id))

test :: TestTree
test =
  testProperty "Fin minimum selects the matrix diagonal" $
    mapM_ check [(m, n) | m <- [0 .. 6], n <- [0 .. 6]]
  where
    check (m, n) = expect (show (m, n)) (zip rows cols) (diagonal rows cols)
      where
        rows = [0 .. m - 1 :: Int]
        cols = [10 .. n + 9 :: Int]
