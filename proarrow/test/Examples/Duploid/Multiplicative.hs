{-# LANGUAGE AllowAmbiguousTypes #-}

module Examples.Duploid.Multiplicative where

import Data.List (lookup, permutations)
import Examples.Duploid.Dialogue (Bit, H (..), Neg, bits, consumer, effects, producer, tables, turn)
import Proarrow.Category.Instance.Cps (CPS, Cps (..))
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..), (•), (◦))
import Proarrow.Category.Instance.Opposite (OPPOSITE)
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Core (CategoryOf (..), lmap, obj, rmap)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (Bool (..), all, not, ($), (&&), (/=), (==))
import Prelude qualified as P

-- The existing Monoidal (OPPOSITE k) instance computes De Morgan par.
type Par (a :: OPPOSITE k) b = a ** b

move
  :: forall {k} (x :: k) u y
   . (Dialogue k, Ob x, Ob u, Ob y)
  => H k (x ** u) (Neg y) -> H k x (Par (Neg u) (Neg y))
move (Pairing f) = withOb2 @k @u @y (Pairing (linDist @k @x @u @y f))

restore
  :: forall {k} (x :: k) u y
   . (Dialogue k, Ob x, Ob u, Ob y)
  => H k x (Par (Neg u) (Neg y)) -> H k (x ** u) (Neg y)
restore (Pairing f) = withOb2 @k @x @u (Pairing (linDistInv @k @x @u @y f))

-- Expose the cut ports first. The spectators are x, b, u and y.
positive
  :: forall {k} (a :: k) x b u y
   . (Dialogue k, Ob a, Ob x, Ob b, Ob u, Ob y)
  => H k x (Par (Neg (Dual a)) (Neg b))
  -> H k (a ** u) (Neg y)
  -> H k (x ** u) (Par (Neg y) (Neg b))
positive f g =
  withOb2 @k @y @b $
    restore @x @u @(y ** b) $
      rmap (associator @(OPPOSITE k) @(Neg u) @(Neg y) @(Neg b)) $
        rmap (coindex (move @a @u @y g) ** obj @(Neg b)) f

-- Turn the whole cut around. Both argument order and polarity reverse.
negative
  :: forall {k} (a :: k) x b u y
   . (Dialogue k, Ob a, Ob x, Ob b, Ob u, Ob y)
  => H k x (Par (Neg a) (Neg b))
  -> H k (Dual a ** u) (Neg y)
  -> H k (x ** u) (Par (Neg y) (Neg b))
negative f g = turn (positive @a @y @u @b @x (turn g) (turn f))

-- Both cuts have two inputs and two outputs after plugging.
type Square = H (CPS Bool) (Bit ** Bit) (Par (Neg Bit) (Neg Bit))

checkSquare :: Square -> ((Bool, Bool) -> (Bool, Bool) -> Bool) -> Bool
checkSquare h expected =
  all
    (\(x, u, y, b) -> unCps (index h) (x, u) (y, b) == expected (x, u) (y, b))
    [(x, u, y, b) | x <- bits, u <- bits, y <- bits, b <- bits]

cuts :: Bool
cuts = all check effects
  where
    check t =
      let f x (k, b) = t x k /= b
          g (a, u) y = a /= (u && y)
          h x (a, b) = (x && a) /= b
          j (k, u) y = t y k /= u
          pos = positive @Bit @Bit @Bit @Bit @Bit (Pairing (Cps f)) (Pairing (Cps g))
          neg = negative @Bit @Bit @Bit @Bit @Bit (Pairing (Cps h)) (Pairing (Cps j))
      in checkSquare pos (\(x, u) (y, b) -> f x ((\a -> g (a, u) y), b))
           && checkSquare neg (\(x, u) (y, b) -> j ((\a -> h x (a, b)), u) y)

-- Compare moving u and v separately with moving their tensor at once.
coherent :: Bool
coherent = all check (tables (tables (tables bits)))
  where
    check t =
      let f :: H (CPS Bool) ((Bit ** Bit) ** Bit) (Neg Bit)
          f = Pairing (Cps (\((x, u), v) y -> t x u v /= y))
          twice = move @Bit @Bit @(Bit ** Bit) (move @(Bit ** Bit) @Bit @Bit f)
          together =
            rmap
              (associator @(OPPOSITE (CPS Bool)) @(Neg Bit) @(Neg Bit) @(Neg Bit))
              (move @Bit @(Bit ** Bit) @Bit (lmap (associatorInv @(CPS Bool) @Bit @Bit @Bit) f))
          back = restore @(Bit ** Bit) @Bit @Bit (restore @Bit @Bit @(Bit ** Bit) twice)
      in all
           ( \(x, u, v, y) ->
               unCps (index twice) x (u, (v, y)) == unCps (index together) x (u, (v, y))
                 && unCps (index back) ((x, u), v) y == unCps (index f) ((x, u), v) y
           )
           [(x, u, v, y) | x <- bits, u <- bits, v <- bits, y <- bits]

-- Moving the unit should amount to the two unitors.
unit :: Bool
unit = all check (tables (tables bits))
  where
    check t =
      let f :: H (CPS Bool) (Bit ** Unit) (Neg Bit)
          f = Pairing (Cps (\(x, ()) y -> t x y))
          moved = move @Bit @(Unit @(CPS Bool)) @Bit f
          direct =
            rmap
              (leftUnitorInv @(OPPOSITE (CPS Bool)) @(Neg Bit))
              (lmap (rightUnitorInv @(CPS Bool) @Bit) f)
      in all
           (\(x, y) -> unCps (index moved) x ((), y) == unCps (index direct) x ((), y))
           [(x, y) | x <- bits, y <- bits]

-- Change CPS linear distribution by complementing its answer. The
-- inverse complements too. Naturality and round trips survive, whereas
-- moving two factors separately introduces one extra complement.
twist :: ((a, b) -> c -> Bool) -> a -> (b, c) -> Bool
twist f a (b, c) = not (f (a, b) c)

untwist :: (a -> (b, c) -> Bool) -> (a, b) -> c -> Bool
untwist f (a, b) c = not (f a (b, c))

counterexample :: Bool
counterexample =
  let f ((x, u), v) y = (x && u) /= (v && y)
      direct = twist (\(x, (u, v)) y -> f ((x, u), v) y)
  in all
       ( \(x, u, v, y) ->
           untwist (twist f) ((x, u), v) y == f ((x, u), v) y
             && twist (twist f) x (u, (v, y)) /= direct x ((u, v), y)
       )
       [(x, u, v, y) | x <- bits, u <- bits, v <- bits, y <- bits]

-- A coordinate change on D Bit is a permutation of the four predicates.
-- Encode a predicate by its two answers so that we can compare maps.
type Answers = (Bool, Bool)
type Coordinates = [(Answers, Answers)]

coordinates :: [Coordinates]
coordinates = [P.zip points ys | ys <- permutations points]
  where
    points = [(a, b) | a <- bits, b <- bits]

change :: Coordinates -> (Bool -> Bool) -> Bool -> Bool
change p k = case lookup (k False, k True) p of
  P.Just (a, b) -> \x -> if x then b else a
  P.Nothing -> P.error "incomplete predicate permutation"

-- p and n decode the positive and negative copies of D Bit. Both copies
-- of Bit are fixed. The negative comparison acts contravariantly on
-- coordinates, so a candidate d takes a positive input to a negative one.
shiftComparisons :: Bool
shiftComparisons = P.and [unique p n | p <- coordinates, n <- coordinates]
  where
    unique p n =
      let fUp = Cps (\((), x) k -> change n k x)
          fUndown = Cps (\((), k) x -> change p k x)
          upPacked = unCps (linDist @(CPS Bool) @Unit @Bit @(Dual Bit) fUp) ()
          downPacked = unCps (linDist @(CPS Bool) @Unit @(Dual Bit) @Bit fUndown) ()
          fits d = P.and [downPacked (k, x) == upPacked (x, change d k) | k <- tables bits, x <- bits]
          recovered d = P.and [lookup k p == lookup y n | (k, y) <- d]
      in case P.filter fits coordinates of
           [d] -> recovered d
           _ -> False

-- Move both inputs of evaluation at Bit ⊗ Bit. With the comparisons
-- on the factors fixed, only the identity on the pair survives.
tensorComparison :: Bool
tensorComparison =
  let probe = Pairing (Cps (\((k, x), y) () -> k (x, y))) :: H (CPS Bool) ((Dual (Bit ** Bit) ** Bit) ** Bit) (Neg Unit)
      twice = move @(Dual (Bit ** Bit)) @Bit @(Bit ** Unit) (move @(Dual (Bit ** Bit) ** Bit) @Bit @Unit probe)
      once = move @(Dual (Bit ** Bit)) @(Bit ** Bit) @Unit (lmap (associatorInv @(CPS Bool) @(Dual (Bit ** Bit)) @Bit @Bit) probe)
      fits d =
        P.and
          [ unCps (index twice) k (x, (y, ())) == unCps (index once) k (xy, ())
          | ((x, y), xy) <- d
          , k <- P.map P.uncurry (tables (tables bits))
          ]
  in case P.filter fits coordinates of
       [d] -> all (P.uncurry (==)) d
       _ -> False

-- Recover both effectful actions from just the command part of chi.
-- Tensor moves the spectator out of up before cutting. Par moves it
-- out of undown in the other direction.
type PairBits = Bit ** Bit
type PairK = Dual PairBits

effectfulActions :: Bool
effectfulActions = all check effects
  where
    delay = corepUniv @(H (CPS Bool)) @PairBits
    unwrap = repUniv @(H (CPS Bool)) @(Neg PairBits)
    check t =
      let left :: Duploid (P Bit :: DUPLOID (H (CPS Bool))) (N (Neg (Bit ** PairK)))
          left = Duploid (move @Bit @Bit @PairK delay) • producer t
          right :: Duploid (P (PairK ** Bit) :: DUPLOID (H (CPS Bool))) (N (Neg Bit))
          right = consumer t ◦ Duploid (restore @PairK @Bit @Bit unwrap)
      in case (left, right) of
           (Duploid l, Duploid r) ->
             let tensor = unCps (index (restore @Bit @Bit @PairK l))
                 par = unCps (index (move @PairK @Bit @Bit r))
             in P.and
                  [ tensor (x, u) k == t x (\y -> k (y, u))
                      && par k (u, x) == t x (\y -> k (u, y))
                  | x <- bits
                  , u <- bits
                  , k <- P.map P.uncurry (tables (tables bits))
                  ]
