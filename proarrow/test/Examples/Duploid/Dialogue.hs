module Examples.Duploid.Dialogue where

import Data.Kind (Type)
import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.Duploid
  ( DUPLOID (..)
  , Duploid (..)
  , IsPN (..)
  , SDuploidObj (..)
  , down
  , undown
  , unup
  , up
  , (•)
  , (◦)
  )
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), transpose)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), UN)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (Bool (..), all, not, (&&), (==))

-- The two negations change side. Neither applies Dual.
type Neg a = OP a
type CoNeg b = UN OP b

data H k (a :: k) (b :: OPPOSITE k) where
  Pairing :: (Ob a, Ob b) => (a ~> Dual b) -> H k a (OP b)

instance (Dialogue k) => Profunctor (H k) where
  dimap f (Op g) (Pairing h) = Pairing (dual g . h . f) \\ f \\ g
  r \\ Pairing _ = r

instance (Dialogue k) => Representable (H k) where
  type H k % b = Dual (CoNeg b)
  index (Pairing h) = h
  repUniv @(OP b) = withObDual @k @b (Pairing id)

instance (Dialogue k) => Corepresentable (H k) where
  type H k %% a = Neg (Dual a)
  coindex @a @b (Pairing h) = Op (transpose @a @(CoNeg b) h)
  corepUniv @a = withObDual @k @a (Pairing (doubleNegInv @k @a))

-- Swap both ports of a pairing. This includes the mixed cases with
-- two free expressions (P -> N) and two free patterns (N -> P).
turn :: forall {k} (a :: k) b. (Dialogue k) => H k a b -> H k (CoNeg b) (Neg a)
turn (Pairing h) = Pairing (transpose @a @(CoNeg b) h)

type D k = DUPLOID (H k)
type family Opp (x :: D k) :: D k where
  Opp (P a) = N (Neg a)
  Opp (N b) = P (CoNeg b)

mirror :: forall {k :: Type} (x :: D k) y. (Dialogue k) => Duploid x y -> Duploid (Opp y) (Opp x)
mirror (Duploid h) = case (pn @x, pn @y) of
  (SP, SP) -> Duploid (turn h)
  (SP, SN) -> Duploid (turn h)
  (SN, SP) -> Duploid (turn h)
  (SN, SN) -> Duploid (turn h)

type Bit = C Bool :: CPS Bool

pair :: (Bool -> Bool -> Bool) -> H (CPS Bool) Bit (Neg Bit)
pair f = Pairing (Cps f)

apply :: H (CPS Bool) Bit (Neg Bit) -> Bool -> Bool -> Bool
apply h = unCps (index h)

bits :: [Bool]
bits = [False, True]

-- All functions out of Bool, given the possible results.
tables :: [a] -> [Bool -> a]
tables xs = [\b -> if b then t else f | f <- xs, t <- xs]

roundTrips :: Bool
roundTrips = all (\f -> agrees (pair f)) (tables (tables bits))
  where
    agrees h =
      all
        ( \(x, y) ->
            let z = apply h x y
            in unCps (unOp (coindex h)) y x == z
                 && apply (cotabulate (coindex h)) x y == z
                 && apply (tabulate (index h)) x y == z
        )
        [(x, y) | x <- bits, y <- bits]

-- Both negations cancel by construction.
cancel :: CoNeg (Neg Bit) ~> Bit
cancel = id

-- Down (Up Bit) admits computations which are not returned bits.
type Shifted = H (CPS Bool) % (H (CPS Bool) %% Bit)

separate :: Bool
separate = all (\x -> unCps cancel x == x && returned x reject == False && extra x reject) [False, True]
  where
    reject _ = False
    returned = unCps (index (corepUniv @(H (CPS Bool)) @Bit))
    extra = unCps (Cps (\_ _ -> True) :: Bit ~> Shifted)

type V = P Bit :: DUPLOID (H (CPS Bool))
type K = N (Neg Bit) :: DUPLOID (H (CPS Bool))

-- All 256 total Boolean computations with a Boolean continuation.
type Effect = Bool -> (Bool -> Bool) -> Bool

effects :: [Effect]
effects = [\x k -> t x (k False) (k True) | t <- tables (tables (tables bits))]

producer :: Effect -> Duploid V V
producer f = Duploid (Pairing (Cps f))

consumer :: Effect -> Duploid K K
consumer f = Duploid (Pairing (Cps (\k x -> f x k)))

-- Compare the two PN bracketings extensionally.
associates :: Duploid V V -> Duploid K K -> Bool
associates f h = all (\t -> agrees (Duploid (pair t))) (tables (tables bits))
  where
    agrees :: Duploid V K -> Bool
    agrees g = sameVK ((h ◦ g) • f) (h ◦ (g • f))

order :: Bool
order =
  run ((h ◦ g) • f)
    && not (run (h ◦ (g • f)))
    && run (mirror f ◦ (mirror g • mirror h))
    && not (run ((mirror f ◦ mirror g) • mirror h))
  where
    f = producer (\_ _ -> True)
    g = Duploid (pair (==)) :: Duploid V K
    h = consumer (\_ _ -> False)
    run :: Duploid V K -> Bool
    run (Duploid p) = apply p False False

-- A pure comparison passes its result to k. The opposite side reverses
-- the arrows. Test every change of Boolean coordinates, including id.
pureEffect :: Effect -> Bool
pureEffect f = all (\x -> all (\k -> f x k == k (f x id)) (tables bits)) bits

classification :: Bool
classification = all check effects
  where
    check f =
      (all (\h -> associates (producer f) (consumer h)) effects == pureEffect f)
        && (all (\h -> associates (producer h) (consumer f)) effects == pureEffect f)

-- Flipping the answer is self-inverse, just like flipping the argument,
-- but constant continuations distinguish the two behaviours.
counterexample :: Bool
counterexample =
  inverse (p • p) (n ◦ n)
    && not (associates p stop)
    && not (associates abort n)
  where
    flipAnswer x k = not (k x)
    p = producer flipAnswer
    n = consumer flipAnswer
    stop = consumer (\_ _ -> False)
    abort = producer (\_ _ -> False)
    inverse :: Duploid V V -> Duploid K K -> Bool
    inverse (Duploid f) (Duploid h) =
      all
        (\(x, k) -> unCps (index f) x k == k x && unCps (index h) k x == k x)
        [(x, k) | x <- bits, k <- tables bits]

-- Both mixed shapes are observable directly. For N -> P the two
-- arguments are continuations. Use asymmetric probes to expose swaps.
sameVV :: Duploid V V -> Duploid V V -> Bool
sameVV (Duploid f) (Duploid g) = sameOn bits (tables bits) (unCps (index f)) (unCps (index g))

sameKK :: Duploid K K -> Duploid K K -> Bool
sameKK (Duploid f) (Duploid g) = sameOn (tables bits) bits (unCps (index f)) (unCps (index g))

sameKV :: Duploid K V -> Duploid K V -> Bool
sameKV (Duploid f) (Duploid g) = sameOn (tables bits) (tables bits) (unCps (index f)) (unCps (index g))

sameVK :: Duploid V K -> Duploid V K -> Bool
sameVK (Duploid f) (Duploid g) = sameOn bits bits (apply f) (apply g)

sameOn :: [x] -> [y] -> (x -> y -> Bool) -> (x -> y -> Bool) -> Bool
sameOn xs ys f g = all (\x -> all (\y -> f x y == g x y) ys) xs

-- Cover all eight polarity triples, including effectful outer arrows.
reverseCuts :: Bool
reverseCuts = all check effects
  where
    e = Duploid (pair (\x y -> x && not y)) :: Duploid V K
    p = Duploid (Pairing (Cps (\k l -> k False && l True))) :: Duploid K V
    check t =
      let f = producer t
          h = consumer t
          v = producer (\x k -> not (k x))
          n = consumer (\x k -> k (not x))
      in sameKK (mirror f) h
           && sameVV (mirror h) f
           && sameKK (mirror (v • f)) (mirror f ◦ mirror v)
           && sameVK (mirror (e • f)) (mirror f ◦ mirror e)
           && sameKV (mirror (f • p)) (mirror p ◦ mirror f)
           && sameVV (mirror (e • p)) (mirror p ◦ mirror e)
           && sameKK (mirror (p ◦ e)) (mirror e • mirror p)
           && sameVK (mirror (h ◦ e)) (mirror e • mirror h)
           && sameKV (mirror (p ◦ h)) (mirror h • mirror p)
           && sameVV (mirror (n ◦ h)) (mirror h • mirror n)
           && sameKV (mirror (mirror p)) p
           && sameVK (mirror (mirror e)) e

-- Up and Down are exchanged by the same reversal.
reverseShift :: Bool
reverseShift =
  sameOn (tables bits) functionals (observe (mirror (unup @V))) (observe (down @K))
    && sameOn (tables bits) bits (force (mirror (up @V))) (force (undown @K))
  where
    functionals = [\k -> t (k False) (k True) | t <- tables (tables bits)]
    observe :: Duploid K (P (Dual Bit)) -> (Bool -> Bool) -> ((Bool -> Bool) -> Bool) -> Bool
    observe (Duploid h) = unCps (index h)
    force :: Duploid (P (Dual Bit)) K -> (Bool -> Bool) -> Bool -> Bool
    force (Duploid h) = unCps (index h)
