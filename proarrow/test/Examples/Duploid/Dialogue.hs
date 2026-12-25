{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}

module Examples.Duploid.Dialogue where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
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
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole, transpose)
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), UN, rmap, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.HaskValue (HaskValue (..))
import Proarrow.Profunctor.Instance.Product ((:*:) (..))
import Proarrow.Profunctor.Instance.Restricted (Plain, pattern Plain)
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Tools.SMC (cont, cut, give, thunk)
import Proarrow.Tools.SMC qualified as S
import Proarrow.Tools.SMC.Internal.Sequent (Judgement (..))
import Prelude (Bool (..), all, not, uncurry, ($), (&&), (==))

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
type BitP = S.F Bit
type BitN = S.G (OP Bit)

cancel :: S.V @(Plain Pole) (S.CoNeg (S.Neg BitP)) ~> Bit
cancel = id

cancelN :: S.C @(Plain Pole) (S.Neg (S.CoNeg BitN)) ~> OP Bit
cancelN = id

-- Opposition exchanges products and coproducts, including their units.
poleWith :: S.C @(Plain Pole) (S.Neg a S.:&& S.Neg b) :~: OP (S.V (a S.:|| b))
poleWith = Refl

polePlus :: S.C @(Plain Pole) (S.Neg a S.:|| S.Neg b) :~: OP (S.V (a S.:&& b))
polePlus = Refl

poleTerminal :: S.V (S.CoNeg S.Zero :: S.DialogueForm k S.P) :~: S.V (S.Top :: S.DialogueForm k S.P)
poleTerminal = Refl

-- Down (Up Bit) admits computations which are not returned bits.
type Shifted = S.V @(Plain Pole) (S.Thunk BitP)
type ShiftedN = S.C @(Plain Pole) (S.Up (S.Dn BitN))

separate :: Bool
separate =
  all
    ( \x ->
        unCps cancel x == x
          && unCps (unOp cancelN) x == x
          && not (returned x reject)
          && extra x reject
          && unCps (unOp extraN) x reject
    )
    [False, True]
  where
    reject _ = False
    returned = unCps (index (corepUniv @(H (CPS Bool)) @Bit))
    extra = unCps (Cps (\_ _ -> True) :: Bit ~> Shifted)
    extraN = Op (Cps (\_ _ -> True)) :: ShiftedN ~> OP Bit

-- Capture the continuation as a value so the inner consumer can
-- close over it. The original output survives both cuts.
relay :: Bool -> Cps (C () :: CPS Bool) (C ((Bool -> Bool) -> Bool))
relay x = S.runClosed @(Plain Pole) @(S.Up BitP) $ S.doubleNegC $ cont @(S.CoNeg (S.Up BitP)) \out ->
  cut
    ( cont @BitP @1 \v ->
        cut
          (cont @(S.Receiver BitP) @2 \k -> cut (S.force k) v)
          (thunk (cont @BitP @2 \w -> S.cutN (give w) out))
    )
    (Cps (\() -> x) S.-$ S.unitV)

relayChecks :: Bool
relayChecks = all (\(x, k) -> unCps (relay x) () k == k x) [(x, k) | x <- bits, k <- tables bits]

type V = P Bit :: DUPLOID (H (CPS Bool))
type K = N (Neg Bit) :: DUPLOID (H (CPS Bool))

-- All 256 total Boolean computations with a Boolean continuation.
type Effect = Bool -> (Bool -> Bool) -> Bool

effects :: [Effect]
effects = [\x k -> t x (k False) (k True) | t <- tables (tables (tables bits))]

-- The wire for a negative result is the representing object of Pole.
-- This equality concerns the target alone, independently of the source profunctor.
indexedObject :: forall {k} (b :: S.DialogueForm k S.N). S.V (S.Dn b) :~: (Pole % S.C @(Plain Pole) b)
indexedObject = Refl

-- Carry the second input across a computation on the first. Convert
-- before and after the bind, while both contexts are still open.
type Two = BitP S.:** BitP
type Program = S.V @(Plain Pole) Two ~> S.V @(Plain Pole) (S.Thunk Two)

ordinary :: Effect -> Program
ordinary f = S.toPole @Two @(S.Thunk Two) \(x, y) -> thunk S.do
  z <- S.liftExpr @(S.Up BitP) (S.plain (tabulate @Pole (Cps f))) x
  give (z, y)

viaPole :: Effect -> Program
viaPole f = S.toPole @Two @(S.Thunk Two) \(x, y) ->
  thunk
    ( S.do
        z <- S.force (S.liftExpr @(S.Thunk BitP) @BitP (Cps f) x)
        (z, y)
    )

indexedBind :: Bool
indexedBind = all agrees effects
  where
    agrees f =
      let expected (x, y) k = f x (\z -> k (z, y))
          check = sameOn [(x, y) | x <- bits, y <- bits] replies expected
      in check (unCps (ordinary f)) && check (unCps (viaPole f))
    replies = [uncurry k | k <- tables (tables bits)]

-- Co-Yoneda on the right. Only Pole has to be representable.
fromPoleTerm
  :: forall {j} {k} (b :: S.DialogueForm j S.N) (p :: j +-> k) d g
   . (Dialogue j, Profunctor p)
  => (p :.: Pole) (S.Env @(Plain p) g) (S.C @(Plain Pole) b) -> S.Expr @(Plain p) d g (S.G (Pole % S.C @(Plain Pole) b))
fromPoleTerm (m :.: k) = Sequent (S.plain (rmap (index k) m))

toPoleTerm
  :: forall {j} {k} (b :: S.DialogueForm j S.N) (p :: j +-> k) d g
   . (Dialogue j, Ob (S.C @(Plain Pole) b))
  => S.Expr @(Plain p) d g (S.G (Pole % S.C @(Plain Pole) b)) -> (p :.: Pole) (S.Env @(Plain p) g) (S.C @(Plain Pole) b)
toPoleTerm (Sequent m) = S.unPlain m :.: repUniv

type Logged = (HaskValue [Bool] :*: Cps) :: CAT (CPS Bool)

-- Start with a genuine intermediate object Bit. Unpacking chooses
-- the representing object instead, so compare after repacking.
loggedIndex :: Bool
loggedIndex = all agrees effects
  where
    step :: Logged Bit Bit
    step = HaskValue [True] :*: Cps not
    agrees f =
      let m :: S.Expr @(Plain Logged) 1 (S.Local 0 (S.F Bit)) (S.G (Pole % S.C @(Plain Pole) (S.Up BitP)))
          m = fromPoleTerm @(S.Up BitP) (step :.: tabulate (Cps f))
          observe :: S.Expr @(Plain Logged) 1 (S.Local 0 (S.F Bit)) (S.G (Pole % S.C @(Plain Pole) (S.Up BitP))) -> Bool
          observe (Sequent (S.Restricted (Plain (HaskValue events :*: Cps run)))) =
            events == [True] && sameOn bits (tables bits) run (\x -> f (not x))
      in observe m && observe (fromPoleTerm @(S.Up BitP) (toPoleTerm @(S.Up BitP) m))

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
