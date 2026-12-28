{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The promonads induced on either side of a profunctor.
-- For 'Induced', writing F for its left adjoint, arrows are exactly @F a ~> F b@.
-- Strength carries an input under F on both sides. It must preserve
-- identity and composition in addition to the laws of 'Strong'.
module Proarrow.Profunctor.Instance.Induced
  ( Induced (..)
  , PositiveBind
  , NegativeBind
  , bindP
  , bindN
  , fromAdjMonad
  , toAdjMonad
  , actHask
  , Coinduced (..)
  , fromAdjComonad
  , toAdjComonad
  ) where

import Data.Kind (Type)
import Proarrow.Adjunction (AdjComonad, AdjMonad, Adjunction)
import Proarrow.Category.Instance.Kleisli (KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal (..), Tensor)
import Proarrow.Category.Monoidal.Chirality (Chirality (..), moveOutput, restoreOutput)
import Proarrow.Category.Monoidal.Closed (LeftClosed, RightClosed)
import Proarrow.Category.Monoidal.Dialogue (Dialogue, Pole)
import Proarrow.Category.Monoidal.Rev (REV (..), RightTensor)
import Proarrow.Category.Monoidal.Strength
  ( Costrong (..)
  , Freyd
  , PremonoidalProfunctor (..)
  , Strong (..)
  , first'
  , firstViaSwap
  , second'
  )
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), lmap, rmap, type (+->), type (:~>))
import Proarrow.Object (pattern Objs)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), corepObj, withObCorep)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Pairing (PairingP)
import Proarrow.Profunctor.Representable (CorepStar (..), Rep, RepCostar (..), Representable (..), repObj, withObRep)
import Prelude (fst, snd, ($))

-- | 'AdjMonad' with the intermediate object eliminated by co-Yoneda.
type Induced :: (n +-> k) -> CAT k
data Induced adj a b where
  Induced :: (Ob b) => {unInduced :: adj a (adj %% b)} -> Induced adj a b

instance (Corepresentable adj) => Profunctor (Induced adj) where
  dimap f g (Induced h) = Induced (dimap f (corepMap @adj g) h) \\ g
  r \\ Induced h = r \\ h

instance (Corepresentable adj) => Promonad (Induced adj) where
  id = Induced corepUniv
  Induced g . Induced f = Induced (rmap (coindex g) f)

instance (Adjunction adj) => Representable (Induced adj) where
  type Induced adj % a = adj % (adj %% a)
  index (Induced f) = index f
  repUniv @a = withObCorep @adj @a (Induced repUniv)

fromAdjMonad :: (Corepresentable adj) => AdjMonad adj :~> Induced adj
fromAdjMonad (f :.: CorepStar g) = Induced (rmap g f)

toAdjMonad :: forall adj. (Corepresentable adj) => Induced adj :~> AdjMonad adj
toAdjMonad (Induced @b f) = f :.: CorepStar (corepObj @adj @b)

-- | 'AdjComonad' with the intermediate object eliminated by co-Yoneda.
-- Arrows are maps between represented objects @adj % a ~> adj % b@.
-- In particular, @Coinduced (KleisliFree p)@ recovers @p@.
type Coinduced :: (n +-> k) -> CAT n
data Coinduced adj a b where
  Coinduced :: (Ob a) => {unCoinduced :: adj (adj % a) b} -> Coinduced adj a b

instance (Representable adj) => Profunctor (Coinduced adj) where
  dimap f g (Coinduced h) = Coinduced (dimap (repMap @adj f) g h) \\ f
  r \\ Coinduced h = r \\ h

instance (Representable adj) => Promonad (Coinduced adj) where
  id = Coinduced repUniv
  Coinduced g . Coinduced f = Coinduced (lmap (index f) g)

instance (Adjunction adj) => Corepresentable (Coinduced adj) where
  type Coinduced adj %% a = adj %% (adj % a)
  coindex (Coinduced f) = coindex f
  corepUniv @a = withObRep @adj @a (Coinduced corepUniv)

fromAdjComonad :: (Representable adj) => AdjComonad adj :~> Coinduced adj
fromAdjComonad (RepCostar f :.: g) = Coinduced (lmap f g)

toAdjComonad :: forall adj. (Representable adj) => Coinduced adj :~> AdjComonad adj
toAdjComonad (Coinduced @a f) = RepCostar (repObj @adj @a) :.: f

-- Inducing along KleisliForget recovers the original promonad.
instance (Promonad p, Costrong t p) => Costrong t (Induced (KleisliForget (p :: CAT k))) where
  coact @u @x @y (Induced (KleisliForget f)) = Induced (KleisliForget (coact @t @p @u @x @y f))

instance (Promonad p, Costrong t p) => Costrong t (Coinduced (KleisliFree (p :: CAT k))) where
  coact @u @x @y (Coinduced (KleisliFree f)) = Coinduced (KleisliFree (coact @t @p @u @x @y f))

instance (Monoidal k, Promonad p, Strong Tensor p) => Strong Tensor (Induced (KleisliForget (p :: CAT k))) where
  act @x (Induced (KleisliForget f)) =
    let g = act @Tensor @p @x f
    in Induced (KleisliForget g) \\ g

instance (Monoidal k, Promonad p, Strong Tensor p) => Strong Tensor (Coinduced (KleisliFree (p :: CAT k))) where
  act @x (Coinduced (KleisliFree f)) =
    let g = act @Tensor @p @x f
    in Coinduced (KleisliFree g) \\ g

instance (Monoidal k, Promonad p, Strong RightTensor p) => Strong RightTensor (Induced (KleisliForget (p :: CAT k))) where
  act @(R x) (Induced (KleisliForget f)) =
    let g = act @RightTensor @p @(R x) f
    in Induced (KleisliForget g) \\ g

instance (Monoidal k, Promonad p, Strong RightTensor p) => Strong RightTensor (Coinduced (KleisliFree (p :: CAT k))) where
  act @(R x) (Coinduced (KleisliFree f)) =
    let g = act @RightTensor @p @(R x) f
    in Coinduced (KleisliFree g) \\ g

-- | Sequence computations while carrying captured inputs on the left.
type PositiveBind p = (Corepresentable p, Strong Tensor (Induced p))

-- | Sequence consumers while carrying captured outputs on the right.
type NegativeBind p = (Representable p, Strong RightTensor (Coinduced p))

-- | Sequence a command with a consumer that captures extra inputs.
bindP
  :: forall p a z x w
   . (PositiveBind p, Ob a, Ob z)
  => p x (p %% a) -> p (z ** a) w -> p (z ** x) w
bindP f g = rmap (coindex g) (unInduced (second' @z (Induced @a f)))

-- | Sequence a producer with extra outputs and a consumer.
bindN
  :: forall p b y x w
   . (NegativeBind p, Ob b, Ob y)
  => p x (b ** y) -> p (p % b) w -> p x (w ** y)
bindN f g = lmap (index f) (unCoinduced (first' @y (Coinduced @b g)))

-- | Every adjunction out of Hask admits this strength.
actHask :: forall {n} (adj :: n +-> Type) x a b. (Adjunction adj) => Induced adj a b -> Induced adj (x, a) (x, b)
actHask m = tabulate \(x, a) -> repMap @(Induced adj) @b @(x, b) (x,) (index m a)

instance (Costrong t Id) => Costrong t (Induced Id) where
  coact @u @x @y (Induced f) = Induced (coact @t @Id @u @x @y f)
instance (Costrong t Id) => Costrong t (Coinduced Id) where
  coact @u @x @y (Coinduced f) = Coinduced (coact @t @Id @u @x @y f)

instance (Costrong t (->)) => Costrong t (Induced (->)) where
  coact @u @x @y (Induced f) = Induced (coact @t @(->) @u @x @y f)

instance (Costrong t (->)) => Costrong t (Coinduced (->)) where
  coact @u @x @y (Coinduced f) = Coinduced (coact @t @(->) @u @x @y f)

instance (Strong t Id) => Strong t (Induced Id) where
  act @u (Induced f) = let g = act @t @Id @u f in Induced g \\ g
instance (Strong t Id) => Strong t (Coinduced Id) where
  act @u (Coinduced f) = let g = act @t @Id @u f in Coinduced g \\ g

instance Strong Tensor (Coinduced (->)) where
  act @x (Coinduced f) = Coinduced (second' @x f)
instance Strong RightTensor (Coinduced (->)) where
  act @(R x) (Coinduced f) = Coinduced (first' @x f)

-- Observe the carried output at the incoming state.
instance Strong Tensor (Coinduced (Costar ((,) s))) where
  act (Coinduced (Costar f)) = Coinduced (Costar \(s, k) -> (fst (k s), f (s, \t -> snd (k t))))
instance Strong RightTensor (Coinduced (Costar ((,) s))) where
  act @(R x) = firstViaSwap @x

instance Strong Tensor (Induced (->)) where
  act = actHask
instance (Adjunction (Costar f)) => Strong Tensor (Induced (Costar f :: n +-> Type)) where
  act = actHask
instance (Adjunction (Rep f)) => Strong Tensor (Induced (Rep f :: n +-> Type)) where
  act = actHask
instance (Adjunction (p :.: q)) => Strong Tensor (Induced (p :.: q :: n +-> Type)) where
  act = actHask

instance Strong RightTensor (Induced (->)) where
  act @(R z) = firstViaSwap @z
instance (Adjunction (Costar f)) => Strong RightTensor (Induced (Costar f :: n +-> Type)) where
  act @(R z) = firstViaSwap @z
instance (Adjunction (Rep f)) => Strong RightTensor (Induced (Rep f :: n +-> Type)) where
  act @(R z) = firstViaSwap @z
instance (Adjunction (p :.: q)) => Strong RightTensor (Induced (p :.: q :: n +-> Type)) where
  act @(R z) = firstViaSwap @z

-- Carry a computation port on the left. Restore the port as an input
-- to the universal arrow, compose, then move it back to the output.
carryC
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Representable p, Ob z) => Coinduced p a b -> Coinduced p (z ** a) (z ** b)
carryC (Coinduced f@Objs) =
  withOb2 @c @z @a $
    withObRep @p @(z ** a) $
      let unpack = moveOutput @p @(p % (z ** a)) @z @a (repUniv @p @(z ** a))
      in Coinduced (restoreOutput @p @(p % (z ** a)) @z @b (lmap (index unpack) f))

-- Carry a value port on the right. Move the port into the output
-- of the universal arrow, compose, then restore it to the input.
carryV
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Corepresentable p, Ob z) => Induced p a b -> Induced p (a ** z) (b ** z)
carryV (Induced f@Objs) =
  withOb2 @v @b @z $
    withObCorep @p @(b ** z) $
      let pack = move @p @b @z @(p %% (b ** z)) (corepUniv @p @(b ** z))
      in Induced (restore @p @a @z @(p %% (b ** z)) (rmap (coindex pack) f))

instance (Dialogue k) => Strong RightTensor (Induced (Pole @k)) where
  act @(R x) = carryV @Pole @x
instance (Dialogue k) => Strong Tensor (Induced (Pole @k)) where
  act @x = leftViaSwap @x
instance (Dialogue k) => Strong Tensor (Coinduced (Pole @k)) where
  act @x = carryC @Pole @x
instance (Dialogue k) => Strong RightTensor (Coinduced (Pole @k)) where
  act @(R x) = firstViaSwap @x

instance (LeftClosed k, SymMonoidal k, Representable p, Ob r) => Strong RightTensor (Induced (PairingP (p :: j +-> k) r)) where
  act @(R x) = carryV @(PairingP p r) @x
instance (LeftClosed k, SymMonoidal k, Representable p, Ob r) => Strong Tensor (Induced (PairingP (p :: j +-> k) r)) where
  act @x = leftViaSwap @x
instance (RightClosed k, SymMonoidal k, Representable p, Ob r) => Strong Tensor (Coinduced (PairingP (p :: j +-> k) r)) where
  act @x = carryC @(PairingP p r) @x
instance (RightClosed k, SymMonoidal k, Representable p, Ob r) => Strong RightTensor (Coinduced (PairingP (p :: j +-> k) r)) where
  act @(R x) = firstViaSwap @x

leftViaSwap
  :: forall {k} {p :: CAT k} x a b. (SymMonoidal k, Strong RightTensor p, Ob x) => p a b -> p (x ** a) (x ** b)
leftViaSwap f = dimap (swap @k @x @a) (swap @k @b @x) (first' @x f) \\ f

instance {-# OVERLAPPABLE #-} (Corepresentable p, Strong Tensor (Induced p), Strong RightTensor (Induced p)) => PremonoidalProfunctor (Induced p)
instance {-# OVERLAPPABLE #-} (Representable p, Strong Tensor (Coinduced p), Strong RightTensor (Coinduced p)) => PremonoidalProfunctor (Coinduced p)

instance
  (Freyd p)
  => PremonoidalProfunctor (Induced (KleisliForget (p :: CAT k)))
  where
  premon (Induced f) (Induced g) = let h = premon f g in Induced h \\ h

instance
  (Freyd p)
  => PremonoidalProfunctor (Coinduced (KleisliFree (p :: CAT k)))
  where
  premon (Coinduced f) (Coinduced g) = let h = premon f g in Coinduced h \\ h

instance (Freyd p) => Freyd (Induced (KleisliForget p))
instance (Freyd p) => Freyd (Coinduced (KleisliFree p))
instance Freyd (Induced (->))
instance (Adjunction (Costar f)) => Freyd (Induced (Costar f :: n +-> Type))
instance (Adjunction (Rep f)) => Freyd (Induced (Rep f :: n +-> Type))
instance (Adjunction (p :.: q)) => Freyd (Induced (p :.: q :: n +-> Type))

instance (Monoidal k) => Freyd (Induced (Id :: CAT k))
instance (Monoidal k) => Freyd (Coinduced (Id :: CAT k))
instance (Dialogue k) => Freyd (Induced (Pole @k))
instance (Dialogue k) => Freyd (Coinduced (Pole @k))
instance (LeftClosed k, SymMonoidal k, Representable p, Ob r) => Freyd (Induced (PairingP (p :: j +-> k) r))
instance (RightClosed k, SymMonoidal k, Representable p, Ob r) => Freyd (Coinduced (PairingP (p :: j +-> k) r))
instance Freyd (Coinduced (->))
instance Freyd (Coinduced (Costar ((,) s)))
