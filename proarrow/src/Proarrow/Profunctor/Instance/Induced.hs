{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The promonads induced on either side of a profunctor.
-- For 'Induced', writing F for its left adjoint, arrows are exactly @F a ~> F b@.
-- Strength carries an input under F on both sides. It must preserve
-- identity and composition in addition to the laws of 'Strong'.
module Proarrow.Profunctor.Instance.Induced
  ( Induced (..)
  , bindP
  , bindN
  , fromAdjMonad
  , toAdjMonad
  , carryV
  , carryC
  , rightFromCutP
  , rightFromCutN
  , actFromCutP
  , actFromCutN
  , actHask
  , Coinduced (..)
  , fromAdjComonad
  , toAdjComonad
  ) where

import Data.Kind (Type)
import Proarrow.Adjunction (AdjComonad, AdjMonad, Adjunction)
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal (..), Tensor)
import Proarrow.Category.Monoidal.Action (Act)
import Proarrow.Category.Monoidal.Chirality (Chirality (..), moveOutput, restoreOutput)
import Proarrow.Category.Monoidal.Closed (LeftClosed, RightClosed)
import Proarrow.Category.Monoidal.Cut
  ( NegativeAction (..)
  , PositiveAction (..)
  )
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
import Proarrow.Profunctor.Instance.Costar (Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Pairing (PairingP)
import Proarrow.Profunctor.Instance.Restricted
  ( Plain (..)
  , Restricted (..)
  , ViaForget (..)
  , ViaFree (..)
  , plain
  , unPlain
  )
import Proarrow.Profunctor.Representable (CorepStar (..), Rep, RepCostar (..), Representable (..), repObj, withObRep)
import Prelude (($))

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

-- Form the induced promonad before restricting its endpoints. This
-- keeps the focus of the original cut. Only structural maps use the base.

instance (Corepresentable p, Costrong t (Induced p)) => Costrong t (Restricted (Induced (Plain p))) where
  coact @u @x @y (Restricted (Induced (Plain f))) =
    case coact @t @(Induced p) @u @x @y (Induced @(Act t u y) f) of
      Induced g -> Restricted (Induced @(KL y) (Plain g))

instance (Representable p, Costrong t (Coinduced p)) => Costrong t (Restricted (Coinduced (Plain p))) where
  coact @u @x @y (Restricted (Coinduced (Plain f))) =
    case coact @t @(Coinduced p) @u @x @y (Coinduced @(Act t u x) f) of
      Coinduced g -> Restricted (Coinduced @(KL x) (Plain g))

instance (Promonad p, Costrong t p) => Costrong t (Restricted (Induced (ViaForget p))) where
  coact @u @x @y (Restricted (Induced (MkViaForget f))) =
    Restricted (Induced @(KL y) (MkViaForget (coact @t @p @u @x @y f)))

instance (Promonad p, Costrong t p) => Costrong t (Restricted (Coinduced (ViaFree p))) where
  coact @u @x @y (Restricted (Coinduced (MkViaFree f))) =
    Restricted (Coinduced @(KL x) (MkViaFree (coact @t @p @u @x @y f)))

instance (Corepresentable p, Strong t (Induced p)) => Strong t (Restricted (Induced (Plain p))) where
  act @u @x @y (Restricted (Induced (Plain f))) =
    case act @t @(Induced p) @u @x @y (Induced @y f) of
      Induced g -> Restricted (Induced @(KL (Act t u y)) (Plain g))

instance (Representable p, Strong t (Coinduced p)) => Strong t (Restricted (Coinduced (Plain p))) where
  act @u @x @y (Restricted (Coinduced (Plain f))) =
    case act @t @(Coinduced p) @u @x @y (Coinduced @x f) of
      Coinduced g -> Restricted (Coinduced @(KL (Act t u x)) (Plain g))

instance (Promonad p, Strong t p) => Strong t (Restricted (Induced (ViaForget p))) where
  act @u @x @y (Restricted (Induced (MkViaForget f))) =
    let g = act @t @p @u @x @y f in Restricted (Induced @(KL (Act t u y)) (MkViaForget g)) \\ g

instance (Promonad p, Strong t p) => Strong t (Restricted (Coinduced (ViaFree p))) where
  act @u @x @y (Restricted (Coinduced (MkViaFree f))) =
    let g = act @t @p @u @x @y f in Restricted (Coinduced @(KL (Act t u x)) (MkViaFree g)) \\ g

-- | Carry a computation port on the left. Restore the port as an input
-- to the universal arrow, compose, then move it back to the output.
carryC
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Representable p, Ob z) => Coinduced p a b -> Coinduced p (z ** a) (z ** b)
carryC (Coinduced f@Objs) =
  withOb2 @c @z @a $
    withObRep @p @(z ** a) $
      let unpack = moveOutput @p @(p % (z ** a)) @z @a (repUniv @p @(z ** a))
      in Coinduced (restoreOutput @p @(p % (z ** a)) @z @b (lmap (index unpack) f))

-- | Carry a value port on the right. Move the port into the output
-- of the universal arrow, compose, then restore it to the input.
carryV
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Corepresentable p, Ob z) => Induced p a b -> Induced p (a ** z) (b ** z)
carryV (Induced f@Objs) =
  withOb2 @v @b @z $
    withObCorep @p @(b ** z) $
      let pack = move @p @b @z @(p %% (b ** z)) (corepUniv @p @(b ** z))
      in Induced (restore @p @a @z @(p %% (b ** z)) (rmap (coindex pack) f))

-- | Sequence a command with a consumer that captures extra inputs.
bindP
  :: forall p a z x w
   . (Corepresentable p, Strong Tensor (Induced p), Ob a, Ob z)
  => p x (p %% a) -> p (z ** a) w -> p (z ** x) w
bindP f g = rmap (coindex g) (unInduced (second' @z (Induced @a f)))

-- | Sequence a producer with extra outputs and a consumer.
bindN
  :: forall p b y x w
   . (Representable p, Strong RightTensor (Coinduced p), Ob b, Ob y)
  => p x (b ** y) -> p (p % b) w -> p x (w ** y)
bindN f g = lmap (index f) (unCoinduced (first' @y (Coinduced @b g)))

-- | Carry an input on the left through a positive cut.
actFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b. (PositiveAction p, Ob z) => Induced p a b -> Induced p (z ** a) (z ** b)
actFromCutP (Induced f@Objs) =
  withOb2 @v @z @b $
    withObCorep @p @(z ** b) $
      Induced @(z ** b) (rmap rightUnitor (cutWithP @p @b @a @Unit @z @(p %% (z ** b)) (rmap rightUnitorInv f) corepUniv))

instance {-# OVERLAPPABLE #-} (PositiveAction p) => Strong Tensor (Induced p) where
  act @z = actFromCutP @p @z

-- | Carry an input on the right by exchanging it before and after the cut.
rightFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b
   . (SymMonoidal v, PositiveAction p, Ob z) => Induced p a b -> Induced p (a ** z) (b ** z)
rightFromCutP f = dimap (swap @v @a @z) (swap @v @z @b) (actFromCutP @p @z f) \\ f

instance {-# OVERLAPPABLE #-} (SymMonoidal v, PositiveAction (p :: c +-> v)) => Strong RightTensor (Induced p) where
  act @(R z) = rightFromCutP @p @z

-- | Carry an output on the right through a negative cut.
rightFromCutN
  :: forall {c} {v} (p :: c +-> v) y a b. (NegativeAction p, Ob y) => Coinduced p a b -> Coinduced p (a ** y) (b ** y)
rightFromCutN (Coinduced g@Objs) =
  withOb2 @c @a @y $
    withObRep @p @(a ** y) $
      Coinduced @(a ** y) (lmap leftUnitorInv (cutWithN @p @a @(p % (a ** y)) @y @Unit @b repUniv (lmap leftUnitor g)))

instance {-# OVERLAPPABLE #-} (NegativeAction p) => Strong RightTensor (Coinduced p) where
  act @(R y) = rightFromCutN @p @y

-- | Carry an output on the left by exchanging it before and after the cut.
actFromCutN
  :: forall {c} {v} (p :: c +-> v) y a b
   . (SymMonoidal c, NegativeAction p, Ob y) => Coinduced p a b -> Coinduced p (y ** a) (y ** b)
actFromCutN f = dimap (swap @c @y @a) (swap @c @b @y) (rightFromCutN @p @y f) \\ f

instance {-# OVERLAPPABLE #-} (SymMonoidal c, NegativeAction (p :: c +-> v)) => Strong Tensor (Coinduced p) where
  act @y = actFromCutN @p @y

-- | Every adjunction out of Hask admits this strength.
actHask :: forall {n} (adj :: n +-> Type) x a b. (Adjunction adj) => Induced adj a b -> Induced adj (x, a) (x, b)
actHask m = tabulate \(x, a) -> repMap @(Induced adj) @b @(x, b) (x,) (index m a)

-- Restricting two identity endpoints preserves the induced promonad.
instance (Corepresentable p, Strong Tensor (Induced p)) => Strong Tensor (Induced (Restricted (Plain p))) where
  act @x (Induced @b f) = case act @Tensor @(Induced p) @x (Induced @b (unPlain f)) of
    Induced g -> Induced (plain g)
instance (Corepresentable p, Strong RightTensor (Induced p)) => Strong RightTensor (Induced (Restricted (Plain p))) where
  act @(R x) (Induced @b f) = case act @RightTensor @(Induced p) @(R x) (Induced @b (unPlain f)) of
    Induced g -> Induced (plain g)
instance (Corepresentable p, Freyd (Induced p)) => Freyd (Induced (Restricted (Plain p)))

instance (Representable p, Strong Tensor (Coinduced p)) => Strong Tensor (Coinduced (Restricted (Plain p))) where
  act @x (Coinduced @b f) = case act @Tensor @(Coinduced p) @x (Coinduced @b (unPlain f)) of
    Coinduced g -> Coinduced (plain g)
instance (Representable p, Strong RightTensor (Coinduced p)) => Strong RightTensor (Coinduced (Restricted (Plain p))) where
  act @(R x) (Coinduced @b f) = case act @RightTensor @(Coinduced p) @(R x) (Coinduced @b (unPlain f)) of
    Coinduced g -> Coinduced (plain g)
instance (Representable p, Freyd (Coinduced p)) => Freyd (Coinduced (Restricted (Plain p)))

instance (Costrong t Id) => Costrong t (Induced Id) where
  coact @u @x @y (Induced f) = Induced (coact @t @Id @u @x @y f)
instance (Costrong t Id) => Costrong t (Coinduced Id) where
  coact @u @x @y (Coinduced f) = Coinduced (coact @t @Id @u @x @y f)

instance (Costrong t (->)) => Costrong t (Induced (->)) where
  coact @u @x @y (Induced f) = Induced (coact @t @(->) @u @x @y f)

instance (Costrong t (->)) => Costrong t (Coinduced (->)) where
  coact @u @x @y (Coinduced f) = Coinduced (coact @t @(->) @u @x @y f)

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

instance (SymMonoidal k) => Freyd (Induced (Id :: CAT k))
instance (SymMonoidal k) => Freyd (Coinduced (Id :: CAT k))
instance (Dialogue k) => Freyd (Induced (Pole @k))
instance (Dialogue k) => Freyd (Coinduced (Pole @k))
instance (LeftClosed k, SymMonoidal k, Representable p, Ob r) => Freyd (Induced (PairingP (p :: j +-> k) r))
instance (RightClosed k, SymMonoidal k, Representable p, Ob r) => Freyd (Coinduced (PairingP (p :: j +-> k) r))
instance Freyd (Coinduced (->))
instance Freyd (Coinduced (Costar ((,) s)))
