{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The promonads induced on either side of a profunctor.
-- 'Induced' acts on the source and 'Coinduced' on the target.
--
-- For 'Induced', writing F for its left adjoint, arrows are exactly @F a ~> F b@.
-- Strength carries an input under F on both sides. It must preserve
-- identity and composition in addition to the laws of 'Strong'.
module Proarrow.Profunctor.Instance.Induced
  ( Induced (..)
  , fromAdjMonad
  , toAdjMonad
  , rightFromCutP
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
import Proarrow.Category.Monoidal.Action (MonoidalAction (..))
import Proarrow.Category.Monoidal.Closed (Closed)
import Proarrow.Category.Monoidal.Cut
  ( DnAt
  , NegativeAction (..)
  , NegativeCut (..)
  , PositiveAction (..)
  , PositiveCut (..)
  , UpAt
  )
import Proarrow.Category.Monoidal.Dialogue (Dialogue, Pole)
import Proarrow.Category.Monoidal.Rev (REV (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..), Freyd, PremonoidalProfunctor (..), Strong (..), firstViaSwap)
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), type (+->), type (:~>))
import Proarrow.Object (pattern Objs)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), corepObj, withObCorep)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar)
import Proarrow.Profunctor.Instance.Identity (Id)
import Proarrow.Profunctor.Instance.Pairing (PairingP)
import Proarrow.Profunctor.Instance.Restricted (OnC (..), Restricted (..))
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
instance (Promonad p, Costrong Tensor p) => Costrong Tensor (Induced (KleisliForget (p :: CAT k))) where
  coact @u @x @y (Induced (KleisliForget f)) = Induced (KleisliForget (coact @Tensor @p @u @x @y f))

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

instance
  (PositiveCut p)
  => Strong RightTensor (Restricted (Induced (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))))
  where
  act @(R z) @a @b (Restricted (Induced f@Objs)) =
    withOb2 @j @b @z $
      withObCorep @p @(KL b) $
        withObCorep @p @(KL (b ** z)) $
          let g =
                cutP @p @b @a @Unit @z @(UpAt p (b ** z))
                  (rmap (leftUnitorInv @k @(UpAt p b)) (Restricted f))
                  (Restricted (corepUniv @p @(KL (b ** z))))
              out = unRestricted (rmap (leftUnitor @k @(UpAt p (b ** z))) g)
          in Restricted (Induced @(KL (b ** z)) out)

instance
  (PositiveCut p, SymMonoidal j)
  => Strong Tensor (Restricted (Induced (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))))
  where
  act @z @a @b f = dimap (swap @j @z @a) (swap @j @b @z) (act @RightTensor @_ @(R z) f) \\ f

instance
  (NegativeCut p)
  => Strong Tensor (Restricted (Coinduced (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))))
  where
  act @y @a @b (Restricted (Coinduced g@Objs)) =
    withOb2 @k @y @a $
      withObRep @p @(KL a) $
        withObRep @p @(KL (y ** a)) $
          let f =
                cutN @p @a @(DnAt p (y ** a)) @y @Unit @b
                  (Restricted (repUniv @p @(KL (y ** a))))
                  (lmap (rightUnitor @j @(DnAt p a)) (Restricted g))
          in Restricted (Coinduced @(KL (y ** a)) (unRestricted (lmap (rightUnitorInv @j @(DnAt p (y ** a))) f)))

-- | Use positive cut explicitly when the profunctor is abstract and
-- the specialised Hask and Kleisli instances might also apply.
-- Positive cut carries the extra input on the right.
rightFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b {t}. (PositiveAction t p, Ob z) => Induced p a b -> Induced p (a ** z) (b ** z)
rightFromCutP (Induced f@Objs) =
  withOb2 @v @b @z $
    withObCorep @p @(b ** z) $
      let g = cutWithP @t @p @b @a @Unit @z @(p %% (b ** z)) (rmap (unitorInv @t @(p %% b)) f) (corepUniv @p @(b ** z))
      in Induced @(b ** z) (rmap (unitor @t @(p %% (b ** z))) g)

instance {-# OVERLAPPABLE #-} (PositiveAction t p) => Strong RightTensor (Induced p) where
  act @(R z) = rightFromCutP @p @z

-- | Carry an input on the left by exchanging it before and after the cut.
actFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b {t}
   . (SymMonoidal v, PositiveAction t p, Ob z) => Induced p a b -> Induced p (z ** a) (z ** b)
actFromCutP f = dimap (swap @v @z @a) (swap @v @b @z) (rightFromCutP @p @z f) \\ f

instance {-# OVERLAPPABLE #-} (SymMonoidal v, PositiveAction t (p :: c +-> v)) => Strong Tensor (Induced p) where
  act @z @a @b = actFromCutP @p @z @a @b

-- | Use negative cut explicitly. It already carries the extra output on the left.
actFromCutN
  :: forall {c} {v} (p :: c +-> v) y a b {t}. (NegativeAction t p, Ob y) => Coinduced p a b -> Coinduced p (y ** a) (y ** b)
actFromCutN (Coinduced g@Objs) =
  withOb2 @c @y @a $
    withObRep @p @(y ** a) $
      let f = cutWithN @t @p @a @(p % (y ** a)) @y @Unit @b (repUniv @p @(y ** a)) (lmap (unitor @t @(p % a)) g)
      in Coinduced @(y ** a) (lmap (unitorInv @t @(p % (y ** a))) f)

instance {-# OVERLAPPABLE #-} (NegativeAction t p) => Strong Tensor (Coinduced p) where
  act @y @a @b = actFromCutN @p @y @a @b

instance {-# OVERLAPPABLE #-} (SymMonoidal c, NegativeAction t (p :: c +-> v)) => Strong RightTensor (Coinduced p) where
  act @(R z) = firstViaSwap @z

-- | Every adjunction out of Hask admits this strength.
actHask :: forall {n} (adj :: n +-> Type) x a b. (Adjunction adj) => Induced adj a b -> Induced adj (x, a) (x, b)
actHask m = tabulate \(x, a) -> repMap @(Induced adj) @b @(x, b) (x,) (index m a)

-- Wrapping the computation category leaves the value action unchanged.
instance (Corepresentable p, Strong Tensor (Induced (p :: c +-> v))) => Strong Tensor (Induced (OnC p)) where
  act @x (Induced @b (OnC f)) = case act @Tensor @(Induced p) @x (Induced @b f) of
    Induced g -> Induced (OnC g)

instance (Corepresentable p, Costrong Tensor (Induced (p :: c +-> v))) => Costrong Tensor (Induced (OnC p)) where
  coact @u @x @y (Induced (OnC f)) =
    case coact @Tensor @(Induced p) @u @x @y (Induced f) of
      Induced g -> Induced (OnC g)

instance Costrong Tensor (Induced (->)) where
  coact @u @x @y (Induced f) = Induced (coact @Tensor @(->) @u @x @y f)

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
instance (Closed k, SymMonoidal k, Representable p, Ob r) => Freyd (Induced (PairingP (p :: j +-> k) r))
instance (Closed k, SymMonoidal k, Representable p, Ob r) => Freyd (Coinduced (PairingP (p :: j +-> k) r))
instance Freyd (Coinduced (->))
instance Freyd (Coinduced (Costar ((,) s)))
