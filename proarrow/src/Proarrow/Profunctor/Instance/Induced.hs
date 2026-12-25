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
import Proarrow.Category.Monoidal.Action (Act, MonoidalAction (..))
import Proarrow.Category.Monoidal.Closed (LeftClosed, RightClosed)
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

-- A model can supply strength directly even without a cut with residual
-- ports. For abstract models use the cut instance below. Where both
-- apply the strengths must agree.
instance {-# INCOHERENT #-} (Corepresentable p, Strong Tensor (Induced p)) => Strong Tensor (Restricted (Induced (Plain p))) where
  act @z @_ @b (Restricted (Induced (Plain f))) =
    case act @Tensor @(Induced p) @z (Induced @b f) of
      Induced g -> Restricted (Induced @(KL (z ** b)) (Plain g))

instance {-# INCOHERENT #-} (Representable p, Strong RightTensor (Coinduced p)) => Strong RightTensor (Restricted (Coinduced (Plain p))) where
  act @(R y) @a (Restricted (Coinduced (Plain g))) =
    case act @RightTensor @(Coinduced p) @(R y) (Coinduced @a g) of
      Coinduced f -> Restricted (Coinduced @(KL (a ** y)) (Plain f))

instance (Corepresentable p, Costrong t (Induced p)) => Costrong t (Restricted (Induced (Plain p))) where
  coact @u @x @y (Restricted (Induced (Plain f))) =
    case coact @t @(Induced p) @u @x @y (Induced @(Act t u y) f) of
      Induced g -> Restricted (Induced @(KL y) (Plain g))

instance (Representable p, Costrong t (Coinduced p)) => Costrong t (Restricted (Coinduced (Plain p))) where
  coact @u @x @y (Restricted (Coinduced (Plain f))) =
    case coact @t @(Coinduced p) @u @x @y (Coinduced @(Act t u x) f) of
      Coinduced g -> Restricted (Coinduced @(KL x) (Plain g))

instance {-# INCOHERENT #-} (Promonad p, Strong Tensor p) => Strong Tensor (Restricted (Induced (ViaForget p))) where
  act @z @_ @b (Restricted (Induced (MkViaForget f))) =
    let g = act @Tensor @p @z f in Restricted (Induced @(KL (z ** b)) (MkViaForget g)) \\ g

instance {-# INCOHERENT #-} (Promonad p, Strong RightTensor p) => Strong RightTensor (Restricted (Coinduced (ViaFree p))) where
  act @(R y) @a (Restricted (Coinduced (MkViaFree f))) =
    let g = act @RightTensor @p @(R y) f in Restricted (Coinduced @(KL (a ** y)) (MkViaFree g)) \\ g

instance (Promonad p, Costrong t p) => Costrong t (Restricted (Induced (ViaForget p))) where
  coact @u @x @y (Restricted (Induced (MkViaForget f))) =
    Restricted (Induced @(KL y) (MkViaForget (coact @t @p @u @x @y f)))

instance (Promonad p, Costrong t p) => Costrong t (Restricted (Coinduced (ViaFree p))) where
  coact @u @x @y (Restricted (Coinduced (MkViaFree f))) =
    Restricted (Coinduced @(KL x) (MkViaFree (coact @t @p @u @x @y f)))

instance
  {-# OVERLAPPABLE #-}
  (PositiveCut (Restricted p), Promonad v, Promonad c, Corepresentable p)
  => Strong Tensor (Restricted (Induced (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))))
  where
  act @z @a @b (Restricted (Induced f@Objs)) =
    withOb2 @j @z @b $
      withObCorep @p @(KL b) $
        withObCorep @p @(KL (z ** b)) $
          let g =
                cutP @(Restricted p) @b @a @Unit @z @(UpAt p (z ** b))
                  (rmap (rightUnitorInv @k @(UpAt p b)) (Restricted f))
                  (var @(Restricted p) @(z ** b))
              out = unRestricted (rmap (rightUnitor @k @(UpAt p (z ** b))) g)
          in Restricted (Induced @(KL (z ** b)) out)

instance
  (PositiveCut (Restricted p), Promonad v, Promonad c, Corepresentable p, SymMonoidal j)
  => Strong RightTensor (Restricted (Induced (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))))
  where
  act @(R z) = firstViaSwap @z

instance
  {-# OVERLAPPABLE #-}
  (NegativeCut (Restricted p), Promonad v, Promonad c, Representable p)
  => Strong RightTensor (Restricted (Coinduced (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))))
  where
  act @(R y) @a @b (Restricted (Coinduced g@Objs)) =
    withOb2 @k @a @y $
      withObRep @p @(KL a) $
        withObRep @p @(KL (a ** y)) $
          let f =
                cutN @(Restricted p) @a @(DnAt p (a ** y)) @y @Unit @b
                  (covar @(Restricted p) @(a ** y))
                  (lmap (leftUnitor @j @(DnAt p a)) (Restricted g))
          in Restricted (Coinduced @(KL (a ** y)) (unRestricted (lmap (leftUnitorInv @j @(DnAt p (a ** y))) f)))

instance
  (NegativeCut (Restricted p), Promonad v, Promonad c, Representable p, SymMonoidal k)
  => Strong Tensor (Restricted (Coinduced (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))))
  where
  act @z @a @b f = dimap (swap @k @z @a) (swap @k @b @z) (act @RightTensor @_ @(R z) f) \\ f

-- | Carry an input on the left through a positive cut.
actFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b {t}. (PositiveAction t p, Ob z) => Induced p a b -> Induced p (z ** a) (z ** b)
actFromCutP (Induced f@Objs) =
  withOb2 @v @z @b $
    withObCorep @p @(z ** b) $
      let g = cutWithP @t @p @b @a @Unit @z @(p %% (z ** b)) (rmap (unitorInv @t @(p %% b)) f) (corepUniv @p @(z ** b))
      in Induced @(z ** b) (rmap (unitor @t @(p %% (z ** b))) g)

instance {-# OVERLAPPABLE #-} (PositiveAction t p) => Strong Tensor (Induced p) where
  act @z = actFromCutP @p @z

-- | Carry an input on the right by exchanging it before and after the cut.
rightFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b {t}
   . (SymMonoidal v, PositiveAction t p, Ob z) => Induced p a b -> Induced p (a ** z) (b ** z)
rightFromCutP f = dimap (swap @v @a @z) (swap @v @z @b) (actFromCutP @p @z f) \\ f

instance {-# OVERLAPPABLE #-} (SymMonoidal v, PositiveAction t (p :: c +-> v)) => Strong RightTensor (Induced p) where
  act @(R z) = rightFromCutP @p @z

-- | Carry an output on the right through a negative cut.
rightFromCutN
  :: forall {c} {v} (p :: c +-> v) y a b {t}. (NegativeAction t p, Ob y) => Coinduced p a b -> Coinduced p (a ** y) (b ** y)
rightFromCutN (Coinduced g@Objs) =
  withOb2 @c @a @y $
    withObRep @p @(a ** y) $
      let f = cutWithN @t @p @a @(p % (a ** y)) @y @Unit @b (repUniv @p @(a ** y)) (lmap (unitor @t @(p % a)) g)
      in Coinduced @(a ** y) (lmap (unitorInv @t @(p % (a ** y))) f)

instance {-# OVERLAPPABLE #-} (NegativeAction t p) => Strong RightTensor (Coinduced p) where
  act @(R y) = rightFromCutN @p @y

-- | Carry an output on the left by exchanging it before and after the cut.
actFromCutN
  :: forall {c} {v} (p :: c +-> v) y a b {t}
   . (SymMonoidal c, NegativeAction t p, Ob y) => Coinduced p a b -> Coinduced p (y ** a) (y ** b)
actFromCutN f = dimap (swap @c @y @a) (swap @c @b @y) (rightFromCutN @p @y f) \\ f

instance {-# OVERLAPPABLE #-} (SymMonoidal c, NegativeAction t (p :: c +-> v)) => Strong Tensor (Coinduced p) where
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
