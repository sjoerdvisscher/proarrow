-- | Restrict a profunctor between two Kleisli categories along their
-- embeddings. The endpoints are now in the base categories. In the
-- collage of 'Restricted p', the two homs are the original base homs.
module Proarrow.Profunctor.Instance.Restricted where

import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..), KleisliForget (..), KleisliFree (..), arr)
import Proarrow.Category.Instance.Prof (Prof (..))
import Proarrow.Category.Monoidal.Strength (Freyd, PremonoidalProfunctor (..))
import Proarrow.Core (CAT, Profunctor (..), Promonad (..), UN, lmap, rmap, type (+->), type (:~>))
import Proarrow.Functor (Functor (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Star (Star, pattern Star)
import Proarrow.Profunctor.Representable (Representable (..), withObRep)
import Proarrow.Promonad (Comonad, Monad)

-- | By co-Yoneda, @KleisliForget v :.: p :.: KleisliFree c@ stores
-- the same information as a single arrow of @p@.
type Restricted :: forall {j} {k} {v :: CAT j} {c :: CAT k}. (KLEISLI c +-> KLEISLI v) -> k +-> j
newtype Restricted p a b = Restricted {unRestricted :: p (KL a) (KL b)}

instance (Promonad v, Promonad c, Profunctor p) => Profunctor (Restricted (p :: KLEISLI c +-> KLEISLI v)) where
  dimap f g (Restricted h) = Restricted (dimap (arr f) (arr g) h)
  r \\ Restricted f = r \\ f

instance (Promonad v, Promonad p) => Promonad (Restricted (p :: CAT (KLEISLI v))) where
  id = Restricted id
  Restricted g . Restricted f = Restricted (g . f)

-- | The input promonad represents the Kleisli arrow obtained by indexing @p@.
instance (Monad v, Promonad c, Representable p) => Representable (Restricted (p :: KLEISLI c +-> KLEISLI v)) where
  type Restricted (p :: KLEISLI c +-> KLEISLI v) % b = v % UN KL (p % KL b)
  index (Restricted f) = case index f of Kleisli g -> index g
  repUniv @b = withObRep @p @(KL b) (Restricted (tabulate @p (Kleisli (repUniv @v @(UN KL (p % KL b))))))

-- | Dually, coindexing uses the output promonad.
instance (Promonad v, Comonad c, Corepresentable p) => Corepresentable (Restricted (p :: KLEISLI c +-> KLEISLI v)) where
  type Restricted (p :: KLEISLI c +-> KLEISLI v) %% a = c %% UN KL (p %% KL a)
  coindex (Restricted f) = case coindex f of Kleisli g -> coindex g
  corepUniv @a = withObCorep @p @(KL a) (Restricted (cotabulate @p (Kleisli (corepUniv @c @(UN KL (p %% KL a))))))

-- | Absorb both Kleisli arrows into the middle profunctor.
fromComposition :: (Profunctor p) => (KleisliForget v :.: p :.: KleisliFree c) :~> Restricted p
fromComposition (KleisliForget l :.: f :.: KleisliFree r) = Restricted (dimap (Kleisli l) (Kleisli r) f)

-- | Choose the representative with identities at both ends.
toComposition :: (Promonad v, Promonad c, Profunctor p) => Restricted p :~> (KleisliForget v :.: p :.: KleisliFree c)
toComposition (Restricted f) = (KleisliForget id :.: f :.: KleisliFree id) \\ f

-- | Left adjoint to 'Restricted' between the two categories of profunctors.
type Extend v c p = KleisliFree v :.: p :.: KleisliForget c

instance (Promonad v, Promonad c) => Functor (Restricted :: (KLEISLI c +-> KLEISLI v) -> k +-> j) where
  map (Prof h) = Prof \(Restricted f) -> Restricted (h f)

instance (Promonad v, Promonad c) => Corepresentable (Star (Restricted :: (KLEISLI c +-> KLEISLI v) -> k +-> j)) where
  type Star (Restricted :: (KLEISLI c +-> KLEISLI v) -> k +-> j) %% p = Extend v c p
  coindex (Star (Prof h)) = Prof \(KleisliFree l :.: f :.: KleisliForget r) -> dimap (Kleisli l) (Kleisli r) (unRestricted (h f))
  corepUniv = Star (Prof \f -> Restricted (KleisliFree id :.: f :.: KleisliForget id) \\ f)

-- | Present both ordinary categories as Kleisli categories of 'Id'.
type Plain :: forall {c} {v}. (c +-> v) -> KLEISLI (Id :: CAT c) +-> KLEISLI (Id :: CAT v)
data Plain p a b where
  Plain :: p a b -> Plain p (KL a) (KL b)

instance (Profunctor p) => Profunctor (Plain p) where
  dimap (Kleisli (Id f)) (Kleisli (Id g)) (Plain h) = Plain (dimap f g h)
  r \\ Plain h = r \\ h
instance (Representable p) => Representable (Plain p) where
  type Plain p % KL b = KL (p % b)
  index (Plain f) = Kleisli (Id (index f))
  repUniv @(KL b) = Plain (repUniv @p @b)
instance (Corepresentable p) => Corepresentable (Plain p) where
  type Plain p %% KL a = KL (p %% a)
  coindex (Plain f) = Kleisli (Id (coindex f))
  corepUniv @(KL a) = Plain (corepUniv @p @a)
instance (PremonoidalProfunctor p) => PremonoidalProfunctor (Plain p) where
  preone = Plain preone
  premon (Plain f) (Plain g) = Plain (premon f g)

plain :: p a b -> Restricted (Plain p) a b
plain f = Restricted (Plain f)

unPlain :: Restricted (Plain p) a b -> p a b
unPlain (Restricted (Plain f)) = f

-- | Ordinary values and Kleisli stacks. This is the model used by @proc@.
type ViaForget :: forall {k}. forall (p :: CAT k) -> KLEISLI p +-> KLEISLI (Id :: CAT k)
data ViaForget p a b where
  MkViaForget :: p a b -> ViaForget p (KL a) (KL b)

pattern ViaForget :: p a b -> Restricted (ViaForget p) a b
pattern ViaForget f = Restricted (MkViaForget f)
{-# COMPLETE ViaForget #-}

instance (Promonad p) => Profunctor (ViaForget p) where
  dimap (Kleisli (Id l)) (Kleisli r) (MkViaForget f) = MkViaForget (r . lmap l f)
  r \\ MkViaForget f = r \\ f
instance (Promonad p) => Corepresentable (ViaForget p) where
  type ViaForget p %% KL a = KL a
  coindex (MkViaForget f) = Kleisli f
  cotabulate (Kleisli f) = MkViaForget f
  corepMap (Kleisli (Id f)) = arr f
instance (Monad p) => Representable (ViaForget p) where
  type ViaForget p % KL b = KL (p % b)
  index (MkViaForget f) = Kleisli (Id (index f))
  repUniv @(KL b) = MkViaForget (repUniv @p @b)
instance (Freyd p) => PremonoidalProfunctor (ViaForget p) where
  preone = MkViaForget preone
  premon (MkViaForget f) (MkViaForget g) = MkViaForget (premon f g)

-- | Kleisli values and ordinary stacks.
type ViaFree :: forall {k}. forall (p :: CAT k) -> KLEISLI (Id :: CAT k) +-> KLEISLI p
data ViaFree p a b where
  MkViaFree :: p a b -> ViaFree p (KL a) (KL b)

pattern ViaFree :: p a b -> Restricted (ViaFree p) a b
pattern ViaFree f = Restricted (MkViaFree f)
{-# COMPLETE ViaFree #-}

instance (Promonad p) => Profunctor (ViaFree p) where
  dimap (Kleisli l) (Kleisli (Id r)) (MkViaFree f) = MkViaFree (rmap r f . l)
  r \\ MkViaFree f = r \\ f
instance (Promonad p) => Representable (ViaFree p) where
  type ViaFree p % KL b = KL b
  index (MkViaFree f) = Kleisli f
  tabulate (Kleisli f) = MkViaFree f
  repMap (Kleisli (Id f)) = arr f
instance (Comonad p) => Corepresentable (ViaFree p) where
  type ViaFree p %% KL a = KL (p %% a)
  coindex (MkViaFree f) = Kleisli (Id (coindex f))
  corepUniv @(KL a) = MkViaFree (corepUniv @p @a)
instance (Freyd p) => PremonoidalProfunctor (ViaFree p) where
  preone = MkViaFree preone
  premon (MkViaFree f) (MkViaFree g) = MkViaFree (premon f g)

instance (Promonad v, Promonad c, PremonoidalProfunctor p) => PremonoidalProfunctor (Restricted (p :: KLEISLI c +-> KLEISLI v)) where
  preone = Restricted preone
  premon (Restricted f) (Restricted g) = Restricted (premon f g)
