-- | Restrict a profunctor between two Kleisli categories along their
-- embeddings. The endpoints are now in the base categories. In the
-- collage of 'Restricted p', the two homs are the original base homs.
module Proarrow.Profunctor.Instance.Restricted where

import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..), KleisliForget (..), KleisliFree (..), arr)
import Proarrow.Category.Monoidal.Strength (PremonoidalProfunctor (..))
import Proarrow.Core (CAT, Profunctor (..), Promonad (..), UN, type (+->), type (:~>))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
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

-- | Present the input category of @p@ as the Kleisli category of 'Id'.
type Values (p :: c +-> v) = OnV p

type OnV :: forall {v} {c}. (c +-> v) -> c +-> KLEISLI (Id :: CAT v)
data OnV p a b where
  OnV :: p a b -> OnV p (KL a) b
instance (Profunctor (p :: c +-> v)) => Profunctor (OnV p) where
  dimap (Kleisli (Id f)) g (OnV h) = OnV (dimap f g h)
  r \\ OnV h = r \\ h
instance (Representable (p :: c +-> v)) => Representable (OnV p) where
  type OnV p % b = KL (p % b)
  index (OnV f) = Kleisli (Id (index f))
  repUniv = OnV repUniv
instance (Corepresentable (p :: c +-> v)) => Corepresentable (OnV p) where
  type OnV p %% a = p %% UN KL a
  coindex (OnV f) = coindex f
  corepUniv = OnV corepUniv

-- | Dually, present the output category as the Kleisli category of 'Id'.
type Stacks (p :: c +-> v) = OnC p

type OnC :: forall {c} {v}. (c +-> v) -> KLEISLI (Id :: CAT c) +-> v
data OnC p a b where
  OnC :: p a b -> OnC p a (KL b)
instance (Profunctor (p :: c +-> v)) => Profunctor (OnC p) where
  dimap f (Kleisli (Id g)) (OnC h) = OnC (dimap f g h)
  r \\ OnC h = r \\ h
instance (Representable (p :: c +-> v)) => Representable (OnC p) where
  type OnC p % b = p % UN KL b
  index (OnC f) = index f
  repUniv = OnC repUniv
instance (Corepresentable (p :: c +-> v)) => Corepresentable (OnC p) where
  type OnC p %% a = KL (p %% a)
  coindex (OnC f) = Kleisli (Id (coindex f))
  corepUniv = OnC corepUniv

-- | Present two ordinary endpoints using 'Id'.
type Plain p = Values (Stacks p)

pattern Plain :: p a b -> Plain p (KL a) (KL b)
pattern Plain f = OnV (OnC f)
{-# COMPLETE Plain #-}

-- | Embed an ordinary command at two ordinary endpoints.
plain :: p a b -> Restricted (Plain p) a b
plain f = Restricted (Plain f)

-- | Recover the original command on plain objects.
unPlain :: Restricted (Plain p) a b -> p a b
unPlain (Restricted (Plain f)) = f

-- | Ordinary values and Kleisli stacks. This is the model used by @proc@.
type ViaForget p = Values (KleisliForget p)

pattern ViaForget :: p a b -> Restricted (ViaForget p) a b
pattern ViaForget f = Restricted (OnV (KleisliForget f))
{-# COMPLETE ViaForget #-}

-- | Kleisli values and ordinary stacks.
type ViaFree p = Stacks (KleisliFree p)

pattern ViaFree :: p a b -> Restricted (ViaFree p) a b
pattern ViaFree f = Restricted (OnC (KleisliFree f))
{-# COMPLETE ViaFree #-}

-- Adding a hom endpoint leaves the order of effects unchanged.
instance (PremonoidalProfunctor (p :: c +-> v)) => PremonoidalProfunctor (OnV p) where
  preone = OnV preone
  premon (OnV f) (OnV g) = OnV (premon f g)

instance (PremonoidalProfunctor (p :: c +-> v)) => PremonoidalProfunctor (OnC p) where
  preone = OnC preone
  premon (OnC f) (OnC g) = OnC (premon f g)

instance (Promonad v, Promonad c, PremonoidalProfunctor p) => PremonoidalProfunctor (Restricted (p :: KLEISLI c +-> KLEISLI v)) where
  preone = Restricted preone
  premon (Restricted f) (Restricted g) = Restricted (premon f g)
