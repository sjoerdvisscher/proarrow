{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Adjunctions presented by a representable and corepresentable profunctor.
module Proarrow.Adjunction.Core where

import Proarrow.Category.Enriched.Thin (Thin, ThinProfunctor)
import Proarrow.Core (CategoryOf (..), Promonad (..), type (+->))
import Proarrow.Functor (Functor (..))
import Proarrow.Optic (PIso, re)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), cotabulated)
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Star (Star, pattern Star)
import Proarrow.Profunctor.Representable (Representable (..), tabulated)

-- | Adjunctions as heteromorphisms.
class (Representable p, Corepresentable p) => Adjunction p

instance (Representable p, Corepresentable p) => Adjunction p

-- | The unit of the adjunction, obtained by transposing the identity on the left adjoint.
unitRep :: forall p a. (Adjunction p, Ob a) => a ~> p % (p %% a)
unitRep = index (corepUniv @p @a)

-- | The counit of the adjunction, obtained by transposing the identity on the right adjoint.
counitRep :: forall p a. (Adjunction p, Ob a) => p %% (p % a) ~> a
counitRep = coindex (repUniv @p @a)

-- | One direction of the adjunction isomorphism: transpose an arrow out of the left adjoint,
-- @p '%%' a '~>' b@, to an arrow into the right adjoint, @a '~>' p '%' b@.
leftAdjunct :: forall p a b. (Adjunction p, Ob a) => (p %% a ~> b) -> a ~> p % b
leftAdjunct = index . cotabulate @p

-- | The other direction of the adjunction isomorphism, inverse to 'leftAdjunct'.
rightAdjunct :: forall p a b. (Adjunction p, Ob b) => a ~> p % b -> (p %% a ~> b)
rightAdjunct = coindex . tabulate @p

-- | The isomorphism between @leftAdjunct@ and @rightAdjunct@.
adjuncted
  :: forall p a b a' b'. (Adjunction p, Ob a, Ob b') => PIso (b ~> p % a) (b' ~> p % a') (p %% b ~> a) (p %% b' ~> a')
adjuncted = tabulated @p . re cotabulated

-- | The left adjoint of @((->) a)@ is @(,) a@.
instance Corepresentable (Star ((->) a)) where
  type Star ((->) a) %% b = (a, b)
  cotabulate f = Star \a b -> f (b, a)
  coindex (Star f) (a, b) = f b a
  corepMap = map

-- | The right adjoint of @(,) a@ is @((->) a)@.
instance Representable (Costar ((,) a)) where
  type Costar ((,) a) % b = a -> b
  tabulate f = Costar \(a, b) -> f b a
  index (Costar g) a b = g (b, a)
  repMap = map

type GaloisConnection (p :: j +-> k) = (ThinProfunctor p, Thin j, Thin k, Adjunction p)
