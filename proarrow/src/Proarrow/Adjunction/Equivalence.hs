{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Self-adjoint functors, involutions and adjoint equivalences.
module Proarrow.Adjunction.Equivalence where

import Proarrow.Adjunction.Core (Adjunction)
import Proarrow.Adjunction.Induced (AdjComonad, AdjMonad, counitRep, unitRep)
import Proarrow.Core (CAT, CategoryOf (..), type (+->))
import Proarrow.Optic (PIso, iso)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Identity (Id)
import Proarrow.Profunctor.Representable (CorepStar, RepCostar, Representable (..))
import Prelude (type (~))

class (p % a ~ p %% a, p % (p %% a) ~ p % (p % a), p %% (p % a) ~ p % (p % a)) => SelfAdjointPoint p a
instance (p % a ~ p %% a, p % (p %% a) ~ p % (p % a), p %% (p % a) ~ p % (p % a)) => SelfAdjointPoint p a

-- | Self-adjoint functors
class (forall a. (Ob a) => SelfAdjointPoint p a, Adjunction p) => SelfAdjoint p

instance (forall a. (Ob a) => SelfAdjointPoint p a, Adjunction p) => SelfAdjoint p

-- | Involution functors are self-adjoint functors where the unit and counit form an isomorphism.
class (SelfAdjoint p) => Involution p where
  involuted :: forall a a'. (Ob a, Ob a') => PIso a a' (p % (p % a)) (p % (p % a'))
  involuted = iso (unitRep @p) (counitRep @p)

instance (CategoryOf k) => Involution (Id :: CAT k)

class (p %% a ~ RepCostar p % a, p % (p %% a) ~ p % (RepCostar p % a)) => AmbidextrousEqRep p a
instance (p %% a ~ RepCostar p % a, p % (p %% a) ~ p % (RepCostar p % a)) => AmbidextrousEqRep p a

class (p % a ~ CorepStar p %% a, p %% (p % a) ~ p %% (CorepStar p %% a)) => AmbidextrousEqCorep p a
instance (p % a ~ CorepStar p %% a, p %% (p % a) ~ p %% (CorepStar p %% a)) => AmbidextrousEqCorep p a

class
  ( Adjunction p
  , Representable (RepCostar p)
  , Corepresentable (CorepStar p)
  , forall a. (Ob a) => AmbidextrousEqRep p a
  , forall a. (Ob a) => AmbidextrousEqCorep p a
  ) =>
  Ambidextrous p
instance
  ( Adjunction p
  , Representable (RepCostar p)
  , Corepresentable (CorepStar p)
  , forall a. (Ob a) => AmbidextrousEqRep p a
  , forall a. (Ob a) => AmbidextrousEqCorep p a
  )
  => Ambidextrous p

class (Ambidextrous p) => AdjointEquivalence (p :: j +-> k) where
  unitIso :: (Ob a, Ob a') => PIso a a' (AdjMonad p % a) (AdjMonad p % a')
  unitIso @a @a' = iso (unitRep @p @a) (counitRep @(RepCostar p) @a')
  counitIso :: (Ob a, Ob a') => PIso (AdjComonad p %% a) (AdjComonad p %% a') a a'
  counitIso @a @a' = iso (counitRep @p @a) (unitRep @(CorepStar p) @a')
