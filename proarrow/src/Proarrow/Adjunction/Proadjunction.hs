{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Adjunctions in the bicategory of profunctors, their mates and induced (co)monads.
module Proarrow.Adjunction.Proadjunction where

import Data.Kind (Constraint)
import Proarrow.Category.Instance.Opposite (Op (..))
import Proarrow.Category.Instance.Product (Fst, Snd, interchange, interchangeInv, (:**:) (..))
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), lmap, rmap, (//), (:~>), type (+->))
import Proarrow.Functor (Functor (..), FunctorForRep (..))
import Proarrow.Profunctor.Corepresentable (Corep, Corepresentable (..), corepUniv)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Star (Star)
import Proarrow.Profunctor.Representable (CorepStar, Rep, RepCostar, Representable (..), repUniv)
import Proarrow.Promonad (Procomonad (..))
import Proarrow.Tools.Laws (ProLaw (..), ProLaws (..), (=:=))

-- | Adjunctions between two profunctors.
type Proadjunction :: forall {j} {k}. j +-> k -> k +-> j -> Constraint
class (Profunctor p, Profunctor q) => Proadjunction (p :: j +-> k) (q :: k +-> j) where
  unit :: (Ob a) => (q :.: p) a a -- (~>) :~> q :.: p
  counit :: p :.: q :~> (~>)

-- | 'Proadjunction' with the right adjoint first, so that the laws about elements of the left
-- adjoint can be indexed by it.
type LeftProadjoint :: forall {j} {k}. k +-> j -> j +-> k -> Constraint
class (Proadjunction p q) => LeftProadjoint q p

instance (Proadjunction p q) => LeftProadjoint q p

-- | The zigzag law for elements of the right adjoint @q@: going through the 'unit' and back through
-- the 'counit' is the identity.
instance ProLaws (Proadjunction p) where
  proLaws =
    [ ProLaw "zigzag" \ @q @a q _ _ -> case unit @p @q @a of
        uq :.: up -> q =:= rmap (counit (up :.: q)) uq
    ]

-- | The zigzag law for elements of the left adjoint @p@.
instance ProLaws (LeftProadjoint q) where
  proLaws =
    [ ProLaw "zigzag" \ @p @_ @b p _ _ -> case unit @p @q @b of
        uq :.: up -> p =:= lmap (counit (p :.: uq)) up
    ]

unit' :: forall p q. (Proadjunction p q) => (~>) :~> q :.: p
unit' (f :: a ~> b) = rmap f (unit @p @q @a) \\ f

flipMate :: forall p q. (Proadjunction p q) => (~>) :~> p -> q :~> (~>)
flipMate n q = counit (n id :.: q) \\ q

unflipMate :: forall p q. (Proadjunction p q) => q :~> (~>) -> (~>) :~> p
unflipMate n f = case unit' @p @q f of q :.: p -> lmap (n q) p

instance (Representable p) => Proadjunction p (RepCostar p) where
  unit = corepUniv :.: repUniv
  counit (f :.: g) = coindex g . index f

instance (Corepresentable p) => Proadjunction (CorepStar p) p where
  unit = corepUniv :.: repUniv
  counit (f :.: g) = coindex g . index f

instance (FunctorForRep f) => Proadjunction (Rep f) (Corep f) where
  unit = corepUniv :.: repUniv
  counit (f :.: g) = coindex g . index f

instance (Functor f) => Proadjunction (Star f) (Costar f) where
  unit = corepUniv :.: repUniv
  counit (f :.: g) = coindex g . index f

instance (Proadjunction l1 r1, Proadjunction l2 r2) => Proadjunction (l1 :.: l2) (r2 :.: r1) where
  unit :: forall a. (Ob a) => ((r2 :.: r1) :.: (l1 :.: l2)) a a
  unit = case unit @l2 @r2 @a of
    r2 :.: l2 ->
      l2 // case unit @l1 @r1 of
        r1 :.: l1 -> (r2 :.: r1) :.: (l1 :.: l2)
  counit ((l1 :.: l2) :.: (r2 :.: r1)) = counit (rmap (counit (l2 :.: r2)) l1 :.: r1)

-- | Adjunctions pair up over the product category.
instance (Proadjunction p1 q1, Proadjunction p2 q2) => Proadjunction (p1 :**: p2) (q1 :**: q2) where
  unit @a = interchangeInv (unit @p1 @q1 @(Fst @ a) :**: unit @p2 @q2 @(Snd @ a))
  counit pq = case interchange pq of p :**: q -> counit p :**: counit q

instance (CategoryOf k) => Proadjunction (Id :: CAT k) Id where
  unit = Id id :.: Id id
  counit (Id f :.: Id g) = g . f

instance (Proadjunction q p) => Proadjunction (Op p) (Op q) where
  unit = case unit @q @p of q :.: p -> Op p :.: Op q
  counit (Op q :.: Op p) = Op (counit (p :.: q))

instance (Proadjunction p q) => Promonad (q :.: p) where
  id = unit
  (q :.: p) . (q' :.: p') = rmap (counit (p' :.: q)) q' :.: p

instance (Proadjunction p q) => Procomonad (p :.: q) where
  proextract = counit
  produplicate (p :.: q) = p // case unit of q' :.: p' -> (p :.: q') :.: (p' :.: q)
