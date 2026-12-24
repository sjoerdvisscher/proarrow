{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | The __Kleisli category__ of a 'Promonad' @p@: objects are those of the base category (wrapped
-- in 'KL') and a morphism @'KL' a '~>' 'KL' b@ is an element @p a b@, composed with @p@'s own
-- composition. Terminal\/initial objects, (co)products, monoidal and
-- 'Proarrow.Category.Monoidal.CopyDiscard.CopyDiscard' structure lift from the base category when
-- @p@ cooperates (e.g. is a 'Proarrow.Category.Monoidal.MonoidalProfunctor').
module Proarrow.Category.Instance.Kleisli
  ( KLEISLI (..)
  , Kleisli (..)
  , arr
  , FreydLeft
  , FreydRight
  , KleisliFree (..)
  , KleisliForget (..)
  , LIFTEDF
  , pattern LiftF
  ) where

import Proarrow.Adjunction (Proadjunction)
import Proarrow.Adjunction qualified as Adj
import Proarrow.Category.Enriched.Dagger (DaggerProfunctor (..))
import Proarrow.Category.Enriched.Thin (DecidableProfunctor (..), mapDecision)
import Proarrow.Category.Enriched.Thin qualified as T
import Proarrow.Category.Instance.Product ((:**:) (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Action (MonoidalAction (..))
import Proarrow.Category.Monoidal.Cartesian (Cartesian (..))
import Proarrow.Category.Monoidal.CopyDiscard (CopyDiscard (..))
import Proarrow.Category.Monoidal.Distributive (Distributive (..), DistributiveProfunctor)
import Proarrow.Category.Monoidal.Rev (REV (..), Rev (..))
import Proarrow.Category.Monoidal.Strength (Freyd, PremonoidalProfunctor (..))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core
  ( CAT
  , CategoryOf (..)
  , Profunctor (..)
  , Promonad (..)
  , UN
  , WrappedOb
  , dimapDefault
  , lmap
  , rmap
  , type (+->)
  )
import Proarrow.Core qualified as P
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..), Semicartesian (..))
import Proarrow.Monoid (CocommutativeComonoid, CommutativeMonoid, Comonoid (..), Monoid (..))
import Proarrow.Object (tgt, pattern Obj, type Obj)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Representable (Rep, RepCostar (..), Representable (..), repUniv)
import Proarrow.Promonad (Comonad, Monad)

type data KLEISLI (p :: CAT k) = KL k

-- | The arrows of the promonad @p@, wrapped as a category on the 'KLEISLI'-wrapped kind.
type Kleisli :: CAT (KLEISLI p)
data Kleisli (a :: KLEISLI p) b where
  Kleisli :: {unKleisli :: p a b} -> Kleisli (KL a :: KLEISLI p) (KL b)

instance (Promonad p) => Profunctor (Kleisli :: CAT (KLEISLI p)) where
  dimap = dimapDefault
  r \\ Kleisli p = r \\ p

arr :: (Promonad p) => a ~> b -> Kleisli (KL a :: KLEISLI p) (KL b)
arr f = Kleisli (rmap f id) \\ f

-- | Every promonad makes a category.
instance (Promonad p) => CategoryOf (KLEISLI p) where
  type (~>) = Kleisli
  type Ob a = WrappedOb KL a

instance (Promonad p) => Promonad (Kleisli :: CAT (KLEISLI p)) where
  id = Kleisli id
  Kleisli f . Kleisli g = Kleisli (f . g)

-- | The terminal object lifts to the co-Kleisli category of a 'Comonad': there @p a b@ is
-- @p '%%' a '~>' b@, so @p a (-)@ is representable and preserves limits. A bare 'Promonad' is not
-- enough. At the constant promonad @'Proarrow.Profunctor.Instance.HaskValue.HaskValue' c@ every
-- element of @c@ is an arrow into the terminal object, so uniqueness fails.
instance (HasTerminalObject k, Comonad p) => HasTerminalObject (KLEISLI (p :: k +-> k)) where
  type TerminalObject @(KLEISLI (p :: k +-> k)) = KL (TerminalObject :: k)
  terminate = arr terminate

-- | Dually, the initial object lifts to the Kleisli category of a 'Monad': there @p a b@ is
-- @a '~>' p '%' b@, so the presheaf @p (-) z@ is representable and takes colimits in @k@ to limits.
instance (HasInitialObject k, Monad p) => HasInitialObject (KLEISLI (p :: k +-> k)) where
  type InitialObject @(KLEISLI (p :: k +-> k)) = KL (InitialObject :: k)
  initiate = arr initiate

-- | For a 'Comonad', both arrows transpose to maps out of @p %% a@.
-- Pair them in the base category and transpose back.
instance (HasBinaryProducts k, Comonad p) => HasBinaryProducts (KLEISLI (p :: k +-> k)) where
  type a && b = KL (UN KL a && UN KL b)
  withObProd @(KL a) @(KL b) r = withObProd @k @a @b r
  fst @(KL a) @(KL b) = arr (fst @_ @a @b)
  snd @(KL a) @(KL b) = arr (snd @_ @a @b)
  Kleisli f &&& Kleisli g = Kleisli (cotabulate (coindex f &&& coindex g)) \\ f

-- | Dually, both arrows transpose to maps into @p % c@.
-- Copair them in the base category and transpose back.
instance (HasBinaryCoproducts k, Monad p) => HasBinaryCoproducts (KLEISLI (p :: k +-> k)) where
  type a || b = KL (UN KL a || UN KL b)
  withObCoprod @(KL a) @(KL b) r = withObCoprod @k @a @b r
  lft @(KL a) @(KL b) = arr (lft @_ @a @b)
  rgt @(KL a) @(KL b) = arr (rgt @_ @a @b)
  Kleisli f ||| Kleisli g = Kleisli (tabulate (index f ||| index g)) \\ f

-- | Carry a pure wire to the left of a Kleisli computation.
-- @Act (FreydLeft p) x (KL a) = KL (x ** a)@. Only the base category
-- needs a tensor. The lifted pure map commutes with the computation.
type FreydLeft p = Rep (FreydLeft' p)

data family FreydLeft' (p :: CAT k) :: (k, KLEISLI p) +-> KLEISLI p

instance (Freyd p) => FunctorForRep (FreydLeft' p) where
  type FreydLeft' p @ '(x, KL a) = KL (x ** a)
  fmap (f :**: Kleisli g) = Kleisli (premon (P.arr f) g)

instance (Freyd (p :: CAT k)) => MonoidalAction (FreydLeft p) where
  unitor @(KL a) = arr (leftUnitor @k @a)
  unitorInv @(KL a) = arr (leftUnitorInv @k @a)
  multiplicator @x @y @(KL a) = arr (associator @k @x @y @a)
  multiplicatorInv @x @y @(KL a) = arr (associatorInv @k @x @y @a)

-- | Carry a pure wire to the right of a Kleisli computation.
-- @Act (FreydRight p) (R x) (KL a) = KL (a ** x)@. Acting by @y@
-- and then @x@ appends @y ** x@, so the acting category is 'REV' @k@.
type FreydRight p = Rep (FreydRight' p)

data family FreydRight' (p :: CAT k) :: (REV k, KLEISLI p) +-> KLEISLI p

instance (Freyd p) => FunctorForRep (FreydRight' p) where
  type FreydRight' p @ '(R x, KL a) = KL (a ** x)
  fmap (Rev g :**: Kleisli f) = Kleisli (premon f (P.arr g))

instance (Freyd (p :: CAT k)) => MonoidalAction (FreydRight p) where
  unitor @(KL a) = arr (rightUnitor @k @a)
  unitorInv @(KL a) = arr (rightUnitorInv @k @a)
  multiplicator @(R x) @(R y) @(KL a) = arr (associatorInv @k @a @y @x)
  multiplicatorInv @(R x) @(R y) @(KL a) = arr (associator @k @a @y @x)

instance (Promonad p, MonoidalProfunctor p) => MonoidalProfunctor (Kleisli :: CAT (KLEISLI (p :: k +-> k))) where
  one = Kleisli one
  Kleisli f ** Kleisli g = Kleisli (f ** g)

-- | If the promonad is a monoidal profunctor, then its Kleisli category is a monoidal category.
instance (Promonad p, MonoidalProfunctor p) => Monoidal (KLEISLI (p :: k +-> k)) where
  type Unit @(KLEISLI (p :: k +-> k)) = KL (Unit :: k)
  type a ** b = KL (UN KL a ** UN KL b)
  withOb2 @(KL a) @(KL b) r = withOb2 @k @a @b r
  leftUnitor = arr leftUnitor
  leftUnitorInv = arr leftUnitorInv
  rightUnitor = arr rightUnitor
  rightUnitorInv = arr rightUnitorInv
  associator @(KL a) @(KL b) @(KL c) = arr (associator @k @a @b @c)
  associatorInv @(KL a) @(KL b) @(KL c) = arr (associatorInv @k @a @b @c)

instance (Promonad p, MonoidalProfunctor p, SymMonoidal k) => SymMonoidal (KLEISLI (p :: k +-> k)) where
  swap @(KL a) @(KL b) = arr (swap @k @a @b)

-- The structural maps of a base monoid introduce no Kleisli effects.
instance (Promonad p, MonoidalProfunctor p, Monoid a) => Monoid (KL a :: KLEISLI p) where
  mempty = arr (mempty @a)
  mappend = arr (mappend @a)

instance (Promonad p, MonoidalProfunctor p, CommutativeMonoid a) => CommutativeMonoid (KL a :: KLEISLI p)

instance (Promonad p, MonoidalProfunctor p, CopyDiscard k, Ob (a :: KLEISLI p)) => Comonoid (a :: KLEISLI (p :: k +-> k)) where
  counit = discard
  comult = copy
instance
  (Promonad p, MonoidalProfunctor p, CopyDiscard k, Ob (a :: KLEISLI p))
  => CocommutativeComonoid (a :: KLEISLI (p :: k +-> k))
instance (Promonad p, MonoidalProfunctor p, CopyDiscard k) => CopyDiscard (KLEISLI (p :: k +-> k)) where
  copy = arr copy
  discard = arr discard

instance (Distributive k, Monad p, DistributiveProfunctor p) => Distributive (KLEISLI (p :: k +-> k)) where
  distL @(KL a) @(KL b) @(KL c) = arr (distL @k @a @b @c)
  distR @(KL a) @(KL b) @(KL c) = arr (distR @k @a @b @c)
  absorbL @(KL a) = arr (absorbL @k @a)
  absorbR @(KL a) = arr (absorbR @k @a)

instance (DaggerProfunctor p, Promonad p) => DaggerProfunctor (Kleisli :: CAT (KLEISLI p)) where
  dagger (Kleisli p) = Kleisli (dagger p)

instance (T.ThinProfunctor p, Promonad p) => T.ThinProfunctor (Kleisli :: CAT (KLEISLI p)) where
  type HasArrow (Kleisli :: CAT (KLEISLI p)) (KL a) (KL b) = T.HasArrow p a b
  arr = Kleisli T.arr
  withArr (Kleisli p) r = T.withArr p r

instance (DecidableProfunctor p, Promonad p) => DecidableProfunctor (Kleisli :: CAT (KLEISLI p)) where
  type Holds (Kleisli :: CAT (KLEISLI p)) (KL a) (KL b) = Holds p a b
  decide @(KL a) @(KL b) = mapDecision Kleisli (decide @p @a @b)
  toHolds (Kleisli p) r = toHolds p r

-- | The Kleisli category has the objects of @k@, numbered the same way, so a Kleisli category of a
-- decidable promonad on an enumerable category is itself enumerable, and so can be searched, or
-- closed ("Proarrow.Category.Enriched.Thin.Composition").
instance (T.Indexed k) => T.Indexed (KLEISLI (p :: CAT k)) where
  type Index (a :: KLEISLI p) = T.Index (UN KL a)
  type At (KLEISLI (p :: CAT k)) i = T.FmapWrap KL (T.At k i)

instance (T.Finite k) => T.Finite (KLEISLI (p :: CAT k)) where
  type Objects (KLEISLI (p :: CAT k)) = T.MapWrap KL (T.Objects k)
  finite = T.wrapFinite @KL
  withAtLookup = T.withWrapAtLookup @KL

instance (T.Enumerable k, Promonad p) => T.Enumerable (KLEISLI (p :: CAT k)) where
  withIndex @(KL a) r = T.withIndex @k @a r
  atOb i = case T.atOb @k i of
    T.AtJust -> T.AtJust
    T.AtNothing -> T.AtNothing

-- | The free half of the Kleisli adjunction ('Proadjunction' below), embedding @k@ into the
-- Kleisli category of @p@.
type KleisliFree :: forall (p :: k +-> k) -> k +-> KLEISLI p
data KleisliFree p a b where
  KleisliFree :: p a b -> KleisliFree p (KL a) b

instance (Promonad p) => Profunctor (KleisliFree p) where
  dimap (Kleisli l) r (KleisliFree p) = KleisliFree (rmap r p . l)
  r \\ KleisliFree p = r \\ p

-- Every promonad embeds its base objects into its Kleisli category.
instance (Promonad p) => Representable (KleisliFree p) where
  type KleisliFree p % a = KL a
  index (KleisliFree f) = Kleisli f
  tabulate (Kleisli f) = KleisliFree f
  repMap = arr

-- For a comonad this is also the ordinary co-Kleisli adjunction.
instance (Comonad p) => Corepresentable (KleisliFree p) where
  type KleisliFree p %% a = p %% UN KL a
  coindex (KleisliFree f) = coindex f
  corepUniv @(KL a) = KleisliFree (corepUniv @p @a)

-- | The forgetful half of the Kleisli adjunction, mapping Kleisli objects back to @k@.
type KleisliForget :: forall (p :: k +-> k) -> KLEISLI p +-> k
data KleisliForget p a b where
  KleisliForget :: p a b -> KleisliForget p a (KL b)

instance (Promonad p) => Profunctor (KleisliForget p) where
  dimap l (Kleisli r) (KleisliForget p) = KleisliForget (r . lmap l p)
  r \\ KleisliForget p = r \\ p

instance (Promonad p) => Corepresentable (KleisliForget p) where
  type KleisliForget p %% a = KL a
  coindex (KleisliForget f) = Kleisli f
  cotabulate (Kleisli f) = KleisliForget f
  corepMap = arr

-- For a monad this is also the ordinary Kleisli adjunction.
instance (Monad p) => Representable (KleisliForget p) where
  type KleisliForget p % a = p % UN KL a
  index (KleisliForget f) = index f
  repUniv @(KL a) = KleisliForget (repUniv @p @a)

instance (Promonad p) => Proadjunction (KleisliFree p) (KleisliForget p) where
  unit = KleisliForget id :.: KleisliFree id
  counit (KleisliFree p :.: KleisliForget q) = Kleisli (q . p)

-- | Categories lifted by a representable profunctor: @f % a ~> f % b@ are kleisli categories on promonads induced by @f@.
type LIFTEDF (f :: j +-> k) = KLEISLI (RepCostar f :.: f)

unlift :: (Representable f) => Kleisli (KL a :: LIFTEDF f) (KL b) -> (f % a ~> f % b, Obj a, Obj b)
unlift (Kleisli (RepCostar f :.: g)) = (index g . f, Obj, tgt g)

pattern LiftF
  :: (Representable (f :: j +-> k)) => (Ob (a :: j), Ob b) => (f % a ~> f % b) -> Kleisli (KL a :: LIFTEDF f) (KL b)
pattern LiftF f <- (unlift -> (f, Obj, Obj))
  where
    LiftF f = Kleisli (RepCostar f :.: repUniv)

{-# COMPLETE LiftF #-}

instance (Semicartesian k, Comonad p, MonoidalProfunctor p) => Semicartesian (KLEISLI (p :: k +-> k)) where
  unitToTerm = arr unitToTerm
  termToUnit = arr termToUnit

instance (Cartesian k, Comonad p, MonoidalProfunctor p) => Cartesian (KLEISLI (p :: k +-> k)) where
  productToTensor @(KL a) @(KL b) = arr (productToTensor @k @a @b)
  tensorToProduct @(KL a) @(KL b) = arr (tensorToProduct @k @a @b)

-- At the unit, 'Proarrow.Category.Monoidal.Cut.orderedCut' reduces to premon by unitor coherence.
-- Use the specialised implementation in both directions.
instance (Freyd p) => PremonoidalProfunctor (KleisliForget (p :: CAT k)) where
  preone = KleisliForget preone
  premon (KleisliForget f) (KleisliForget g) = KleisliForget (premon f g)

instance (Freyd p) => PremonoidalProfunctor (KleisliFree (p :: CAT k)) where
  preone = KleisliFree preone
  premon (KleisliFree f) (KleisliFree g) = KleisliFree (premon f g)
