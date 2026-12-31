{-# LANGUAGE AllowAmbiguousTypes #-}

module Proarrow.Category.Monoidal.Endo where

import Proarrow.Bicategory (Bicategory (..), Comonad (..), Monad (..))
import Proarrow.Bicategory qualified as B
import Proarrow.Bicategory.Kan (LeftKanExtension (..), RightKanExtension (..), LeftKanLift (..), RightKanLift (..), dimapLift, dimapRift, dimapLan, dimapRan)
import Proarrow.Category.Monoidal (Monoidal, Premonoidal (..), MonoidalProfunctor (..))
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), WrappedOb, dimapDefault, obj)
import Proarrow.Monoid (Comonoid (..), Monoid (..))
import Proarrow.Category.Monoidal.Coclosed (LeftCoclosed (..), RightCoclosed (..))
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..))

type data ENDO (kk :: CAT j) (k :: j) = E (kk k k)

type Endo :: forall {kk} {k}. CAT (ENDO kk k)
data Endo p q where
  Endo :: p ~> q -> Endo (E p) (E q)

mkEndo :: (CategoryOf (kk k k)) => (p :: kk k k) ~> q -> Endo (E p) (E q)
mkEndo pq = Endo pq \\ pq

instance (Bicategory kk, Ob0 kk k) => Profunctor (Endo :: CAT (ENDO kk k)) where
  dimap = dimapDefault
  r \\ Endo f = r \\ f
instance (Bicategory kk, Ob0 kk k) => Promonad (Endo :: CAT (ENDO kk k)) where
  id = Endo id
  Endo m . Endo n = Endo (m . n)
instance (Bicategory kk, Ob0 kk k) => CategoryOf (ENDO kk k) where
  type (~>) = Endo
  type Ob p = WrappedOb E p

instance (Bicategory kk, Ob0 kk k, (Ob (I :: kk k k))) => MonoidalProfunctor (Endo :: CAT (ENDO kk k)) where
  one = Endo id
  Endo f ** Endo g = mkEndo (f `o` g)

-- | The monoidal subcategory of a bicategory for a single object.
instance (Bicategory kk, Ob0 kk k, (Ob (I :: kk k k))) => Monoidal (ENDO kk k)

instance (Bicategory kk, Ob0 kk k, (Ob (I :: kk k k))) => Premonoidal (ENDO kk k) where
  type Unit = E I
  type E p ** E q = E (p `O` q)
  withOb2 @(E a) @(E b) r = r \\\ (obj @a `o` obj @b)
  leftUnitor = mkEndo B.leftUnitor
  leftUnitorInv = mkEndo B.leftUnitorInv
  rightUnitor = mkEndo B.rightUnitor
  rightUnitorInv = mkEndo B.rightUnitorInv
  associator @(E p) @(E q) @(E r) = mkEndo (B.associator @kk @p @q @r)
  associatorInv @(E p) @(E q) @(E r) = mkEndo (B.associatorInv @kk @p @q @r)

instance
  (Bicategory kk, Ob0 kk k, Ob (I :: kk k k), forall (f :: kk k k) (g :: kk k k). (Ob f, Ob g) => RightKanExtension f g)
  => RightClosed (ENDO kk k)
  where
  type E f ~~> E g = E (Ran f g)
  withObExp @(E a) @(E b) r = r \\ dimapRan (obj @a) (obj @b)
  curry @(E g) @(E j) (Endo h) = Endo (ranUniv @j @_ @g h) \\ h
  apply @(E j) @(E f) = Endo (ran @j @f)
  (^^^) (Endo f) (Endo g) = Endo (dimapRan g f) \\ f \\ g

instance
  (Bicategory kk, Ob0 kk k, Ob (I :: kk k k), forall (f :: kk k k) (g :: kk k k). (Ob f, Ob g) => LeftKanExtension f g)
  => RightCoclosed (ENDO kk k)
  where
  type E f <~~ E g = E (Lan g f)
  withObCoExp @(E f) @(E g) r = r \\ dimapLan (obj @g) (obj @f)
  coeval @(E g) @(E j) = Endo (lan @j @g)
  coevalUniv @(E j) @(E f) (Endo h) = Endo (lanUniv @j @_ @f h) \\ h

instance
  (Bicategory kk, Ob0 kk k, Ob (I :: kk k k), forall (f :: kk k k) (g :: kk k k). (Ob f, Ob g) => RightKanLift f g)
  => LeftClosed (ENDO kk k)
  where
  type E f ~>> E g = E (Rift f g)
  withObExpL @(E a) @(E b) r = r \\ dimapRift (obj @a) (obj @b)
  curryL @(E g) @(E j) (Endo h) = Endo (riftUniv @j @_ @g h) \\ h
  applyL @(E j) @(E f) = Endo (rift @j @f)

instance
  (Bicategory kk, Ob0 kk k, Ob (I :: kk k k), forall (f :: kk k k) (g :: kk k k). (Ob f, Ob g) => LeftKanLift f g)
  => LeftCoclosed (ENDO kk k)
  where
  type E f <<~ E g = E (Lift g f)
  withObCoExpL @(E f) @(E g) r = r \\ dimapLift (obj @g) (obj @f)
  coevalL @(E g) @(E j) = Endo (lift @j @g)
  coevalUnivL @(E j) @(E f) (Endo h) = Endo (liftUniv @j @_ @f h) \\ h

-- | Monads are monoids in the category of endo-1-cells.
instance (Bicategory kk, Ob (I :: kk a a), Monad m, Ob m, Ob0 kk a) => Monoid (E m :: ENDO kk a) where
  mempty = mkEndo eta
  mappend = mkEndo mu

-- | Comonads are comonoids in the category of endo-1-cells.
instance (Bicategory kk, Ob (I :: kk a a), Comonad c, Ob c, Ob0 kk a) => Comonoid (E c :: ENDO kk a) where
  counit = mkEndo epsilon
  comult = mkEndo delta
