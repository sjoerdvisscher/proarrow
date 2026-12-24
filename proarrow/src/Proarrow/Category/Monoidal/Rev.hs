-- | The reversed monoidal category: 'REV' wraps a kind so that @'R' a '**' 'R' b = 'R' (b ** a)@,
-- swapping the tensor's arguments while keeping the same objects and morphisms.
module Proarrow.Category.Monoidal.Rev where

import Proarrow.Category.Instance.Product ((:**:) (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Action (MonoidalAction (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), WrappedOb, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Profunctor.Representable (Rep)

type data REV k = R k

-- | Wraps a profunctor between the 'REV'-wrapped kinds: the same values, but the monoidal
-- structure on 'REV' tensors in reverse order.
type Rev :: j +-> k -> REV j +-> REV k
data Rev p a b where
  Rev :: p a b -> Rev p (R a) (R b)

instance (Profunctor p) => Profunctor (Rev p) where
  dimap (Rev l) (Rev r) (Rev p) = Rev (dimap l r p)
  r \\ Rev p = r \\ p

instance (Promonad p) => Promonad (Rev p) where
  id = Rev id
  Rev f . Rev g = Rev (f . g)

-- | The reverse of the category of @k@, i.e. with the tensor flipped.
instance (CategoryOf k) => CategoryOf (REV k) where
  type (~>) = Rev (~>)
  type Ob a = WrappedOb R a

instance (MonoidalProfunctor p) => MonoidalProfunctor (Rev p) where
  one = Rev one
  Rev f ** Rev g = Rev (g ** f)

-- | The flipped tensor.
instance (Monoidal k) => Monoidal (REV k) where
  type Unit = R Unit
  type R a ** R b = R (b ** a)
  withOb2 @(R a) @(R b) r = withOb2 @k @b @a r
  leftUnitor = Rev rightUnitor
  leftUnitorInv = Rev rightUnitorInv
  rightUnitor = Rev leftUnitor
  rightUnitorInv = Rev leftUnitorInv
  associator @(R a) @(R b) @(R c) = Rev (associatorInv @k @c @b @a)
  associatorInv @(R a) @(R b) @(R c) = Rev (associator @k @c @b @a)

instance (SymMonoidal k) => SymMonoidal (REV k) where
  swap @(R a) @(R b) = Rev (swap @k @b @a)

-- | Tensor on the right, viewed as a left action of the reversed tensor.
-- @Act RightTensor (R x) a = a ** x@. No symmetry is needed.
type RightTensor = Rep RightTensor'

data family RightTensor' :: (REV k, k) +-> k
instance (Monoidal k) => FunctorForRep (RightTensor' :: (REV k, k) +-> k) where
  type RightTensor' @ '(R x, a) = a ** x
  fmap (Rev g :**: f) = f ** g

instance (Monoidal k) => MonoidalAction (RightTensor :: (REV k, k) +-> k) where
  unitor = rightUnitor
  unitorInv = rightUnitorInv
  multiplicator @(R x) @(R y) @a = associatorInv @k @a @y @x
  multiplicatorInv @(R x) @(R y) @a = associator @k @a @y @x
