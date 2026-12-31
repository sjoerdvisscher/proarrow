-- | The reversed monoidal category: 'REV' wraps a kind so that @'R' a '**' 'R' b = 'R' (b ** a)@,
-- swapping the tensor's arguments while keeping the same objects and morphisms.
module Proarrow.Category.Monoidal.Rev where

import Proarrow.Category.Instance.Product ((:**:) (..))
import Proarrow.Category.Monoidal
  ( CommutativePromonad
  , Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , SymMonoidal (..)
  )
import Proarrow.Category.Monoidal.Action (MonoidalAction (..))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), WrappedOb, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Rep, Representable (..))

type data REV k = R k

-- | Wraps a profunctor between the 'REV'-wrapped kinds: the same values, but the monoidal
-- structure on 'REV' tensors in reverse order.
type Rev :: j +-> k -> REV j +-> REV k
data Rev p a b where
  Rev :: p a b -> Rev p (R a) (R b)

instance (Profunctor p) => Profunctor (Rev p) where
  dimap (Rev l) (Rev r) (Rev p) = Rev (dimap l r p)
  r \\ Rev p = r \\ p

-- Reversing tensor leaves the representing objects unchanged.
instance (Representable p) => Representable (Rev p) where
  type Rev p % R a = R (p % a)
  index (Rev f) = Rev (index f)
  tabulate (Rev f) = Rev (tabulate f)
  repMap (Rev f) = Rev (repMap @p f)
  repUniv = Rev repUniv

instance (Corepresentable p) => Corepresentable (Rev p) where
  type Rev p %% R a = R (p %% a)
  coindex (Rev f) = Rev (coindex f)
  cotabulate (Rev f) = Rev (cotabulate f)
  corepMap (Rev f) = Rev (corepMap @p f)
  corepUniv = Rev corepUniv

instance (Promonad p) => Promonad (Rev p) where
  id = Rev id
  Rev f . Rev g = Rev (f . g)

-- | The reverse of the category of @k@, i.e. with the tensor flipped.
instance (CategoryOf k) => CategoryOf (REV k) where
  type (~>) = Rev (~>)
  type Ob a = WrappedOb R a

instance (CommutativePromonad p) => CommutativePromonad (Rev p)

instance (MonoidalProfunctor p) => MonoidalProfunctor (Rev p) where
  one = Rev one
  Rev f ** Rev g = Rev (g ** f)

-- | The flipped tensor.
instance (Monoidal k) => Monoidal (REV k)

instance (Premonoidal k) => Premonoidal (REV k) where
  wireRight (Rev f) @(R x) = Rev (wireLeft f @x)
  wireLeft (Rev f) @(R x) = Rev (wireRight f @x)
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

instance (HasTerminalObject k) => HasTerminalObject (REV k) where
  type TerminalObject = R TerminalObject
  terminate = Rev terminate

instance (HasInitialObject k) => HasInitialObject (REV k) where
  type InitialObject = R InitialObject
  initiate = Rev initiate

-- Reversing tensor leaves the order of the additive factors unchanged.
instance (HasBinaryProducts k) => HasBinaryProducts (REV k) where
  type R a && R b = R (a && b)
  withObProd @(R a) @(R b) r = withObProd @k @a @b r
  fst @(R a) @(R b) = Rev (fst @k @a @b)
  snd @(R a) @(R b) = Rev (snd @k @a @b)
  Rev f &&& Rev g = Rev (f &&& g)

instance (HasBinaryCoproducts k) => HasBinaryCoproducts (REV k) where
  type R a || R b = R (a || b)
  withObCoprod @(R a) @(R b) r = withObCoprod @k @a @b r
  lft @(R a) @(R b) = Rev (lft @k @a @b)
  rgt @(R a) @(R b) = Rev (rgt @k @a @b)
  Rev f ||| Rev g = Rev (f ||| g)
