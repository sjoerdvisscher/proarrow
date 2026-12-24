-- | @'HaskValue' c@ is the profunctor that ignores its indices and simply holds a Haskell value of type
-- @c@; it is a 'Promonad' and a monoidal profunctor whenever @c@ is a 'Prelude.Monoid'.
module Proarrow.Profunctor.Instance.HaskValue where

import Data.Kind (Type)
import Prelude (Monoid (..), ($))

import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), Tensor)
import Proarrow.Category.Monoidal.Distributive (Cotraversable (..), Traversable (..))
import Proarrow.Category.Monoidal.Rev (REV (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, Strong (..), strongId)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), type (+->))
import Proarrow.Profunctor.Instance.Composition ((:.:) ((:.:)))

-- | The profunctor that ignores its indices and holds a plain Haskell value of type @c@.
type HaskValue :: Type -> j +-> k
data HaskValue c a b where
  HaskValue :: (Ob a, Ob b) => c -> HaskValue c a b

instance (CategoryOf j, CategoryOf k) => Profunctor (HaskValue c :: j +-> k) where
  dimap l r (HaskValue c) = HaskValue c \\ l \\ r
  r \\ HaskValue{} = r

instance (Monoid c, CategoryOf k) => Promonad (HaskValue c :: k +-> k) where
  id = HaskValue mempty

  -- Append in execution order, as in the tensor below.
  HaskValue g . HaskValue f = HaskValue (mappend f g)

instance (Monoid c, Monoidal j, Monoidal k) => MonoidalProfunctor (HaskValue c :: j +-> k) where
  one = HaskValue mempty
  HaskValue @a1 @b1 c1 ** HaskValue @a2 @b2 c2 = withOb2 @k @a1 @a2 $ withOb2 @j @b1 @b2 $ HaskValue (mappend c1 c2)

instance (Monoid c, Monoidal k) => Freyd (HaskValue c :: k +-> k)

instance (Monoidal k) => Strong Tensor (HaskValue c :: k +-> k) where
  act @x @a @b (HaskValue c) = withOb2 @k @x @a $ withOb2 @k @x @b $ HaskValue c

instance (Monoidal k) => Strong RightTensor (HaskValue c :: k +-> k) where
  act @(R x) @a @b (HaskValue c) = withOb2 @k @a @x $ withOb2 @k @b @x $ HaskValue c

instance (Monoidal k) => Traversable (HaskValue c :: k +-> k) where
  traverse (HaskValue c :.: r) = strongId :.: HaskValue c \\ r

instance (Monoidal k) => Cotraversable (HaskValue c :: k +-> k) where
  cotraverse (r :.: HaskValue c) = HaskValue c :.: strongId \\ r
