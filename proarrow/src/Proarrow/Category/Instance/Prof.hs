{-# OPTIONS_GHC -Wno-orphans #-}

-- | The category of __profunctors__ @j '+->' k@ themselves: 'Prof' wraps a natural transformation
-- @p ':~>' q@, making the profunctor kind a category with profunctors as objects. This is one
-- hom-category of the bicategory of profunctors; the full bicategorical structure lives in the
-- @proarrow-equipment@ package.
module Proarrow.Category.Instance.Prof where

import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), dimapDefault, (:~>), type (+->))
import Proarrow.Profunctor.Recursive (Recursive (..))

type Prof :: CAT (j +-> k)
data Prof p q where
  Prof
    :: (Profunctor p, Profunctor q)
    => {unProf :: p :~> q}
    -> Prof p q

-- | The category of profunctors and natural transformations between them.
instance CategoryOf (j +-> k) where
  type (~>) = Prof
  type Ob p = Profunctor p

instance Promonad Prof where
  id = Prof id
  Prof f . Prof g = Prof (f . g)

instance Profunctor Prof where
  dimap = dimapDefault
  r \\ Prof{} = r

-- Give the body both endpoint dictionaries before it inspects the
-- recursive arrow. Share the resulting transformation across calls.
instance Recursive Prof where
  fixP body = result
    where
      result = body (Prof \x -> unProf result x)
