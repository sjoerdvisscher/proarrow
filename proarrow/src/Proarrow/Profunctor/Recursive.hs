-- | Recursive definitions of profunctor arrows. The body receives the
-- arrow it is defining, so it can call itself on a different input.
module Proarrow.Profunctor.Recursive (Recursive (..)) where

import Data.Function (fix)
import Data.Kind (Constraint)
import Proarrow.Core (CategoryOf (Ob), Profunctor, type (+->))

-- | A fixed point at each pair of objects. For bodies that respect
-- extensional equality the unfolding law is
--
-- @fixP body = body (fixP body)@
--
-- The two sides must agree on every input. An instance may delay
-- inspecting the recursive arrow until it is applied. Termination still
-- depends on the body.
--
-- >>> import Prelude (Int, (==), (*), (-))
-- >>> fixP (\self n -> if n == 0 then 1 else n * self (n - 1)) (5 :: Int)
-- 120
type Recursive :: forall {j} {k}. (j +-> k) -> Constraint
class (Profunctor p) => Recursive p where
  fixP :: (Ob a, Ob b) => (p a b -> p a b) -> p a b

instance Recursive (->) where
  fixP = fix
