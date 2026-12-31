-- | A command with two inputs, viewed as a profunctor into the opposite
-- category. Effects in @p@ can depend on both inputs. For a fixed answer
-- one can also supply a presheaf of commands and take @r = '()@.
--
-- In a category with left and right closure the two transposes give an adjunction
-- when @p@ is representable. In Hask, if @p@ represents @m@, the induced
-- monad sends @a@ to @(a -> m r) -> m r@. For a Kleisli model take
-- @PairingP (KleisliForget p) (KL r)@.
--
-- See Paul Blain Levy, [Adjunction Models for Call-by-Push-Value with Stacks, §5.9](https://pblevy.github.io/papers/ctcs02journal.pdf#page=19).
-- Here the two inputs combine by tensor instead of cartesian product.
module Proarrow.Profunctor.Instance.Pairing where

import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , SymMonoidal (..)
  )
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (Dual), Pole (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), UN, type (+->), type (:~>))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..), withObRep)

-- | In @PairingP p r x (OP y)@ the command receives @x ** y@.
-- Only the category of the inputs needs a tensor.
type PairingP :: forall {j} {k}. (j +-> k) -> j -> OPPOSITE k +-> k
data PairingP p r x y where
  Pairing :: (Ob x, Ob y) => p (x ** y) r -> PairingP p r x (OP y)

instance (Monoidal k, Profunctor p) => Profunctor (PairingP (p :: j +-> k) r) where
  dimap f (Op g) (Pairing h) = Pairing (lmap (f ** g) h) \\ f \\ g
  r \\ Pairing _ = r

-- | A pure pairing into the chosen answer object.
type Pairing r = PairingP (~>) r

-- | Expose the underlying pairing of a dialogue pole.
fromPole :: Pole :~> Pairing (Dual (Unit :: k))
fromPole (Pole f) = Pairing f

-- | Recover the pole. Its representation uses 'Dual' directly, so
-- the dialogue category need not have arbitrary internal homs.
toPole :: Pairing (Dual (Unit :: k)) :~> Pole
toPole (Pairing f) = Pole f

instance (RightClosed k, Representable p, Ob r) => Representable (PairingP (p :: j +-> k) r) where
  type PairingP p r % y = UN OP y ~~> (p % r)
  index @x @y (Pairing f) = curry @k @x @(UN OP y) (index f)
  repUniv @(OP y) = withObRep @p @r (withObExp @k @y @(p % r) (Pairing (tabulate (apply @k @y @(p % r)))))

instance (LeftClosed k, Representable p, Ob r) => Corepresentable (PairingP (p :: j +-> k) r) where
  type PairingP p r %% x = OP (x ~>> (p % r))
  coindex @x @y (Pairing f) = Op (curryL @k @(UN OP y) @x (index f))
  corepUniv @x = withObRep @p @r (withObExpL @k @x @(p % r) (Pairing (tabulate (applyL @k @x @(p % r)))))

-- | Exchange the inputs before running the command.
swapPairing
  :: forall {j} {k} {p :: j +-> k} {r} x y
   . (SymMonoidal k, Profunctor p) => PairingP p r x (OP y) -> PairingP p r y (OP x)
swapPairing (Pairing f) = Pairing (lmap (swap @k @y @x) f)
