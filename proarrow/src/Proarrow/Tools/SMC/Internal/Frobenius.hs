{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": index notation for categories whose index types are
-- Frobenius algebras. It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Frobenius where

import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal.Hypergraph (Frobenius, cap)
import Proarrow.Core (Profunctor ((\\)))
import Proarrow.Monoid (Monoid (..))
import Prelude (type (~))

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Do (Bind (..))
import Proarrow.Tools.SMC.Internal.Sequent
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

infixl 7 *^
infixl 7 ^*

-- | An index summed over: the binder's variable is fed by the unit of its type's monoid, which,
-- copied to every use, is the sum over all the values the index can take. The body receives the
-- index through a pattern (see /Patterns/).
{-# INLINE sumOver #-}
sumOver
  :: forall {v} {c} {p :: Model c v} (a :: Form p P) d r (b :: Form p P) t body
   . (Profunctor p, Frobenius (V a), Bind (Expr d '[] a) t body (Expr d r b))
  => (t -> body) -> Expr d r b
sumOver k = (liftExpr mempty () :: Expr d '[] a) >>= k

-- | The Kronecker delta is the cap of the Frobenius algebra.
{-# INLINE delta #-}
delta
  :: forall {v} {c} {p :: Model c v} (a :: Form p P) d g h
   . (Profunctor p, Frobenius (V a), Merge g h)
  => Expr d g a -> Expr d h a -> Expr d (Union g h) (I :: Form (p :: Model c v) P)
delta x y = liftExpr @I (cap @(V a)) (x ** y)

-- | Multiply by a scalar on the left. Both 'I' and @'F' Unit@ denote scalars.
{-# INLINE (*^) #-}
(*^)
  :: forall {v} {c} {p :: Model c v} d g h (a :: Form p P) s t
   . (Profunctor p, Monoidal v, Merge g h, V s ~ Unit, ToExpr t d g s)
  => t -> Expr d h a -> Expr d (Union g h) a
s *^ x = liftExpr (leftUnitor @v @(V a)) (s, x) \\ unSequent x

-- | Multiply by a scalar on the right.
{-# INLINE (^*) #-}
(^*)
  :: forall {v} {c} {p :: Model c v} d g h (a :: Form p P) s t
   . (Profunctor p, Monoidal v, Merge g h, V s ~ Unit, ToExpr t d h s)
  => Expr d g a -> t -> Expr d (Union g h) a
x ^* s = liftExpr (rightUnitor @v @(V a)) (x, s) \\ unSequent x
