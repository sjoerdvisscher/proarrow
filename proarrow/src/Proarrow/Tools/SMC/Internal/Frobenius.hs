{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": index notation for categories whose index types are
-- Frobenius algebras. It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Frobenius where

import Proarrow.Category.Monoidal (Monoidal (..), rightUnitorInvWith)
import Proarrow.Category.Monoidal.Hypergraph (Frobenius, cap)
import Proarrow.Category.Monoidal.Strength (PremonoidalProfunctor)
import Proarrow.Core (Profunctor, lmap)
import Proarrow.Monoid (Monoid (..))
import Prelude (type (~))

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

infixl 7 *^
infixl 7 ^*

-- | An index summed over: the binder's variable is fed by the unit of its type's monoid, which,
-- copied to every use, is the sum over all the values the index can take. The body receives the
-- index through a pattern (see /Patterns/).
{-# INLINE sumOver #-}
sumOver
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) d r b t body h
   . (Profunctor vv, Frobenius (V a), KnownCtx r, KnownObj a, Match d a t h r, ToExpr body (Next d t) h b)
  => (t -> body) -> Expr d r (b :: SYN (p :: Model @c @v cc vv) P)
sumOver k =
  withCtxOb @p @r
    ( withSynOb @p @a
        (Sequent (lmap (rightUnitorInvWith @(Env r) (mempty @(V a))) (boundExpr @p @d @r @a @b k)))
    )

-- | The Kronecker delta is the cap of the Frobenius algebra.
{-# INLINE delta #-}
delta
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) d g h
   . (PremonoidalProfunctor vv, Frobenius (V a), Merge g h)
  => Expr d g a -> Expr d h a -> Expr d (Union g h) (I :: SYN (p :: Model @c @v cc vv) P)
delta x y = liftExpr @I (cap @(V a)) (x ** y)

-- | Multiply by a scalar on the left. Both 'I' and @'F' Unit@ denote scalars.
{-# INLINE (*^) #-}
(*^)
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} d g h (a :: SYN p P) s t
   . (PremonoidalProfunctor vv, Monoidal v, KnownObj a, Merge g h, V s ~ Unit, ToExpr t d g s)
  => t -> Expr d h a -> Expr d (Union g h) a
s *^ x = withSynOb @p @a (liftExpr @a (leftUnitor @v @(V a)) (s, x))

-- | Multiply by a scalar on the right.
{-# INLINE (^*) #-}
(^*)
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} d g h (a :: SYN p P) s t
   . (PremonoidalProfunctor vv, Monoidal v, KnownObj a, Merge g h, V s ~ Unit, ToExpr t d h s)
  => Expr d g a -> t -> Expr d (Union g h) a
x ^* s = withSynOb @p @a (liftExpr @a (rightUnitor @v @(V a)) (x, s))
