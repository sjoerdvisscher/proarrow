{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.Sequent": functions and traces. It exports everything, also what
-- the public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Closed where

import Prelude (($), type (~))

import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Closed (RightClosed (..))
import Proarrow.Category.Monoidal.Rev (REV (R), RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..))
import Proarrow.Core (Profunctor, Promonad (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Representable (Representable (..))

import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Pattern
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax
import Proarrow.Tools.Sequent.Internal.Term

infixl 8 !

-- | Abstract a value pattern in a right closed value category.
-- For example, @lam \@(F Bool) (x,)@ captures @x@.
{-# INLINE lam #-}
lam
  :: forall {sc} {v} {c} {p :: Model c v} (a :: Form p P) b d r t body h
   . (RightClosed v, KnownCtx r, KnownObj a, Match sc d a t h r, ToExpr body sc (Next d t) h b)
  => (t -> body) -> Expr sc d r (a :-> b)
lam k =
  withCtxOb @p @r $
    withSynOb @p @a $
      Sequent (curry @v @(Env r) @(V a) (lower (boundExpr @sc @p @d @r @a @b @t @h k)))

-- | Trace a computation in the induced promonad. The body receives the feedback value
-- through a pattern and returns it alongside the result.
{-# INLINE loop #-}
loop
  :: forall {sc} {v} {c} {p :: Model c v} u b d r t cont h result neg
   . ( Corepresentable p
     , Costrong RightTensor (Induced p)
     , M.Monoidal v
     , KnownObj u
     , KnownObj b
     , KnownCtx r
     , Match sc d u t h r
     , ToComputation p P sc (Next d t) cont result (Expr @p sc (Next d t) h (neg :: Form p N))
     , C neg ~ p %% (V b M.** V u)
     )
  => (t -> cont)
  -> Monadic @p sc d r b
loop k =
  withCtxOb @p @r $
    withSynOb @p @u $
      withSynOb @p @b $
        M.withOb2 @v @(V b) @(V u) $
          let Command f = boundExpr @sc @p @d @r @u @neg (\x -> toComputation @sc @p @P @(Next d t) (k x))
              body = Induced @(V b M.** V u) f
          in Sequent (unInduced (coact @RightTensor @(Induced p) @(R (V u)) @(Env r) @(V b) body))

-- | Trace a command in the coinduced promonad. The pattern binds a
-- feedback output. The body expects that wire to the left of the input
-- and may send results to other outputs in scope. A stack body gets an implicit 'receive'.
{-# INLINE coLoop #-}
coLoop
  :: forall {sc} {v} {c} {p :: Model c v} u a d delta t cont h result pos
   . ( Representable p
     , Costrong M.Tensor (Coinduced p)
     , M.Monoidal c
     , KnownObj u
     , KnownObj a
     , KnownCtx delta
     , Match sc d u t h delta
     , ToComputation p N sc (Next d t) cont result (Coexpr @p sc (Next d t) h (pos :: Form p P))
     , V pos ~ p % (C u M.** C a)
     )
  => (t -> cont)
  -> Coexpr @p sc d delta (Dn a)
coLoop k =
  withCtxOb @p @delta $
    withSynOb @p @u $
      withSynOb @p @a $
        M.withOb2 @c @(C u) @(C a) $
          let Command f = boundCoexpr @sc @p @d @delta @u @pos (\x -> toComputation @sc @p @N @(Next d t) (k x))
              body = Coinduced @(C u M.** C a) f
          in Sequent (unCoinduced (coact @M.Tensor @(Coinduced p) @(C u) @(C a) @(Env delta) body))

-- | Function application. A variable both the function and its argument use is copied.
-- Explicit exponentials determine their result syntax. Embedded function objects, such as
-- functions bound after '(-<)', take their result syntax from the surrounding term.
class Apply p f x r | f -> p where
  (!) :: f -> x -> r

type Application sc (p :: Model c v) (a :: Form p P) (b :: Form p P) g h x e =
  ( RightClosed v
  , KnownObj a
  , KnownObj b
  , Merge g h
  , ToExpr @p x sc e h a
  )

instance
  (Application sc (p :: Model c v) a b g h x e, r ~ Expr sc d (Union g h) b)
  => Apply p (Expr sc d (g :: Context (p :: Model c v)) (a :-> b :: Form (p :: Model c v) P)) x r
  where
  {-# INLINE (!) #-}
  f ! x =
    withSynOb @p @a $
      withSynOb @p @b $
        let eval = apply @v @(V a) @(V b)
            arg = reindexTerm (assemble @_ @P @sc x :: Expr sc e h a) :: Expr sc d h a
        in Sequent (eval . unSequent (f ** arg))

instance
  ( Application sc (p :: Model c v) a b g h x e
  , r ~ Expr sc d (Union g h) b
  , f ~ (V a ~~> V b)
  , Profunctor p
  )
  => Apply p (Expr sc d (g :: Context (p :: Model c v)) (F f :: Form (p :: Model c v) P)) x r
  where
  {-# INLINE (!) #-}
  f ! x =
    withSynOb @p @a $
      withSynOb @p @b $
        let arg = reindexTerm (assemble @_ @P @sc x :: Expr sc e h a) :: Expr sc d h a
        in liftExpr @b (apply @v @(V a) @(V b)) (f ** arg)
