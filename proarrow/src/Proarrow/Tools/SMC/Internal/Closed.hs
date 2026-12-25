{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": functions and traces. It exports everything, also what
-- the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Closed where

import Prelude (($), type (~))

import Proarrow.Category.Instance.Kleisli (KLEISLI (KL))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Closed (RightClosed (..))
import Proarrow.Category.Monoidal.Strength (Costrong, PremonoidalProfunctor, trace)
import Proarrow.Core (CAT, Promonad (..), arr, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Identity (Id)
import Proarrow.Profunctor.Instance.Induced (Induced (..))
import Proarrow.Profunctor.Instance.Restricted (OnV (..), Restricted (..))
import Proarrow.Profunctor.Representable (Representable (..), withObRep)

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

infixl 8 !

-- | Abstract a value pattern in the closed value category of 'runExpr',
-- 'proc' or 'toSMC'. For example, @lam \@(F Bool) (x,)@ captures @x@.
-- Abstraction is pure. '(!)' runs the value endpoint effects of the body
-- after evaluating the function and argument. Use 'thunk' and 'force' for
-- a computation across the shift adjunction.
{-# INLINE lam #-}
lam
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) b d r t body h
   . (RightClosed v, Promonad vv, Representable vv, KnownCtx r, KnownObj a, Match d a t h r, ToExpr body (Next d t) h b)
  => (t -> body) -> Expr d r (a :-> b)
lam k =
  withCtxOb @p @r $
    withSynOb @p @a $
      Sequent (arr (curry @v @(Env r) @(V a) (index (boundExpr @p @d @r @a @b @t @h k))))

-- | Trace a computation in the induced promonad. The body receives the feedback value
-- through a pattern and returns it alongside the result.
{-# INLINE loop #-}
loop
  :: forall {k} {j} {cc :: CAT j} {q :: KLEISLI cc +-> k} {p :: Model cc (Id :: CAT k)} u b d r t cont h result neg
   . ( p ~ OnV q
     , Promonad cc
     , Corepresentable q
     , Costrong M.Tensor (Induced q)
     , M.SymMonoidal k
     , KnownObj u
     , KnownObj b
     , KnownCtx r
     , Match d u t h r
     , ToExpr cont (Next d t) h result
     , AsComputation result neg
     , KL (C neg) ~ q %% (V b M.** V u)
     )
  => (t -> cont)
  -> Monadic @p d r b
loop k =
  withCtxOb @p @r $
    withSynOb @p @u $
      withSynOb @p @b $
        case boundExpr @p @d @r @u @neg (\x -> toComputation @p (k x)) of
          Restricted (OnV f) ->
            M.withOb2 @k @(V b) @(V u) $
              withObCorep @q @(V b) $
                case trace @(Induced q) @(V u) @(Env r) @(V b) (Induced f) of
                  Induced g -> Sequent (Restricted (OnV g))

-- | Function application. A variable both the function and its argument use is copied.
-- Explicit exponentials determine their result syntax. Embedded function objects, such as
-- functions bound after '(-<)', take their result syntax from the surrounding term.
class Apply p f x r | f -> p where
  (!) :: f -> x -> r

type Application (p :: Model @c @v cc vv) a b g h x e =
  ( RightClosed v
  , PremonoidalProfunctor vv
  , KnownObj a
  , KnownObj b
  , Merge g h
  , ToExpr @p x e h a
  )

instance
  (Promonad vv, Representable vv, Application (p :: Model @c @v cc vv) a b g h x e, r ~ Expr d (Union g h) b)
  => Apply p (Expr d (g :: Context (p :: Model @c @v cc vv)) (a :-> b :: SYN (p :: Model @c @v cc vv) P)) x r
  where
  {-# INLINE (!) #-}
  f ! x =
    withSynOb @p @a $
      withSynOb @p @b $
        withObRep @vv @(V b) $
          let eval = tabulate @vv @(V b) (apply @v @(V a) @(vv % V b))
              arg = reindexTerm (toExpr @p @x @e @h @a x) :: Expr d h a
          in Sequent (eval . unSequent (f ** arg))

instance
  ( Application (p :: Model @c @v cc vv) a b g h x e
  , r ~ Expr d (Union g h) b
  , f ~ (V a ~~> V b)
  )
  => Apply p (Expr d (g :: Context (p :: Model @c @v cc vv)) (F f :: SYN (p :: Model @c @v cc vv) P)) x r
  where
  {-# INLINE (!) #-}
  f ! x =
    withSynOb @p @a $
      withSynOb @p @b $
        let arg = reindexTerm (toExpr @p @x @e @h @a x) :: Expr d h a
        in liftExpr @b (apply @v @(V a) @(V b)) (f ** arg)
