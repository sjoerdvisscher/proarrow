{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": functions and traces. It exports everything, also what
-- the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Closed where

import Prelude (($), type (~))

import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Closed (RightClosed (..))
import Proarrow.Category.Monoidal.Cut (CutDn, CutUp)
import Proarrow.Category.Monoidal.Rev (REV (R), RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..), PremonoidalProfunctor)
import Proarrow.Core (Profunctor, Promonad (..), arr)
import Proarrow.Profunctor.Corepresentable (Corepresentable)
import Proarrow.Profunctor.Instance.Induced (Coinduced, Induced)
import Proarrow.Profunctor.Instance.Restricted (Restricted)
import Proarrow.Profunctor.Representable (Representable (..), withObRep)

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Sequent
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
  :: forall {k} {j} {cc} {vv} {p :: Model @j @k cc vv} u b d r t cont h result neg
   . ( Promonad vv
     , Promonad cc
     , Corepresentable p
     , Costrong RightTensor (Restricted (Induced p))
     , M.Monoidal k
     , KnownObj u
     , KnownObj b
     , KnownCtx r
     , Match d u t h r
     , ToComputation p P (Next d t) cont result (Expr @p (Next d t) h (neg :: SYN p N))
     , C neg ~ CutUp (Restricted p) (V b M.** V u)
     )
  => (t -> cont)
  -> Monadic @p d r b
loop k =
  withCtxOb @p @r $
    withSynOb @p @u $
      withSynOb @p @b $
        M.withOb2 @k @(V b) @(V u) $
          let Command f = boundExpr @p @d @r @u @neg (\x -> toComputation @p @P @(Next d t) (k x))
              body = induceAt @p @(V b M.** V u) f
          in Sequent (uninduceAt (coact @RightTensor @(Restricted (Induced p)) @(R (V u)) @(Env r) @(V b) body))

-- | Trace a command in the coinduced promonad. The pattern binds a
-- feedback output. The body expects that wire to the left of the input
-- and may send results to other outputs in scope. A stack body gets an implicit 'receive'.
{-# INLINE coLoop #-}
coLoop
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} u a d delta t cont h result pos
   . ( Promonad vv
     , Promonad cc
     , Representable p
     , Costrong M.Tensor (Restricted (Coinduced p))
     , M.Monoidal c
     , KnownObj u
     , KnownObj a
     , KnownCtx delta
     , Match d u t h delta
     , ToComputation p N (Next d t) cont result (Coexpr @p (Next d t) h (pos :: SYN p P))
     , V pos ~ CutDn (Restricted p) (C u M.** C a)
     )
  => (t -> cont)
  -> Coexpr @p d delta (Dn a)
coLoop k =
  withCtxOb @p @delta $
    withSynOb @p @u $
      withSynOb @p @a $
        M.withOb2 @c @(C u) @(C a) $
          let Command f = boundCoexpr @p @d @delta @u @pos (\x -> toComputation @p @N @(Next d t) (k x))
              body = coinduceAt @p @(C u M.** C a) f
          in Sequent (uncoinduceAt (coact @M.Tensor @(Restricted (Coinduced p)) @(C u) @(C a) @(Env delta) body))

-- | Function application. A variable both the function and its argument use is copied.
-- Explicit exponentials determine their result syntax. Embedded function objects, such as
-- functions bound after '(-<)', take their result syntax from the surrounding term.
class Apply p f x r | f -> p where
  (!) :: f -> x -> r

type Application (p :: Model @c @v cc vv) a b g h x e =
  ( RightClosed v
  , Promonad vv
  , PremonoidalProfunctor vv
  , KnownObj a
  , KnownObj b
  , Merge g h
  , ToExpr @p x e h a
  )

instance
  (Representable vv, Application (p :: Model @c @v cc vv) a b g h x e, r ~ Expr d (Union g h) b)
  => Apply p (Expr d (g :: Context (p :: Model @c @v cc vv)) (a :-> b :: SYN (p :: Model @c @v cc vv) P)) x r
  where
  {-# INLINE (!) #-}
  f ! x =
    withSynOb @p @a $
      withSynOb @p @b $
        withObRep @vv @(V b) $
          let eval = tabulate @vv @(V b) (apply @v @(V a) @(vv % V b))
              arg = reindexTerm (assemble @_ @P x :: Expr e h a) :: Expr d h a
          in Sequent (eval . unSequent (f ** arg))

instance
  ( Application (p :: Model @c @v cc vv) a b g h x e
  , r ~ Expr d (Union g h) b
  , f ~ (V a ~~> V b)
  , Profunctor p
  )
  => Apply p (Expr d (g :: Context (p :: Model @c @v cc vv)) (F f :: SYN (p :: Model @c @v cc vv) P)) x r
  where
  {-# INLINE (!) #-}
  f ! x =
    withSynOb @p @a $
      withSynOb @p @b $
        let arg = reindexTerm (assemble @_ @P x :: Expr e h a) :: Expr d h a
        in liftExpr @b (apply @v @(V a) @(V b)) (f ** arg)
