{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": the additives. It exports everything, also what the
-- public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Additive where

import Data.Kind (Constraint)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Category.Monoidal.Strength (PremonoidalProfunctor (..), Strong, second')
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (Profunctor (..), Promonad (..), obj)
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (($), type (~))

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Do (Substitute (..), mergeInputs)
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

-- | Share the captured context between alternatives. Pair the results
-- in the category selected by their polarity.
{-# INLINE with #-}
with
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) b d (g :: Context p) h
   . ( Corepresentable (Arrow p P s)
     , HasBinaryProducts (Target v c s)
     , Thin (Union g h) g
     , Thin (Union g h) h
     )
  => Expr d g a -> Expr d h b -> Expr d (Union g h) (a :&& b)
with (Sequent x) (Sequent y) =
  let l = lmap (thin @p @(Union g h) @g) x
      r = lmap (thin @p @(Union g h) @h) y
  in Sequent (cotabulate (coindex l &&& coindex r) \\ l)

-- | First projection in the value category.
{-# INLINE exl #-}
exl
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) b d (g :: Context p)
   . (Profunctor vv, HasBinaryProducts v, KnownObj a, KnownObj b)
  => Expr d g (a :&& b) -> Expr d g a
exl (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (fst @v @(V a) @(V b)) x)

-- | Second projection in the value category.
{-# INLINE exr #-}
exr
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) b d (g :: Context p)
   . (Profunctor vv, HasBinaryProducts v, KnownObj a, KnownObj b)
  => Expr d g (a :&& b) -> Expr d g b
exr (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (snd @v @(V a) @(V b)) x)

-- | Map a value to the terminal object.
{-# INLINE absorb #-}
absorb
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) d (g :: Context p)
   . (Profunctor vv, HasTerminalObject v, KnownObj a)
  => Expr d g a -> Expr d g (Top :: SYN p P)
absorb (Sequent x) = withSynOb @p @a $ Sequent (rmap (terminate @v @(V a)) x)

-- | Left injection in the value category.
{-# INLINE inl #-}
inl
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) b d (g :: Context p)
   . (Profunctor vv, HasBinaryCoproducts v, KnownObj a, KnownObj b)
  => Expr d g a -> Expr d g (a :|| b)
inl (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (lft @v @(V a) @(V b)) x)

-- | Right injection in the value category.
{-# INLINE inr #-}
inr
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) b d (g :: Context p)
   . (Profunctor vv, HasBinaryCoproducts v, KnownObj a, KnownObj b)
  => Expr d g b -> Expr d g (a :|| b)
inr (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (rgt @v @(V a) @(V b)) x)

-- | A sum written as syntax or embedded by 'F'.
type Sum :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv}. SYN p P -> SYN p P -> SYN p P -> Constraint
class Sum s a b

instance {-# INCOHERENT #-} (s ~ (a :|| b)) => Sum s a b
instance (z ~ (x || y), a ~ F x, b ~ F y) => Sum (F z) a b

type Case (p :: Model @c @v cc vv) d g z a b (out :: SYN p s) r l t f u h i j =
  ( Distributive v
  , Strong M.Tensor vv
  , Substitute p s
  , Representable (Arrow p P s)
  , Sum z a b
  , V z ~ (V a || V b)
  , KnownObj a
  , KnownObj b
  , Match d a t i r
  , ToExpr f (Next d t) i out
  , Match d b u j l
  , ToExpr h (Next d u) j out
  , Thin (Union r l) r
  , Thin (Union r l) l
  , Merge (Union r l) g
  )

-- | Match a value, sharing the captured context between alternatives.
-- Run the scrutinee once before the chosen branch.
{-# INLINE caseOf #-}
caseOf
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p P) b (out :: SYN p s) d g r l t f u h i j z
   . (Case p d g z a b out r l t f u h i j)
  => Expr d g z -> (t -> f) -> (u -> h) -> Expr d (Union (Union r l) g) out
caseOf (Sequent x) f h =
  withCtxOb @p @(Union r l) $
    withSynOb @p @a $
      withSynOb @p @b $
        let left = lmap (thin @p @(Union r l) @r M.** obj @(V a)) (boundExpr @p @d @r @a @out @t @i f)
            right = lmap (thin @p @(Union r l) @l M.** obj @(V b)) (boundExpr @p @d @l @b @out @u @j h)
            branches = tabulate (index left ||| index right) \\ left
            select = lmap (distL @v @(Env (Union r l)) @(V a) @(V b)) branches
        in Sequent (mergeInputs @p @(Union r l) @g (substitute @p @s (second' @(Env (Union r l)) x) select))

-- | 'caseOf' with @RebindableSyntax@.
{-# INLINE ifThenElse #-}
ifThenElse
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p P) b (out :: SYN p s) d g r l t f u h i j z
   . (Case p d g z a b out r l t f u h i j)
  => Expr d g z -> (t -> f) -> (u -> h) -> Expr d (Union (Union r l) g) out
ifThenElse = caseOf @a @b @out @d @g @r @l @t @f @u @h @i @j @z

-- | Eliminate the initial object alongside the remaining inputs.
{-# INLINE absurd #-}
absurd
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) (b :: SYN p P) d (g :: Context p) h
   . (PremonoidalProfunctor vv, Distributive v, KnownObj a, KnownObj b, Merge g h)
  => Expr d g a -> Expr d h (Zero :: SYN p P) -> Expr d (Union g h) b
absurd (Sequent x) (Sequent z) =
  withSynOb @p @a $
    withSynOb @p @b $
      Sequent (rmap (initiate @v @(V b) . absorbL @v @(V a)) (mergeInputs @p @g @h (premon x z)))
