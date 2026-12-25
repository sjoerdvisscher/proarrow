{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": the additives. It exports everything, also what the
-- public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Additive where

import Data.Kind (Constraint)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Category.Monoidal.Strength (PremonoidalProfunctor (..), Strong, second')
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..), copairP)
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (Profunctor (..), Promonad (..), obj)
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..), pairP)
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
  in Sequent (pairP l r)

-- | Choose a stack by coproduct. Only destinations absent from a
-- branch need a monoid. The selected branch supplies the shared outputs.
{-# INLINE copair #-}
copair
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) b d (g :: CoContext p) h
   . ( Representable (Arrow p s N)
     , HasBinaryCoproducts (Target v c s)
     , Thin (Union g h) g
     , Thin (Union g h) h
     )
  => Coexpr d g a -> Coexpr d h b -> Coexpr d (Union g h) (a :|| b)
copair (Sequent x) (Sequent y) =
  let l = rmap (thin @p @(Union g h) @g) x
      r = rmap (thin @p @(Union g h) @h) y
  in Sequent (copairP l r)

-- | First projection in the selected category.
{-# INLINE exl #-}
exl
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryProducts (Target v c s), KnownObj a, KnownObj b)
  => Expr d g (a :&& b) -> Expr d g a
exl (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (fst @_ @(Interp a) @(Interp b)) x)

-- | Second projection in the selected category.
{-# INLINE exr #-}
exr
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryProducts (Target v c s), KnownObj a, KnownObj b)
  => Expr d g (a :&& b) -> Expr d g b
exr (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (snd @_ @(Interp a) @(Interp b)) x)

-- | Map a result to the terminal object.
{-# INLINE absorb #-}
absorb
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) d (g :: Context p)
   . (Profunctor (Arrow p P s), HasTerminalObject (Target v c s), KnownObj a)
  => Expr d g a -> Expr d g (Top :: SYN p s)
absorb (Sequent x) = withSynOb @p @a $ Sequent (rmap (terminate @_ @(Interp a)) x)

-- | Left injection in the selected category.
{-# INLINE inl #-}
inl
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryCoproducts (Target v c s), KnownObj a, KnownObj b)
  => Expr d g a -> Expr d g (a :|| b)
inl (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (lft @_ @(Interp a) @(Interp b)) x)

-- | Right injection in the selected category.
{-# INLINE inr #-}
inr
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryCoproducts (Target v c s), KnownObj a, KnownObj b)
  => Expr d g b -> Expr d g (a :|| b)
inr (Sequent x) = withSynOb @p @a $ withSynOb @p @b $ Sequent (rmap (rgt @_ @(Interp a) @(Interp b)) x)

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
            branches = copairP left right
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
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p s) (b :: SYN p s) d (g :: Context p) h
   . (M.Monoidal v, PremonoidalProfunctor (Arrow p P s), Distributive (Target v c s), KnownObj a, KnownObj b, Merge g h)
  => Expr d g a -> Expr d h (Zero :: SYN p s) -> Expr d (Union g h) b
absurd (Sequent x) (Sequent z) =
  withSynOb @p @a $
    withSynOb @p @b $
      Sequent (rmap (initiate @_ @(Interp b) . absorbL @_ @(Interp a)) (mergeInputs @p @g @h (premon x z)))
