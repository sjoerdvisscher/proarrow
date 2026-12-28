{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.Sequent": the additives. It exports everything, also what the
-- public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Additive where

import Data.Kind (Constraint, Type)
import GHC.TypeNats (Nat)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Category.Monoidal.Strength (PremonoidalProfunctor (..))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..), copairP)
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (Profunctor (..), Promonad (..), obj)
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..), fst', pairP, snd')
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (($), type (~))

import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Do (mergeInputs)
import Proarrow.Tools.Sequent.Internal.Pattern
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax
import Proarrow.Tools.Sequent.Internal.Term

-- | Share the captured context between alternatives. Pair the results
-- in the category selected by their polarity.
{-# INLINE with #-}
with
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p) h
   . ( Corepresentable (Arrow p P s)
     , HasBinaryProducts (Base s)
     , Thin (Union g h) g
     , Thin (Union g h) h
     )
  => Expr sc d g a -> Expr sc d h b -> Expr sc d (Union g h) (a :&& b)
with = zipJudgement \x y ->
  let l = lmap (thin @p @(Union g h) @g) x
      r = lmap (thin @p @(Union g h) @h) y
  in pairP l r

-- | Choose a stack by coproduct. Only destinations absent from a
-- branch need a monoid. The selected branch supplies the shared outputs.
{-# INLINE copair #-}
copair
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: CoContext p) h
   . ( Representable (Arrow p s N)
     , HasBinaryCoproducts (Base s)
     , Thin (Union g h) g
     , Thin (Union g h) h
     )
  => Coexpr sc d g a -> Coexpr sc d h b -> Coexpr sc d (Union g h) (a :|| b)
copair = zipJudgement \x y ->
  let l = rmap (thin @p @(Union g h) @g) x
      r = rmap (thin @p @(Union g h) @h) y
  in copairP l r

-- | First projection in the selected category.
{-# INLINE exl #-}
exl
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Expr sc d g (a :&& b) -> Expr sc d g a
exl = mapJudgement (rmap (fst' (synOb @p @a) (synOb @p @b)))

-- | Second projection in the selected category.
{-# INLINE exr #-}
exr
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Expr sc d g (a :&& b) -> Expr sc d g b
exr = mapJudgement (rmap (snd' (synOb @p @a) (synOb @p @b)))

-- | Map a result to the terminal object.
{-# INLINE absorb #-}
absorb
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) d (g :: Context p)
   . (Profunctor (Arrow p P s), HasTerminalObject (Base s))
  => Expr sc d g a -> Expr sc d g (Top :: Form p s)
absorb = mapJudgement \x -> rmap terminate x \\ x

-- | Left injection in the selected category.
{-# INLINE inl #-}
inl
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryCoproducts (Base s), KnownObj b)
  => Expr sc d g a -> Expr sc d g (a :|| b)
inl = withSynOb @p @b $ mapJudgement \x -> rmap (lft @_ @_ @(Interp b)) x \\ x

-- | Right injection in the selected category.
{-# INLINE inr #-}
inr
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor (Arrow p P s), HasBinaryCoproducts (Base s), KnownObj a)
  => Expr sc d g b -> Expr sc d g (a :|| b)
inr = withSynOb @p @a $ mapJudgement \x -> rmap (rgt @_ @(Interp a)) x \\ x

-- | A sum written as syntax or embedded by 'F'.
type Sum :: forall {v} {c} {p :: Model c v}. Form p P -> Form p P -> Form p P -> Constraint
class Sum s a b

instance (a ~ x, b ~ y) => Sum (x :|| y) a b
instance (z ~ (x || y), a ~ F x, b ~ F y) => Sum (F z) a b

type Case
  :: forall p
  ->Type
  -> Nat
  -> Context p
  -> Form p P
  -> Form p P
  -> Form p P
  -> forall {s}. Form p s -> Context p -> Context p -> Type -> Type -> Type -> Type -> Context p -> Context p -> Constraint
type Case (p :: Model c v) sc d g z a b (out :: Form p s) r l t f u h i j =
  ( Distributive v
  , Profunctor p
  , Representable (Arrow p P s)
  , Sum z a b
  , V z ~ (V a || V b)
  , KnownObj a
  , KnownObj b
  , Match sc d a t i r
  , ToExpr f sc (Next d t) i out
  , Match sc d b u j l
  , ToExpr h sc (Next d u) j out
  , Thin (Union r l) r
  , Thin (Union r l) l
  , Merge (Union r l) g
  )

-- | Match a value, sharing the captured context between alternatives.
-- Run the scrutinee once before the chosen branch.
{-# INLINE caseOf #-}
caseOf
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p P) b (out :: Form p s) d g r l t f u h i j z
   . (Case p sc d g z a b out r l t f u h i j)
  => Expr sc d g z -> (t -> f) -> (u -> h) -> Expr sc d (Union (Union r l) g) out
caseOf (Sequent x) f h =
  withCtxOb @p @(Union r l) $
    withSynOb @p @a $
      withSynOb @p @b $
        let left = lmap (thin @p @(Union r l) @r M.** obj @(V a)) (boundExpr @sc @p @d @r @a @out @t @i f)
            right = lmap (thin @p @(Union r l) @l M.** obj @(V b)) (boundExpr @sc @p @d @l @b @out @u @j h)
            branches = copairP left right
            select = lmap (distL @v @(Env (Union r l)) @(V a) @(V b)) branches
        in Judged (mergeInputs @p @(Union r l) @g (compose (Value (M.second @(Env (Union r l)) x)) select))

-- | 'caseOf' with @RebindableSyntax@.
{-# INLINE ifThenElse #-}
ifThenElse
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p P) b (out :: Form p s) d g r l t f u h i j z
   . (Case p sc d g z a b out r l t f u h i j)
  => Expr sc d g z -> (t -> f) -> (u -> h) -> Expr sc d (Union (Union r l) g) out
ifThenElse = caseOf @a @b @out @d @g @r @l @t @f @u @h @i @j @z

-- | Eliminate the initial object alongside the remaining inputs.
{-# INLINE absurd #-}
absurd
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) (b :: Form p s) d (g :: Context p) h
   . (M.Monoidal v, PremonoidalProfunctor (Arrow p P s), Distributive (Base s), KnownObj b, Merge g h)
  => Expr sc d g a -> Expr sc d h (Zero :: Form p s) -> Expr sc d (Union g h) b
absurd = withSynOb @p @b $ zipJudgement \x z ->
  rmap (initiate @_ @(Interp b) . absorbL @_ @(Interp a)) (mergeInputs @p @g @h (premon x z)) \\ x
