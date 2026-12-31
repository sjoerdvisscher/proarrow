{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.Sequent": the additives. It exports everything, also what the
-- public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Additive where

import Data.Kind (Constraint, Type)
import GHC.TypeError (ErrorMessage (..), TypeError)
import GHC.TypeNats (Nat)
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..), copairP)
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), obj, type (~>))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..), pairP)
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

-- | Left injection as a closed morphism.
injectLeft
  :: forall {sc} {p} {s} (a :: Form p s) b d
   . (KnownSide s, HasBinaryCoproducts (Base s), KnownObj a, KnownObj b)
  => Morphism sc d a (a :|| b)
injectLeft = withSynOb @p @a $ withSynOb @p @b $ Sequent (lft @_ @(Interp a) @(Interp b))

-- | Right injection as a closed morphism.
injectRight
  :: forall {sc} {p} {s} (a :: Form p s) b d
   . (KnownSide s, HasBinaryCoproducts (Base s), KnownObj a, KnownObj b)
  => Morphism sc d b (a :|| b)
injectRight = withSynOb @p @a $ withSynOb @p @b $ Sequent (rgt @_ @(Interp a) @(Interp b))

-- | Left projection, obtained by rotating the corresponding injection.
projectLeft
  :: forall {sc} {p} {s} (a :: Form p s) b d
   . (KnownSide s, HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Morphism sc d (a :&& b) a
projectLeft =
  withMirrorSide @p @s $
    withOpSyn @p @(ToOp a) $
      withOpSyn @p @(ToOp b) $
        unopJudgement (reindexTerm (injectLeft @(OpSyn (ToOp a)) @(OpSyn (ToOp b))))

-- | Right projection, obtained by rotating the corresponding injection.
projectRight
  :: forall {sc} {p} {s} (a :: Form p s) b d
   . (KnownSide s, HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Morphism sc d (a :&& b) b
projectRight =
  withMirrorSide @p @s $
    withOpSyn @p @(ToOp a) $
      withOpSyn @p @(ToOp b) $
        unopJudgement (reindexTerm (injectRight @(OpSyn (ToOp a)) @(OpSyn (ToOp b))))

-- | The unique morphism from 'Zero'. In a distributive category its
-- source can also be a tensor containing 'Zero', as in
-- @plug (x ** z) fromZero@. The leftmost 'Zero' determines the path.
{-# INLINE fromZero #-}
fromZero
  :: forall {sc} {p} {s} (b :: Form p s) (a :: Form p s) d
   . (KnownSide s, HasInitialObject (Base s), KnownObj b, Collapse (Locate Zero a) Direct a)
  => Morphism sc d a b
fromZero = withSynOb @p @b $ Sequent (initiate @_ @(Interp b) . collapse @(Locate Zero a) @Direct @a)

-- | The unique morphism to 'Top'. When the opposite category is
-- distributive, the destination can be a tensor containing 'Top'.
{-# INLINE toTop #-}
toTop
  :: forall {sc} {p} {s} (b :: Form p s) (a :: Form p s) d
   . (KnownSide s, HasTerminalObject (Base s), KnownObj b, Collapse (Locate Top a) Opposite a)
  => Morphism sc d b a
toTop = withSynOb @p @b $ Sequent (unOp (collapse @(Locate Top a) @Opposite @a) . terminate @_ @(Interp b))

-- | Select the first component of a product.
{-# INLINE exl #-}
exl
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor p, KnownSide s, HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Expr sc d g (a :&& b) -> Expr sc d g a
exl x = plug x (projectLeft @a @b)

-- | Select the second component of a product.
{-# INLINE exr #-}
exr
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor p, KnownSide s, HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Expr sc d g (a :&& b) -> Expr sc d g b
exr x = plug x (projectRight @a @b)

-- | Use the first component of an incoming product.
{-# INLINE onFst #-}
onFst
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: CoContext p)
   . (Profunctor p, KnownSide s, HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Coexpr sc d g a -> Coexpr sc d g (a :&& b)
onFst k = plug (projectLeft @a @b) k

-- | Use the second component of an incoming product.
{-# INLINE onSnd #-}
onSnd
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: CoContext p)
   . (Profunctor p, KnownSide s, HasBinaryProducts (Base s), KnownObj a, KnownObj b)
  => Coexpr sc d g b -> Coexpr sc d g (a :&& b)
onSnd k = plug (projectRight @a @b) k

-- | Inject a result into the left alternative.
{-# INLINE inl #-}
inl
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor p, KnownSide s, HasBinaryCoproducts (Base s), KnownObj a, KnownObj b)
  => Expr sc d g a -> Expr sc d g (a :|| b)
inl x = plug x (injectLeft @a @b)

-- | Inject a result into the right alternative.
{-# INLINE inr #-}
inr
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: Context p)
   . (Profunctor p, KnownSide s, HasBinaryCoproducts (Base s), KnownObj a, KnownObj b)
  => Expr sc d g b -> Expr sc d g (a :|| b)
inr x = plug x (injectRight @a @b)

-- | Deliver a left alternative to a coexpression expecting a coproduct.
{-# INLINE onLeft #-}
onLeft
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: CoContext p)
   . (Profunctor p, KnownSide s, HasBinaryCoproducts (Base s), KnownObj a, KnownObj b)
  => Coexpr sc d g (a :|| b) -> Coexpr sc d g a
onLeft k = plug (injectLeft @a @b) k

-- | Deliver a right alternative to a coexpression expecting a coproduct.
{-# INLINE onRight #-}
onRight
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p s) b d (g :: CoContext p)
   . (Profunctor p, KnownSide s, HasBinaryCoproducts (Base s), KnownObj a, KnownObj b)
  => Coexpr sc d g (a :|| b) -> Coexpr sc d g b
onRight k = plug (injectRight @a @b) k

-- Search the assembled formula so tuples and already paired terms work alike.
-- When several leaves qualify, follow the leftmost one. Only the tensors
-- on that path need to be collapsed.
type data Path = Here | GoL Path | GoR Path | Missing

type family Find z a where
  Find z z = Here
  Find z (a :** b) = Choose (Find z a) (Find z b)
  Find z a = Missing

type family Choose x y where
  Choose Missing Missing = Missing
  Choose Missing y = GoR y
  Choose x y = GoL x

-- Use the same absorption maps for both sides. In the opposite category
-- the terminal object is initial and the tensor keeps its argument order.
type View :: forall {k}. forall (dir :: Variance) -> k -> Viewed dir k
type family View dir a where
  View Direct a = a
  View Opposite a = OP a

type At dir a = View dir (Interp a)

type Collapse :: forall {p} {s}. Path -> Variance -> Form p s -> Constraint
class Collapse (path :: Path) (dir :: Variance) (a :: Form p s) where
  collapse :: At dir a ~> InitialObject

instance
  (HasInitialObject (Viewed dir (Base s)), At dir a ~ InitialObject)
  => Collapse Here dir (a :: Form p s)
  where
  collapse = id

instance
  ( Distributive (Viewed dir (Base s))
  , Collapse path dir a
  , At dir (a :** b) ~ (At dir a M.** At dir b)
  , Ob (At dir b)
  )
  => Collapse (GoL path) dir ((a :** b) :: Form p s)
  where
  collapse = absorbR @_ @(At dir b) . M.wireRight (collapse @path @dir @a) @(At dir b)

instance
  ( Distributive (Viewed dir (Base s))
  , Collapse path dir b
  , At dir (a :** b) ~ (At dir a M.** At dir b)
  , Ob (At dir a)
  )
  => Collapse (GoR path) dir ((a :** b) :: Form p s)
  where
  collapse = absorbL @_ @(At dir a) . M.wireLeft (collapse @path @dir @b) @(At dir a)

type family RequireComponent (path :: Path) (z :: Form p s) (a :: Form p s) :: Path where
  RequireComponent Missing Zero a = TypeError ('Text "fromZero needs a Zero component, got " ':<>: 'ShowType a)
  RequireComponent Missing Top a = TypeError ('Text "toTop needs a Top component, got " ':<>: 'ShowType a)
  RequireComponent path z a = path

type Locate z a = RequireComponent (Find z a) z a

-- | Map an expression or tuple of expressions to 'Top' using 'toTop'.
{-# INLINE absorb #-}
absorb
  :: forall {sc} {p} {s} (a :: Form p s) t d g
   . (Profunctor p, KnownSide s, HasTerminalObject (Base s), KnownObj a, ToExpr @p t sc d g a)
  => t -> Expr sc d g (Top :: Form p s)
absorb x = plug (assemble @p @P @sc @d x) (toTop @a)

-- | Precompose a coexpression or tuple of coexpressions with 'fromZero'.
{-# INLINE onZero #-}
onZero
  :: forall {sc} {p} {s} (a :: Form p s) t d g
   . (Profunctor p, KnownSide s, HasInitialObject (Base s), KnownObj a, ToCoexpr @p t sc d g a)
  => t -> Coexpr sc d g (Zero :: Form p s)
onZero k = plug (fromZero @a) (assemble @p @N @sc @d k)

-- | Eliminate a 'Zero' result. In a distributive category, pass the other
-- inputs alongside it, e.g. @absurd (x, z, y)@ where @z@ has type 'Zero'.
{-# INLINE absurd #-}
absurd
  :: forall {sc} {p} {s} (b :: Form p s) t a d g
   . ( Profunctor p
     , KnownSide s
     , HasInitialObject (Base s)
     , KnownObj b
     , ToExpr @p t sc d g (a :: Form p s)
     , Collapse (Locate Zero a) Direct a
     )
  => t -> Expr sc d g b
absurd x = plug (assemble @p @P @sc @d x) fromZero

-- | Dual of 'absurd'. Pass a 'Top' destination alone or anywhere in a
-- tuple of destinations when the opposite category is distributive.
{-# INLINE onTop #-}
onTop
  :: forall {sc} {p} {s} (b :: Form p s) t a d g
   . ( Profunctor p
     , KnownSide s
     , HasTerminalObject (Base s)
     , KnownObj b
     , ToCoexpr @p t sc d g (a :: Form p s)
     , Collapse (Locate Top a) Opposite a
     )
  => t -> Coexpr sc d g b
onTop k = plug toTop (assemble @p @N @sc @d k)

-- | A sum written as syntax or embedded by 'F'.
type Sum :: forall {v} {c} {p :: Model c v}. Form p P -> Form p P -> Form p P -> Constraint
class (V s ~ (V a || V b)) => Sum s a b

instance (a ~ x, b ~ y) => Sum (x :|| y) a b
instance (z ~ (x || y), a ~ F x, b ~ F y) => Sum (F z) a b

-- | A product written as syntax or embedded by 'G'.
type Product :: forall {v} {c} {p :: Model c v}. Form p N -> Form p N -> Form p N -> Constraint
class (C s ~ (C a && C b)) => Product s a b

instance (a ~ x, b ~ y) => Product (x :&& y) a b
instance (z ~ (x && y), a ~ G x, b ~ G y) => Product (G z) a b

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

-- | Match a product stack. Each branch names its own destination and
-- can capture other outputs. The dual of 'caseOf' distributes on the
-- right in the opposite category because rotation reverses tensor order.
{-# INLINE coCase #-}
coCase
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p N) b (z :: Form p s) d g r l t f u h i j w
   . ( M.Monoidal c
     , Distributive (OPPOSITE c)
     , HasBinaryProducts c
     , Profunctor p
     , Corepresentable (Arrow p s N)
     , Product w a b
     , KnownObj a
     , KnownObj b
     , Match sc d a t i r
     , ToCoexpr @p f sc (Next d t) i z
     , Match sc d b u j l
     , ToCoexpr @p h sc (Next d u) j z
     , Thin (Union r l) r
     , Thin (Union r l) l
     , Unmerge g (Union r l)
     )
  => Coexpr sc d g w
  -> (t -> f)
  -> (u -> h)
  -> Coexpr sc d (Union g (Union r l)) z
coCase (Sequent x) f h =
  withCtxOb @p @(Union r l) $
    withSynOb @p @a $
      withSynOb @p @b $
        let left = rmap (obj @(C a) M.** thin @p @(Union r l) @r) (boundCoexpr @sc @p @d @r @a @z @t @i f)
            right = rmap (obj @(C b) M.** thin @p @(Union r l) @l) (boundCoexpr @sc @p @d @l @b @z @u @j h)
            dist = unOp (distR @_ @(OP (C a)) @(OP (C b)) @(OP (Env (Union r l))))
            select = rmap dist (pairP left right)
        in Judged (compose select (Stack (rmap (unmerge @p @g @(Union r l)) (M.first @(Env (Union r l)) x))))

-- | 'caseOf' with @RebindableSyntax@.
{-# INLINE ifThenElse #-}
ifThenElse
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p P) b (out :: Form p s) d g r l t f u h i j z
   . (Case p sc d g z a b out r l t f u h i j)
  => Expr sc d g z -> (t -> f) -> (u -> h) -> Expr sc d (Union (Union r l) g) out
ifThenElse = caseOf @a @b @out @d @g @r @l @t @f @u @h @i @j @z
