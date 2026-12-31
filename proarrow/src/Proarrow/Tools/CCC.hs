{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Cartesian terms, using the syntax and binders of "Proarrow.Tools.Sequent" in 'PROD' @k@.
-- Its tensor is the product of @k@, independently of any monoidal structure on @k@ itself.
-- 'F' embeds a base object, @a ':**' b@ is a product, and @a ':->' b@ is the exponential
-- of 'PROD' @k@. 'toCCC' compiles a function on terms and unwraps the resulting arrow into @k@.
--
-- Each operation asks only for the structure it uses: products for pairing and binding,
-- 'RightClosed' @('PROD' k)@ for 'lam' and '(!)', coproducts for 'inl' and 'inr', and
-- 'Proarrow.Category.Monoidal.Distributive.Distributive' @('PROD' k)@ for 'caseOf'. Copying and
-- discarding are supplied by products. The patterns, contexts and @QualifiedDo@ notation are
-- those of Sequent; see "Proarrow.Tools.Sequent" for their use, including 'recast' across binding depths.
--
-- > import Prelude hiding ((**))
-- > import Proarrow.Tools.CCC (SYN (..), type F, toCCC, (**))
-- >
-- > swapProduct = toCCC @(F a :** F b) @(F b :** F a) (\(a, b) -> (b, a))
module Proarrow.Tools.CCC
  ( -- * Types
    POS
  , SYN (I, (:**), (:->), (:||), Zero)
  , type (:&&)
  , Top
  , type F
  , Interp
  , KnownObj

    -- * Terms

    -- ** Products
  , Term
  , ToExpr
  , toTerm
  , toCCC
  , toCCC1
  , lift
  , liftF
  , (-<)
  , returnA
  , unit
  , (**)
  , recast
  , with
  , exl
  , exr
  , absorb

    -- ** Product exponentials
  , lam
  , Apply (..)

    -- ** Coproducts
  , inl
  , inr
  , caseOf
  , ifThenElse
  , Sum
  , absurd

    -- * Contexts
  , Context
  , KnownCtx
  , Union
  , Merge
  , Thin
  , BindVar

    -- * Do notation
  , (>>=)
  , return
  , fail
  , Bind
  , Match

    -- * Examples
  , injectRight
  , swapProduct
  , applyPair
  , curryPair
  , flipCurried3
  , swapSum
  , caseEither
  ) where

import Proarrow.Category.Monoidal.Cartesian ()
import Proarrow.Category.Monoidal.Closed (RightClosed (..))
import Proarrow.Category.Monoidal.Distributive (Distributive)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts, type (||))
import Proarrow.Core (CategoryOf (..), Is, UN)
import Proarrow.Limit.BinaryProduct (HasProducts, PROD (..), Prod (..), type (&&))
import Proarrow.Tools.Sequent hiding (F, Interp, injectRight, lift, (-<))
import Proarrow.Tools.Sequent qualified as Sqt
import Prelude (uncurry)

-- | A positive expression in the identity model.
type Term sc d g (a :: POS k) = Expr sc d g a

-- | Assemble a value from a term, a constant or a tuple.
toTerm :: forall {sc} {k} t d g (a :: POS k). (ToExpr t sc d g a) => t -> Term sc d g a
toTerm = assemble @_ @P

-- | A base-category object in the Sequent syntax over 'PROD' @k@.
type F :: k -> POS (PROD k)
type F a = Sqt.F (PR a)

-- | The base-category object a cartesian type expression stands for.
type Interp :: POS (PROD k) -> k
type Interp (a :: POS (PROD k)) = UN PR (V a)

-- | Compile a function on terms into an arrow of @k@. The input arrives through a Sequent pattern,
-- a variable, @()@, or a tuple, and the body's operations determine the additional structure needed.
{-# INLINE toCCC #-}
toCCC
  :: forall {k} (a :: POS (PROD k)) b t cont h
   . (HasProducts k, KnownObj a, Root a t h cont, ToExpr cont () (Next 0 t) h b)
  => (forall sc. Scoped sc t -> Scoped sc cont) -> Interp a ~> Interp b
toCCC f = case Sqt.runSqt @a @b @t @h @cont (\ @sc -> f @sc) of Prod g -> g

-- | 'toCCC' with both boundary objects embedded by 'F'. The surrounding morphism type
-- determines the input and output objects, so their type applications can be omitted.
-- Use 'toCCC' when a boundary needs other syntax, such as a product or function type.
{-# INLINE toCCC1 #-}
toCCC1
  :: forall {k} (a :: k) b t cont h
   . (HasProducts k, Ob a, Root (F a) t h cont, ToExpr cont () (Next 0 t) h (F b))
  => (forall sc. Scoped sc t -> Scoped sc cont) -> a ~> b
toCCC1 = toCCC @(F a) @(F b) @t @cont @h

-- | Lift a base-category arrow onto terms. The type expressions can be composite, as in Sequent's
-- 'Proarrow.Tools.Sequent.liftExpr'; use type applications when their interpretations do not determine them.
{-# INLINE lift #-}
lift
  :: forall {sc} {k} (a :: POS (PROD k)) b d g t
   . (CategoryOf k, Is PR (V a), Is PR (V b), ToExpr t sc d g a)
  => Interp a ~> Interp b -> t -> Term sc d g b
lift f = Sqt.liftExpr @b @a @t @d @g @d (Prod f)

-- | Lift a base-category arrow onto a term or tuple of terms, embedding its result by 'F'.
-- The result object is inferred from the arrow. Use 'lift' for composite result syntax.
{-# INLINE liftF #-}
liftF
  :: forall {sc} {k} (a :: POS (PROD k)) b t d g e
   . (CategoryOf k, Is PR (V a), ToExpr t sc e g a)
  => (Interp a ~> b) -> t -> Term sc d g (F b)
liftF f = Sqt.liftExpr @(F b) @a @t @d @g @e (Prod f)

infixr 0 -<

-- | Arrow application, mirroring @f -< x@ in Haskell's arrow notation.
-- This is infix 'liftF': the input may be a term or tuple, and the result is embedded by 'F'.
-- The @Arrows@ extension must be disabled, since it reserves this symbol.
{-# INLINE (-<) #-}
(-<)
  :: forall {sc} {k} (a :: POS (PROD k)) b t d g e
   . (CategoryOf k, Is PR (V a), ToExpr t sc e g a)
  => (Interp a ~> b) -> t -> Term sc d g (F b)
(-<) = liftF @a @b @t @d @g @e

-- | Inject as the right element of a sum.
--
-- >>> import Prelude (Bool (..))
-- >>> injectRight @Bool @Bool True
-- Right True
injectRight
  :: forall {k} (a :: k) b. (HasProducts k, HasBinaryCoproducts k, Ob a, Ob b) => a ~> (b || a)
injectRight = toCCC @(F a) @(F b :|| F a) (\x -> inr x)

-- | Swap a product. Only products are needed.
--
-- >>> import Prelude (Bool (..))
-- >>> swapProduct @Bool @Bool (True, False)
-- (False,True)
swapProduct
  :: forall {k} (a :: k) b. (HasProducts k, Ob a, Ob b) => (a && b) ~> (b && a)
swapProduct = toCCC @(F a :** F b) @(F b :** F a) (\(x, y) -> y ** x)

-- | Apply a function to an argument, both bundled in a product.
--
-- >>> import Prelude (Bool (..), not)
-- >>> applyPair @Bool @Bool (not, True)
-- False
applyPair
  :: forall {k} (a :: k) b
   . (HasProducts k, RightClosed (PROD k), Ob a, Ob b)
  => Interp ((F a :-> F b) :** F a) ~> b
applyPair = toCCC @((F a :-> F b) :** F a) @(F b) (uncurry (!))

-- | Curry a pairing function.
--
-- >>> import Prelude (Bool (..))
-- >>> curryPair @Bool @Bool True False
-- (True,False)
curryPair
  :: forall {k} (a :: k) b
   . (HasProducts k, RightClosed (PROD k), Ob a, Ob b)
  => a ~> Interp (F b :-> (F a :** F b))
curryPair = toCCC @(F a) @(F b :-> (F a :** F b)) (\x -> lam (x,))

-- | Flip the first two arguments of a curried function, supplying its third argument from the
-- second as well. Nested binders and a repeated variable use Sequent's contexts.
--
-- >>> import Prelude (Bool (..))
-- >>> flipCurried3 @Bool @Bool @Bool (\_ a _ -> a) True False
-- True
flipCurried3
  :: forall {k} (a :: k) b c
   . (HasProducts k, RightClosed (PROD k), Ob a, Ob b, Ob c)
  => Interp (F b :-> F a :-> F b :-> F c) ~> Interp (F a :-> F b :-> F c)
flipCurried3 =
  toCCC @(F b :-> F a :-> F b :-> F c) @(F a :-> F b :-> F c)
    (\x -> lam (\y -> lam (\z -> x ! z ! y ! z)))

-- | Swap a sum by case analysis. No exponentials are needed.
--
-- >>> import Prelude (Bool (..), Either (..))
-- >>> swapSum @Bool @Bool (Left True)
-- Right True
-- >>> swapSum @Bool @Bool (Right False)
-- Left False
swapSum
  :: forall {k} (a :: k) b
   . (HasProducts k, Distributive (PROD k), Ob a, Ob b)
  => (a || b) ~> (b || a)
swapSum = toCCC @(F a :|| F b) @(F b :|| F a) (\x -> caseOf x inr inl)

-- | Apply whichever function matches the branch of a sum. The functions are shared with the
-- selected branch through the context.
--
-- >>> import Prelude (Bool (..), Either (..), id, not)
-- >>> caseEither @Bool @Bool @Bool (Left True, (not, id))
-- False
-- >>> caseEither @Bool @Bool @Bool (Right True, (not, id))
-- True
caseEither
  :: forall {k} (a :: k) b c
   . (HasProducts k, RightClosed (PROD k), Distributive (PROD k), Ob a, Ob b, Ob c)
  => Interp ((F a :|| F b) :** ((F a :-> F c) :** (F b :-> F c))) ~> c
caseEither =
  withObExp @(PROD k) @(PR a) @(PR c)
    ( withObExp @(PROD k) @(PR b) @(PR c)
        ( toCCC @((F a :|| F b) :** ((F a :-> F c) :** (F b :-> F c))) @(F c)
            (\(ab, (ac, bc)) -> caseOf ab (\a -> ac ! a) (\b -> bc ! b))
        )
    )
