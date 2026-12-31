{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilyDependencies #-}

-- | Internal module of "Proarrow.Tools.Sequent": the type expressions of terms, and how they stand for
-- objects. It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Syntax (module Proarrow.Tools.Sequent.Internal.Syntax, module Proarrow.Tools.Sequent.Internal.Model) where

import Data.Kind (Constraint, Type)
import Proarrow.Adjunction (AdjointEquivalence)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Premonoidal (..))
import Proarrow.Category.Monoidal.Chirality (Chirality (Negation))
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..))
import Proarrow.Category.Monoidal.Coclosed ()
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.Rev (REV (R))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CAT, CategoryOf (..), Is, UN, obj)
import Proarrow.Object (Obj)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Identity (Id)
import Proarrow.Profunctor.Representable (Representable (..), withObRep)
import Proarrow.Tools.Sequent.Internal.Model
import Prelude (type (~))

-- | The direction of arrows at either endpoint, independent of polarity.
type data Variance = Direct | Opposite

type Viewed :: Variance -> Type -> Type
type family Viewed dir k where
  Viewed Direct k = k
  Viewed Opposite k = OPPOSITE k

infixl 7 :**
infixl 6 :&&
infixl 6 :||
infixr 5 :->, :->>
infixl 5 :<-, :<<-

-- | Rotate a side with its model, reversing arrows and tensor order.
type Mirror :: forall {p} {u}. SIDE p u -> SIDE (OpModel p) (REV (OPPOSITE u))
type family Mirror s = t | t -> s where
  Mirror P = N
  Mirror N = P

-- | A formula as it appears at a sequent port. Opposite subformulas
-- stay inside a formula until 'FromOp' brings them back to this endpoint.
type Form p s = SYN Direct p s

-- | A formula on one side of the collage. Atoms are plain objects of
-- that side. Shifts and logical negation both change sides.
type SYN :: forall {u}. Variance -> forall p -> SIDE p u -> Type
type data SYN dir p s where
  Atom :: k -> Form p (s :: SIDE p k)
  -- | Shift a value into the computation category.
  Up :: SYN dir p P -> SYN dir p N
  -- | Suspend a computation as a value.
  Dn :: SYN dir p N -> SYN dir p P
  I :: SYN dir p s
  (:**) :: SYN dir p s -> SYN dir p s -> SYN dir p s
  Zero :: SYN dir p s
  (:||) :: SYN dir p s -> SYN dir p s -> SYN dir p s
  -- | View an object in the opposite category of its current endpoint.
  ToOp :: SYN Direct p s -> SYN Opposite p s
  -- | Return from the opposite category without exchanging endpoints.
  FromOp :: SYN Opposite p s -> SYN Direct p s
  (:->>) :: SYN dir p s -> SYN dir p s -> SYN dir p s
  (:->) :: SYN dir p s -> SYN dir p s -> SYN dir p s
  -- | Negate a positive formula.
  Neg :: Form p P -> SYN Opposite p N
  -- | Negate a negative formula.
  CoNeg :: SYN Opposite p N -> Form p P

-- | Right coclosure is right closure in the opposite category.
type (:<-) :: Form p s -> Form p s -> Form p s
type a :<- b = FromOp (ToOp b :-> ToOp a)

-- | Left coclosure is left closure in the opposite category.
type (:<<-) :: Form p s -> Form p s -> Form p s
type a :<<- b = FromOp (ToOp b :->> ToOp a)

-- | The initial object in the opposite category.
type Top :: Form p s
type Top @p @s = FromOp Zero

-- | A coproduct in the opposite category, with the same branch order.
type (:&&) :: Form p s -> Form p s -> Form p s
type a :&& b = FromOp (ToOp a :|| ToOp b)

-- | Embed an object of the value category.
type F :: forall {v} {c} {p :: Model c v}. v -> Form p P
type F a = Atom a

-- | Embed an object of the computation category.
type G :: forall {v} {c} {p :: Model c v}. c -> Form p N
type G b = Atom b

-- | A suspended computation returning a value of formula @a@.
-- For an arbitrary negative result @b@, use @Dn b@.
type Thunk :: Form p P -> Form p P
type Thunk a = Dn (Up a)

-- | A computation returning a suspension of @b@. Dual to 'Thunk'.
type CoThunk :: Form p N -> Form p N
type CoThunk b = Up (Dn b)

-- | Logical negation viewed at a computation port.
type Consumer :: Form p P -> Form p N
type Consumer a = FromOp (Neg a)

-- | Logical negation of a computation port.
type Covalue :: Form p N -> Form p P
type Covalue b = CoNeg (ToOp b)

-- | A suspended computation consuming a value of formula @a@.
-- Use @force@ to resume the consumer before supplying its input.
type Receiver :: Form p P -> Form p P
type Receiver a = Dn (Consumer a)

-- | Exchange direct and opposite variance without changing polarity.
type Flip :: Variance -> Variance
type family Flip dir where
  Flip Direct = Opposite
  Flip Opposite = Direct

-- | Reverse variance and tensor order when rotating into the opposite model.
type OpSyn
  :: forall {k} {p} {s :: SIDE p k} {dir}
   . SYN dir p s -> SYN (Flip dir) (OpModel p) (Mirror s)
type family OpSyn a where
  OpSyn (Atom a) = ToOp (Atom (Rot a))
  OpSyn (Up a) = Dn (OpSyn a)
  OpSyn (Dn b) = Up (OpSyn b)
  OpSyn (Neg a) = CoNeg (OpSyn a)
  OpSyn (CoNeg b) = Neg (OpSyn b)
  OpSyn (ToOp a) = FromOp (OpSyn a)
  OpSyn (FromOp a) = ToOp (OpSyn a)
  OpSyn I = I
  OpSyn (a :** b) = OpSyn b :** OpSyn a
  OpSyn Zero = Zero
  OpSyn (a :|| b) = OpSyn a :|| OpSyn b
  OpSyn (a :-> b) = OpSyn a :->> OpSyn b
  OpSyn (a :->> b) = OpSyn a :-> OpSyn b

-- | Interpret a positive formula in the value base.
type V :: forall {v} {c} (p :: Model c v). Form p P -> v
type V @(p :: Model c v) a = Eval v a

-- | Interpret a negative formula in the target category.
type C :: forall {v} {c} (p :: Model c v). Form p N -> c
type C @(p :: Model c v) b = Eval c b

-- | Interpret a formula at the endpoint selected by its polarity and variance.
type Interp
  :: forall {v} {c} {k} (p :: Model c v) {s :: SIDE p k} {dir}
   . SYN dir p s -> Viewed dir k
type Interp @p (a :: SYN dir p (s :: SIDE p k)) = Eval @p (Viewed dir k) a

-- Pass the selected category explicitly so GHC can infer the result kind
-- from it, even when the formula itself is still unknown.
type Eval
  :: forall {v} {c} {k} (p :: Model c v) {s :: SIDE p k} {dir}. forall j -> SYN dir p s -> j
type family Eval q a where
  Eval q (Atom x) = x
  Eval @p q (Dn b :: Form p P) = p % C b
  Eval @p q (Up a :: Form p N) = p %% V a
  Eval @p (OPPOSITE k) (Dn b :: SYN Opposite p P) = OP (p % UN OP (Interp b))
  Eval @p (OPPOSITE k) (Up a :: SYN Opposite p N) = OP (p %% UN OP (Interp a))
  Eval q I = Unit
  Eval q (a :** b) = Eval q a ** Eval q b
  Eval q (a :-> b) = Eval q a ~~> Eval q b
  Eval q (a :->> b) = Eval q a ~>> Eval q b
  Eval q Zero = InitialObject
  Eval q (a :|| b) = Eval q a || Eval q b
  Eval (OPPOSITE k) (ToOp a) = OP (Interp a)
  Eval q (FromOp a) = UN OP (Interp a)
  Eval @p q (CoNeg b) = Negation p % Interp b
  -- Expose the opposite wrapper even when the corepresenting object is abstract.
  Eval @p (OPPOSITE k) (Neg a) = OP (UN OP (Negation p %% V a))

-- | Specialise the two sides to a category and its opposite.
type DialogueForm k s = Form (Pole @k) s

-- | Positive Sequent formulas.
type POS k = Form (Id :: CAT k) P

-- | Negative Sequent formulas.
type NEG k = Form (Id :: CAT k) N

-- An opposite formula already denotes an OP object. Rotation only adds
-- the tensor reversal. Keep the OP evidence even for abstract subformulas
-- so that FromOp can recover the original object.
type Rotation :: SYN dir p s -> Constraint
type family Rotation a where
  Rotation (a :: Form p s) = (Interp (OpSyn a) ~ OP (Rot (Interp a)))
  Rotation (a :: SYN Opposite p s) = (Interp (OpSyn a) ~ R (Interp a), Is OP (Interp a))

-- Quantified constraints need a class at their head. This wrapper
-- lets KnownVariance carry the rotation rules for composite formulas.
class (Rotation a) => Rotates (a :: SYN dir p s)
instance (Rotation a) => Rotates a

-- | A formula denotes an object and its interpretation commutes with
-- rotation. For a direct formula @a@ this gives
-- @Interp (OpSyn (ToOp a)) ~ Rot (Interp a)@. Use 'withOpSyn' when
-- the rotated formula itself needs a 'KnownObj' instance.
type KnownObj
  :: forall {v} {c} {k} (p :: Model c v) {s :: SIDE p k} {dir}
   . SYN dir p s -> Constraint
class
  (CategoryOf k, Rotates a) =>
  KnownObj @(p :: Model c v) (a :: SYN dir p (s :: SIDE p k))
  where
  -- | Recover object evidence for the rotated formula, including abstract subformulas.
  withOpSyn :: ((KnownObj (OpSyn a)) => r) -> r

  withSynOb :: ((CategoryOf (Viewed dir k), Ob (Interp a)) => r) -> r

instance (CategoryOf k, Ob (a :: k)) => KnownObj @p (Atom a :: Form p (s :: SIDE p k)) where
  withOpSyn r = r
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance
  (Corepresentable (p :: Model c v), KnownVariance dir, KnownObj a)
  => KnownObj @p (Up a :: SYN dir p N)
  where
  withOpSyn r = withOpSyn @p @a (varianceCase @dir r r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (varianceCase @dir (withObCorep @p @(Interp a) r) (withObCorep @p @(UN OP (Interp a)) r))

instance
  (Representable (p :: Model c v), KnownVariance dir, KnownObj b)
  => KnownObj @p (Dn b :: SYN dir p P)
  where
  withOpSyn r = withOpSyn @p @b (varianceCase @dir r r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @b (varianceCase @dir (withObRep @p @(Interp b) r) (withObRep @p @(UN OP (Interp b)) r))

instance (CategoryOf c, AdjointEquivalence (Negation p), KnownObj a) => KnownObj @(p :: Model c v) (Neg a) where
  withOpSyn r = withOpSyn @p @a r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withObCorep @(Negation p) @(V a) r)

instance (CategoryOf v, AdjointEquivalence (Negation p), KnownObj b) => KnownObj @(p :: Model c v) (CoNeg b) where
  withOpSyn r = withOpSyn @p @b r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @b (withObRep @(Negation p) @(Interp b) r)

instance (KnownObj a) => KnownObj @p (ToOp a :: SYN Opposite p s) where
  withOpSyn r = withOpSyn @p @a r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a r

instance (KnownObj a) => KnownObj @p (FromOp a :: Form p s) where
  withOpSyn r = withOpSyn @p @a r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a r

instance
  (KnownVariance dir, CategoryOf k, Ob (Unit :: k), Ob (Unit :: Viewed dir k))
  => KnownObj @p (I :: SYN dir p (s :: SIDE p k))
  where
  withOpSyn r = varianceCase @dir r r
  {-# INLINE withSynOb #-}
  withSynOb r = varianceCase @dir r r

instance
  (KnownVariance dir, Premonoidal k, Premonoidal (Viewed dir k), KnownObj a, KnownObj b)
  => KnownObj @p (a :** b :: SYN dir p (s :: SIDE p k))
  where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b (varianceCase @dir r r))
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withOb2 @_ @(Interp a) @(Interp b) r))

-- Each rule follows by reduction at Direct and Opposite. Quantifying
-- here lets KnownObj instances use the rules at abstract variance
-- when checking their superclasses, before they can call varianceCase.
type KnownVariance :: Variance -> Constraint
class
  ( forall c v (p :: Model c v) (a :: SYN dir p P). (Rotates a) => Rotates (Up a)
  , forall c v (p :: Model c v) (b :: SYN dir p N). (Rotates b) => Rotates (Dn b)
  , forall c v u (p :: Model c v) (s :: SIDE p u). Rotates (I :: SYN dir p s)
  , forall c v u (p :: Model c v) (s :: SIDE p u). Rotates (Zero :: SYN dir p s)
  , forall c v u (p :: Model c v) (s :: SIDE p u) (a :: SYN dir p s) b. (Rotates a, Rotates b) => Rotates (a :** b)
  , forall c v u (p :: Model c v) (s :: SIDE p u) (a :: SYN dir p s) b. (Rotates a, Rotates b) => Rotates (a :-> b)
  , forall c v u (p :: Model c v) (s :: SIDE p u) (a :: SYN dir p s) b. (Rotates a, Rotates b) => Rotates (a :->> b)
  , forall c v u (p :: Model c v) (s :: SIDE p u) (a :: SYN dir p s) b. (Rotates a, Rotates b) => Rotates (a :|| b)
  ) =>
  KnownVariance dir
  where
  varianceCase :: ((dir ~ Direct) => r) -> ((dir ~ Opposite) => r) -> r
instance KnownVariance Direct where varianceCase r _ = r
instance KnownVariance Opposite where varianceCase _ r = r

instance
  (KnownVariance dir, RightClosed (Viewed dir k), KnownObj a, KnownObj b)
  => KnownObj @p (a :-> b :: SYN dir p (s :: SIDE p k))
  where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b (varianceCase @dir r r))
  {-# INLINE withSynOb #-}
  withSynOb r =
    withSynOb @p @a
      (withSynOb @p @b (withObExp @_ @(Interp a) @(Interp b) r))

instance
  (KnownVariance dir, LeftClosed (Viewed dir k), KnownObj a, KnownObj b)
  => KnownObj @p (a :->> b :: SYN dir p (s :: SIDE p k))
  where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b (varianceCase @dir r r))
  {-# INLINE withSynOb #-}
  withSynOb r =
    withSynOb @p @a
      (withSynOb @p @b (withObExpL @_ @(Interp a) @(Interp b) r))

instance
  (KnownVariance dir, CategoryOf k, HasInitialObject (Viewed dir k))
  => KnownObj @p (Zero :: SYN dir p (s :: SIDE p k))
  where
  withOpSyn r = varianceCase @dir r r
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance
  (KnownVariance dir, HasBinaryCoproducts (Viewed dir k), KnownObj a, KnownObj b)
  => KnownObj @p (a :|| b :: SYN dir p (s :: SIDE p k))
  where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b (varianceCase @dir r r))
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObCoprod @_ @(Interp a) @(Interp b) r))

-- | The identity on the object a type expression stands for.
{-# INLINE synOb #-}
synOb
  :: forall {v} {c} {k} (p :: Model c v) {s :: SIDE p k} {dir} (a :: SYN dir p s)
   . (KnownObj a) => Obj (Interp a)
synOb = withSynOb @p @a (obj @(Interp a))
