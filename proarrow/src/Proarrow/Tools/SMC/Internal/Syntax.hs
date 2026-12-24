{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilyDependencies #-}

-- | Internal module of "Proarrow.Tools.SMC": the type expressions of terms, and how they stand for
-- objects. It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Syntax where

import Data.Kind (Constraint, Type)
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL))
import Proarrow.Category.Instance.Kleisli qualified as K
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal.Chirality (Chirality (Negation))
import Proarrow.Category.Monoidal.Closed (Closed (..))
import Proarrow.Category.Monoidal.Cut (DnAt, UpAt)
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CAT, CategoryOf (..), UN, obj, type (+->))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Object (Obj)
import Proarrow.Profunctor.Corepresentable (Corepresentable ((%%)), withObCorep)
import Proarrow.Profunctor.Instance.Restricted (Plain)
import Proarrow.Profunctor.Representable (Representable ((%)), withObRep)

infixl 7 :**
infixl 7 :##
infixl 6 :&&
infixl 6 :||
infixr 5 :->

-- | The kind of a sequent interpretation. The two promonads fix the
-- categories of values and stacks and their underlying object kinds.
type Model :: forall k j. CAT k -> CAT j -> Type
type Model c v = K.KLEISLI c +-> K.KLEISLI v

-- | Keep the sides distinct even when both categories are Hask.
type data SIDE = P | N

-- | The opposite polarity. Either side determines the other.
type Flip :: SIDE -> SIDE
type family Flip s = t | t -> s where
  Flip P = N
  Flip N = P

-- | Positive formulas denote objects of the value category @v@ and
-- negative formulas denote objects of the computation category @c@.
-- These roles can coincide, or @c@ can be @OPPOSITE v@ as in dialogue.
-- 'Up' and 'Dn' shift between the two categories. Logical negation
-- uses the contravariant equivalence chosen by 'Chirality'.
type SYN :: forall {v} {c} {cc} {vv}. Model @c @v cc vv -> SIDE -> Type
type data SYN (p :: Model @c @v cc vv) s where
  Atom :: Target v c s -> SYN (p :: Model @c @v cc vv) s
  Shift :: SYN p (Flip s) -> SYN p s
  I :: SYN p s
  (:**) :: SYN p s -> SYN p s -> SYN p s
  Zero :: SYN p s
  (:||) :: SYN p s -> SYN p s -> SYN p s
  Top :: SYN p s
  (:&&) :: SYN p s -> SYN p s -> SYN p s
  (:->) :: SYN p s -> SYN p s -> SYN p s
  Negate :: SYN p (Flip s) -> SYN p s

-- | Embed an object of the value category.
type F :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv}. v -> SYN p P
type F a = Atom a

-- | Embed an object of the computation category.
type G :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv}. c -> SYN p N
type G b = Atom b

-- | Shift a value into the computation category.
type Up :: SYN p P -> SYN p N
type Up a = Shift a

-- | Suspend a computation as a value.
type Dn :: SYN p N -> SYN p P
type Dn b = Shift b

-- | Negate a positive formula.
type Neg :: SYN p P -> SYN p N
type Neg a = Negate a

-- | Negate a negative formula.
type CoNeg :: SYN p N -> SYN p P
type CoNeg b = Negate b

-- | A suspended computation returning a value of formula @a@.
-- For an arbitrary negative result @b@, use @Dn b@.
type Thunk :: SYN p P -> SYN p P
type Thunk a = Dn (Up a)

-- | A suspended computation consuming a value of formula @a@.
-- Use @force@ to resume the consumer before supplying its input.
type Receiver :: SYN p P -> SYN p P
type Receiver a = Dn (Neg a)

-- | The tensor unit on the negative side.
type Bottom :: SYN p N
type Bottom @p = (I :: SYN p N)

-- | Par is the tensor on the negative side.
type (:##) :: SYN p N -> SYN p N -> SYN p N
type a :## b = a :** b

-- | The category in which a formula denotes an object.
type Target :: Type -> Type -> SIDE -> Type
type family Target v c s where
  Target v c P = v
  Target v c N = c

-- Recover the ordinary profunctor that supplies logical negation.
type Base :: forall {v} {c} {cc :: CAT c} {vv :: CAT v}. Model cc vv -> c +-> v
type family Base p where
  Base (Plain p) = p

-- | Interpret a positive formula in the value base.
type V :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). SYN p P -> v
type V @p a = Interp @p a

-- | Interpret a negative formula in the target category.
type C :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). SYN p N -> c
type C @p b = Interp @p b

-- | Interpret a formula in the category selected by its polarity.
type Interp :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). SYN p s -> Target v c s
type Interp @p a = Eval @p a

-- Keep the result kind a variable here. Returning @Target v c s@
-- directly from the family leaves a kind cast on stuck applications
-- such as @V b@, which prevents GHC from inferring results in @toSMC@.
-- 'Interp' fixes the kind before exposing the interpretation to callers.
type Eval :: forall {v} {c} {s} {cc} {vv} {k} (p :: Model @c @v cc vv). SYN p s -> k
type family Eval a where
  Eval (F a) = a
  Eval (G a) = a
  Eval @p (Dn b) = DnAt p (C b)
  Eval @p (Up a) = UpAt p (V a)
  Eval I = Unit
  Eval (a :** b) = Eval a ** Eval b
  Eval (a :-> b) = Eval a ~~> Eval b
  Eval Zero = InitialObject
  Eval (a :|| b) = Eval a || Eval b
  Eval Top = TerminalObject
  Eval (a :&& b) = Eval a && Eval b
  Eval @p (CoNeg b) = Negation (Base p) % OP (C b)
  Eval @p (Neg a) = UN OP (Negation (Base p) %% V a)

-- | Specialise the two sides to a category and its opposite.
type DialogueForm k s = SYN (Plain (Pole @k)) s

-- | Positive SMC formulas.
type POS k = DialogueForm k P

-- | Negative SMC formulas.
type NEG k = DialogueForm k N

-- | Object evidence in the category selected by the formula.
type KnownObj :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). SYN p s -> Constraint
class (CategoryOf (Target v c s)) => KnownObj @(p :: Model @c @v cc vv) (a :: SYN p s) where
  withSynOb :: ((Ob (Interp a)) => r) -> r

instance (CategoryOf v, Ob (a :: v)) => KnownObj @(p :: Model @c @v cc vv) (F a) where
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (CategoryOf c, Ob (b :: c)) => KnownObj @(p :: Model @c @v cc vv) (G b) where
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (CategoryOf c, Corepresentable (p :: Model @c @v0 cc vv), KnownObj a) => KnownObj @p (Up a) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withObCorep @p @(KL (V a)) r)

instance (CategoryOf v, Representable (p :: Model @c0 @v cc vv), KnownObj b) => KnownObj @p (Dn b) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @b (withObRep @p @(KL (C b)) r)

instance (CategoryOf c, Corepresentable (Negation (Base p)), KnownObj a) => KnownObj @(p :: Model @c @v cc vv) (Neg a) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withObCorep @(Negation (Base p)) @(V a) r)

instance (CategoryOf v, Representable (Negation (Base p)), KnownObj b) => KnownObj @(p :: Model @c @v cc vv) (CoNeg b) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @b (withObRep @(Negation (Base p)) @(OP (C b)) r)

instance (CategoryOf (Target v c s), Ob (Unit :: Target v c s)) => KnownObj @p (I :: SYN (p :: Model @c @v cc vv) s) where
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (Monoidal (Target v c s), KnownObj a, KnownObj b) => KnownObj @p (a :** b :: SYN (p :: Model @c @v cc vv) s) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withOb2 @_ @(Interp a) @(Interp b) r))

instance (Closed (Target v c s), KnownObj a, KnownObj b) => KnownObj @p (a :-> b :: SYN (p :: Model @c @v cc vv) s) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObExp @_ @(Interp a) @(Interp b) r))

instance (CategoryOf (Target v c s), HasInitialObject (Target v c s)) => KnownObj @p (Zero :: SYN (p :: Model @c @v cc vv) s) where
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (HasBinaryCoproducts (Target v c s), KnownObj a, KnownObj b) => KnownObj @p (a :|| b :: SYN (p :: Model @c @v cc vv) s) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObCoprod @_ @(Interp a) @(Interp b) r))

instance (CategoryOf (Target v c s), HasTerminalObject (Target v c s)) => KnownObj @p (Top :: SYN (p :: Model @c @v cc vv) s) where
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (HasBinaryProducts (Target v c s), KnownObj a, KnownObj b) => KnownObj @p (a :&& b :: SYN (p :: Model @c @v cc vv) s) where
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObProd @_ @(Interp a) @(Interp b) r))

-- | The identity on the object a type expression stands for.
{-# INLINE synOb #-}
synOb :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p s). (KnownObj a) => Obj (Interp a)
synOb = withSynOb @p @a (obj @(Interp a))
