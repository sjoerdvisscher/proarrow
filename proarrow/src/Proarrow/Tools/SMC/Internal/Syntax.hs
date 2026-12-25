{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilyDependencies #-}

-- | Internal module of "Proarrow.Tools.SMC": the type expressions of terms, and how they stand for
-- objects. It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Syntax (module Proarrow.Tools.SMC.Internal.Syntax, module Proarrow.Tools.SMC.Internal.Model) where

import Data.Kind (Constraint, Type)
import Proarrow.Adjunction (AdjointEquivalence)
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal.Chirality (Chirality (Negation))
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..))
import Proarrow.Category.Monoidal.Coclosed (LeftCoclosed (..), RightCoclosed (..))
import Proarrow.Category.Monoidal.Cut (DnAt, UpAt)
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.Rev (REV)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Promonad, UN, obj)
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Object (Obj)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted)
import Proarrow.Profunctor.Representable (Representable (..), withObRep)
import Proarrow.Tools.SMC.Internal.Model
import Prelude (type (~))

infixl 7 :**
infixl 7 :##
infixl 6 :&&
infixl 6 :||
infixr 5 :->, :->>
infixl 5 :<-, :<<-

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
  (:->>) :: SYN p s -> SYN p s -> SYN p s
  (:->) :: SYN p s -> SYN p s -> SYN p s
  (:<<-) :: SYN p s -> SYN p s -> SYN p s
  (:<-) :: SYN p s -> SYN p s -> SYN p s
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

-- | Rotate a formula, exchanging the two polarities. Tensor reverses its
-- factors. Products and coproducts exchange roles without reordering branches.
type OpSyn :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} {s}. SYN p s -> SYN (OpModel p) (Flip s)
type family OpSyn a where
  OpSyn (F a) = G (Rot a)
  OpSyn (G b) = F (Rot b)
  OpSyn (Up a) = Dn (OpSyn a)
  OpSyn (Dn b) = Up (OpSyn b)
  OpSyn (Neg a) = CoNeg (OpSyn a)
  OpSyn (CoNeg b) = Neg (OpSyn b)
  OpSyn I = I
  OpSyn (a :** b) = OpSyn b :** OpSyn a
  OpSyn (a :-> b) = OpSyn b :<<- OpSyn a
  OpSyn (a :<- b) = OpSyn b :->> OpSyn a
  OpSyn (a :->> b) = OpSyn b :<- OpSyn a
  OpSyn (a :<<- b) = OpSyn b :-> OpSyn a
  OpSyn Zero = Top
  OpSyn Top = Zero
  OpSyn (a :|| b) = OpSyn a :&& OpSyn b
  OpSyn (a :&& b) = OpSyn a :|| OpSyn b

-- | The category in which a formula denotes an object.
type Target :: Type -> Type -> SIDE -> Type
type family Target v c s where
  Target v c P = v
  Target v c N = c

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
  Eval (a :-> b :: SYN (p :: Model @c @v cc vv) P) = V a ~~> (vv % V b)
  Eval (a :-> b :: SYN (p :: Model @c @v cc vv) N) = C a ~~> (cc % C b)
  Eval (a :<- b :: SYN (p :: Model @c @v cc vv) P) = (vv %% V a) <~~ V b
  Eval (a :<- b :: SYN (p :: Model @c @v cc vv) N) = (cc %% C a) <~~ C b
  Eval (a :->> b :: SYN (p :: Model @c @v cc vv) P) = V a ~>> (vv % V b)
  Eval (a :->> b :: SYN (p :: Model @c @v cc vv) N) = C a ~>> (cc % C b)
  Eval (a :<<- b :: SYN (p :: Model @c @v cc vv) P) = (vv %% V a) <<~ V b
  Eval (a :<<- b :: SYN (p :: Model @c @v cc vv) N) = (cc %% C a) <<~ C b
  Eval Zero = InitialObject
  Eval (a :|| b) = Eval a || Eval b
  Eval Top = TerminalObject
  Eval (a :&& b) = Eval a && Eval b
  Eval @p (CoNeg b) = Negation (Restricted p) % OP (C b)
  Eval @p (Neg a) = UN OP (Negation (Restricted p) %% V a)

-- | Specialise the two sides to a category and its opposite.
type DialogueForm k s = SYN (Plain (Pole @k)) s

-- | Positive SMC formulas.
type POS k = DialogueForm k P

-- | Negative SMC formulas.
type NEG k = DialogueForm k N

-- At either polarity the other endpoint of the mirrored model is
-- the reversed opposite of the original endpoint.
type Mirrorable k c s = Target (REV (OPPOSITE c)) (REV (OPPOSITE k)) (Flip s) ~ REV (OPPOSITE (Target k c s))

-- | Object evidence in the category selected by the formula.
type KnownObj :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). SYN p s -> Constraint
class (CategoryOf (Target v c s), Eval (OpSyn a) ~ Rot (Interp a)) => KnownObj @(p :: Model @c @v cc vv) (a :: SYN p s) where
  -- | Recover object evidence for the rotated formula, including abstract subformulas.
  withOpSyn :: (Mirrorable v c s) => ((KnownObj (OpSyn a)) => r) -> r

  withSynOb :: ((Ob (Interp a)) => r) -> r

instance (CategoryOf v, Ob (a :: v)) => KnownObj @(p :: Model @c @v cc vv) (F a) where
  withOpSyn r = r
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (CategoryOf c, Ob (b :: c)) => KnownObj @(p :: Model @c @v cc vv) (G b) where
  withOpSyn r = r
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (Promonad cc, Promonad vv, Corepresentable (p :: Model @c @v0 cc vv), KnownObj a) => KnownObj @p (Up a) where
  withOpSyn r = withOpSyn @p @a r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withObCorep @p @(KL (V a)) r)

instance (Promonad cc, Promonad vv, Representable (p :: Model @c0 @v cc vv), KnownObj b) => KnownObj @p (Dn b) where
  withOpSyn r = withOpSyn @p @b r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @b (withObRep @p @(KL (C b)) r)

instance (CategoryOf c, AdjointEquivalence (Negation (Restricted p)), KnownObj a) => KnownObj @(p :: Model @c @v cc vv) (Neg a) where
  withOpSyn r = withOpSyn @p @a r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withObCorep @(Negation (Restricted p)) @(V a) r)

instance (CategoryOf v, AdjointEquivalence (Negation (Restricted p)), KnownObj b) => KnownObj @(p :: Model @c @v cc vv) (CoNeg b) where
  withOpSyn r = withOpSyn @p @b r
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @b (withObRep @(Negation (Restricted p)) @(OP (C b)) r)

instance (CategoryOf (Target v c s), Ob (Unit :: Target v c s)) => KnownObj @p (I :: SYN (p :: Model @c @v cc vv) s) where
  withOpSyn r = r
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (Monoidal (Target v c s), KnownObj a, KnownObj b) => KnownObj @p (a :** b :: SYN (p :: Model @c @v cc vv) s) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withOb2 @_ @(Interp a) @(Interp b) r))

instance (RightClosed v, Representable vv, KnownObj a, KnownObj b) => KnownObj @p (a :-> b :: SYN (p :: Model @c @v cc vv) P) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObRep @vv @(V b) (withObExp @_ @(V a) @(vv % V b) r)))

instance (RightClosed c, Representable cc, KnownObj a, KnownObj b) => KnownObj @p (a :-> b :: SYN (p :: Model @c @v cc vv) N) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObRep @cc @(C b) (withObExp @_ @(C a) @(cc % C b) r)))

instance (RightCoclosed v, Corepresentable vv, KnownObj a, KnownObj b) => KnownObj @p (a :<- b :: SYN (p :: Model @c @v cc vv) P) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObCorep @vv @(V a) (withObCoExp @_ @(vv %% V a) @(V b) r)))

instance (RightCoclosed c, Corepresentable cc, KnownObj a, KnownObj b) => KnownObj @p (a :<- b :: SYN (p :: Model @c @v cc vv) N) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObCorep @cc @(C a) (withObCoExp @_ @(cc %% C a) @(C b) r)))

instance (LeftClosed v, Representable vv, KnownObj a, KnownObj b) => KnownObj @p (a :->> b :: SYN (p :: Model @c @v cc vv) P) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObRep @vv @(V b) (withObExpL @_ @(V a) @(vv % V b) r)))

instance (LeftClosed c, Representable cc, KnownObj a, KnownObj b) => KnownObj @p (a :->> b :: SYN (p :: Model @c @v cc vv) N) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObRep @cc @(C b) (withObExpL @_ @(C a) @(cc % C b) r)))

instance (LeftCoclosed v, Corepresentable vv, KnownObj a, KnownObj b) => KnownObj @p (a :<<- b :: SYN (p :: Model @c @v cc vv) P) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObCorep @vv @(V a) (withObCoExpL @_ @(vv %% V a) @(V b) r)))

instance (LeftCoclosed c, Corepresentable cc, KnownObj a, KnownObj b) => KnownObj @p (a :<<- b :: SYN (p :: Model @c @v cc vv) N) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObCorep @cc @(C a) (withObCoExpL @_ @(cc %% C a) @(C b) r)))

instance (CategoryOf (Target v c s), HasInitialObject (Target v c s)) => KnownObj @p (Zero :: SYN (p :: Model @c @v cc vv) s) where
  withOpSyn r = r
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (HasBinaryCoproducts (Target v c s), KnownObj a, KnownObj b) => KnownObj @p (a :|| b :: SYN (p :: Model @c @v cc vv) s) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObCoprod @_ @(Interp a) @(Interp b) r))

instance (CategoryOf (Target v c s), HasTerminalObject (Target v c s)) => KnownObj @p (Top :: SYN (p :: Model @c @v cc vv) s) where
  withOpSyn r = r
  {-# INLINE withSynOb #-}
  withSynOb r = r

instance (HasBinaryProducts (Target v c s), KnownObj a, KnownObj b) => KnownObj @p (a :&& b :: SYN (p :: Model @c @v cc vv) s) where
  withOpSyn r = withOpSyn @p @a (withOpSyn @p @b r)
  {-# INLINE withSynOb #-}
  withSynOb r = withSynOb @p @a (withSynOb @p @b (withObProd @_ @(Interp a) @(Interp b) r))

-- | The identity on the object a type expression stands for.
{-# INLINE synOb #-}
synOb :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p s). (KnownObj a) => Obj (Interp a)
synOb = withSynOb @p @a (obj @(Interp a))
