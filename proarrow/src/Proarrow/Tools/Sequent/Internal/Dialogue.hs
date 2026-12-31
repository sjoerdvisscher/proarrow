{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.Sequent": inputs and outputs in dialogue categories, and duals.
-- It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Dialogue where

import Data.Kind (Type)
import Proarrow.Adjunction (counitRep, unitRep)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal (Premonoidal (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (..), cancelPositive, negateInput, turn)
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..))
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), lmap, rmap, (//))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Representable (Representable (..), withObRep)
import Prelude (($))

import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Pattern
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax
import Proarrow.Tools.Sequent.Internal.Term

-- Negation reverses value and stack morphisms. A command exchanges both ports.
class ContraArrow (a :: Form p i) (b :: Form p j) where
  type Reversed a b :: Type
  reverseArrow :: Reversed a b -> Arrow p i j (Interp a) (Interp b)

instance
  (Corepresentable (Negation p))
  => ContraArrow (Consumer b :: Form (p :: Model c v) N) (Consumer a)
  where
  type Reversed (Consumer b) (Consumer a) = V a ~> V b
  reverseArrow f = case corepMap @(Negation p) f of Op g -> Stack g

instance (Chirality (p :: Model c v), M.SymMonoidal c) => ContraArrow (Covalue n :: Form p P) (Consumer a) where
  type Reversed (Covalue n :: Form p P) (Consumer a) = p (V a) (C n)
  reverseArrow x = Command (turn @p x) \\ x

instance
  (Representable (Negation p))
  => ContraArrow (Covalue n :: Form (p :: Model c v) P) (Covalue m)
  where
  type Reversed (Covalue n) (Covalue m) = C m ~> C n
  reverseArrow f = Value (repMap @(Negation p) (Op f))

-- | Lift an arrow backwards on consumers and covalues.
{-# INLINE contraLiftAs #-}
contraLiftAs
  :: forall {sc} {v} {c} {p :: Model c v} {s} {i} (b :: Form p s) (a :: Form p i) t d g e
   . (ContraArrow a b, Profunctor p, ToExpr t sc e g a)
  => Reversed a b -> t -> Expr sc d g b
contraLiftAs f t = case assemble @p @P @sc @e t of
  Judged x -> Judged (compose x (reverseArrow @p @i @s @a @b f))

-- | Pair covalues using the lax monoidal structure of negation.
{-# INLINE (##) #-}
(##)
  :: forall {sc} {v} {c} {p :: Model c v} d g h (a :: Form p N) b
   . ( Profunctor p
     , M.LaxMonoidal (Negation p)
     , Merge g h
     , KnownObj a
     , KnownObj b
     )
  => Expr sc d g (Covalue a) -> Expr sc d h (Covalue b) -> Expr sc d (Union g h) (Covalue (a :** b))
x ## y =
  withSynOb @p @a $
    withSynOb @p @b $
      liftExpr (M.parRep @(Negation p) @(OP (C a)) @(OP (C b))) (x, y)

-- | Abstract a value pattern from a computation. The argument becomes the
-- first port of the output par. For example, @lamC \\x -> give x@ returns
-- its argument. At the dialogue pole, 'move' is just reassociation.
{-# INLINE lamC #-}
lamC
  :: forall {v} {c} {p :: Model c v} (a :: Form p P) (b :: Form p N) d r t body h sc
   . (Chirality p, KnownCtx r, KnownObj a, Match sc d a t h r, ToExpr body sc (Next d t) h b)
  => (t -> body) -> Expr sc d r (Consumer a :** b)
lamC body =
  withCtxOb @p @r $
    withSynOb @p @a $
      let Command f = boundExpr @sc @p @d @r @a @b @t @h body
      in Sequent (move @p @(Env r) @(V a) @(C b) f) \\ f

-- | Supply a value or tuple to the first port of a computation built
-- with 'lamC'. The remaining output retains its negative formula.
{-# INLINE applyC #-}
applyC
  :: forall {sc} {v} {c} {p :: Model c v} (a :: Form p P) (b :: Form p N) d g h t e
   . (Chirality p, Merge g h, KnownObj b, ToExpr t sc e h a)
  => Expr sc d g (Consumer a :** b) -> t -> Expr sc d (Union g h) b
applyC (Sequent f) arg = withSynOb @p @b $
  case assemble @p @P @sc @e arg :: Expr sc e h a of
    Sequent x ->
      x //
        withCtxOb @p @g $
          let inputs :: Expr @p sc d (Union g h) (F (Env g) :** a)
              inputs = Sequent (lmap (merge @p @g @h) (M.second @(Env g) x))
              k = restore @p @(Env g) @(V a) @(C b) f
          in plug inputs (Sequent k)

-- | Abstract the only remaining input of a command, keeping any captured
-- values in scope. The right unitor of par removes the empty output
-- from @Consumer a :** I@. Use 'thunk' to store the resulting consumer.
{-# INLINE cont #-}
cont
  :: forall {sc} {v} {c} {p :: Model c v} (a :: Form p P) d r t body h
   . (Chirality p, KnownCtx r, KnownObj a, Match sc d a t h r, ToExpr body sc (Next d t) h (I :: Form p N))
  => (t -> body) -> Expr sc d r (Consumer a)
cont body = withSynOb @p @a $
  withObCorep @(Negation p) @(V a) $
    case lamC @a @I @d @r @t @body @h @sc body of
      Sequent f -> Sequent (rmap (rightUnitor @c @(C (Consumer a))) f)

-- | Give a value to a consumer. The inverse par unitor exposes the empty
-- output for 'applyC'. The consumer may have been captured at an earlier depth.
{-# INLINE cut #-}
cut
  :: forall {sc} {v} {c} {p :: Model c v} (a :: Form p P) d g h t e d'
   . (Chirality p, Merge g h, KnownObj a, ToExpr t sc e h a)
  => Expr sc d g (Consumer a) -> t -> Expr sc d' (Union g h) (I :: Form p N)
cut (Sequent f) arg =
  withSynOb @p @a $
    withObCorep @(Negation p) @(V a) $
      applyC @a @I @d' @g @h @t @e (Sequent (rmap (rightUnitorInv @c @(C (Consumer a))) f)) arg

-- | Introduce logical double negation on a value. This does not run a computation.
{-# INLINE doubleNegInvV #-}
doubleNegInvV
  :: forall {sc} {v} {c} (p :: Model c v) (a :: Form p P) d g
   . (Chirality p) => Expr sc d g a -> Expr sc d g (CoNeg (Neg a))
doubleNegInvV (Sequent f) =
  (withObCorep @(Negation p) @(V a) $ Sequent (rmap (unitRep @(Negation p) @(V a)) f)) \\ f

-- | Eliminate logical double negation on a value.
{-# INLINE doubleNegV #-}
doubleNegV
  :: forall {sc} {v} {c} (p :: Model c v) (a :: Form p P) d g
   . (Chirality p, KnownObj a) => Expr sc d g (CoNeg (Neg a)) -> Expr sc d g a
doubleNegV (Sequent f) =
  withSynOb @p @a $
    withObCorep @(Negation p) @(V a) $
      Sequent (rmap (cancelPositive @(Negation p) @(V a)) f)

-- | Present a computation as a consumer of its covalue.
{-# INLINE doubleNegInvC #-}
doubleNegInvC
  :: forall {sc} {v} {c} (p :: Model c v) (b :: Form p N) d g
   . (Chirality p) => Expr sc d g b -> Expr sc d g (Consumer (Covalue b))
doubleNegInvC (Sequent f) =
  ( withObRep @(Negation p) @(OP (C b)) $
      withObCorep @(Negation p) @(V (Covalue b)) $
        Sequent (rmap (unOp (counitRep @(Negation p) @(OP (C b)))) f)
  )
    \\ f

-- | Recover a computation from a consumer of its covalue.
{-# INLINE doubleNegC #-}
doubleNegC
  :: forall {sc} {v} {c} (p :: Model c v) (b :: Form p N) d g
   . (Chirality p, KnownObj b) => Expr sc d g (Consumer (Covalue b)) -> Expr sc d g b
doubleNegC (Sequent f) =
  withSynOb @p @b $
    withObRep @(Negation p) @(OP (C b)) $
      Sequent (rmap (negateInput @(Negation p) @(C b) id) f)

-- | Run a computation against a first-class covalue of type @Covalue b@.
{-# INLINE cutN #-}
cutN
  :: forall {sc} {v} {c} {p :: Model c v} (b :: Form p N) d g h t e d'
   . (Chirality p, Merge g h, KnownObj b, ToExpr t sc e h (Covalue b))
  => Expr sc d g b -> t -> Expr sc d' (Union g h) (I :: Form p N)
cutN f = cut @(Covalue b) @d @g @h @t @e @d' (doubleNegInvC f)

-- | A new pair of wires, a variable and its dual, from nothing: the unit of the duality. This
-- needs the category to be compact closed.
{-# INLINE create #-}
create :: forall {sc} {k} (a :: DialogueForm k P) d. (CompactClosed k, KnownObj a) => Expr sc d '[] (a :** Receiver a)
create = withSynOb @_ @a (liftExpr (dualityUnit @k @(V a)) unitV)

-- | Close a command as a value of the tensor unit. A command in statement
-- position in an @Sqt.do@ block uses this conversion implicitly.
{-# INLINE mix #-}
mix :: forall {sc} {k} d g. (IsoMix k) => Expr sc d g (I :: DialogueForm k N) -> Expr sc d g (I :: DialogueForm k P)
mix x = liftExpr (dualUnit @k) (thunk x)

-- | View a value of the tensor unit as a command. Inverse to 'mix'.
{-# INLINE unmix #-}
unmix :: forall {sc} {k} d g. (IsoMix k) => Expr sc d g (I :: DialogueForm k P) -> Expr sc d g (I :: DialogueForm k N)
unmix x = force (liftExpr (dualUnitInv @k) x)

-- | Join a stored consumer and its value into the tensor unit.
{-# INLINE annihilate #-}
annihilate
  :: forall {sc} {k} (a :: DialogueForm k P) d g h
   . (IsoMix k, KnownObj a, Merge g h)
  => Expr sc d g (Receiver a) -> Expr sc d h a -> Expr sc d (Union g h) (I :: DialogueForm k P)
annihilate x y = withSynOb @_ @a $ liftExpr (dualityCounit @k @(V a)) (x, y)

-- | A computation as its value again: double negation elimination, which only a *-autonomous
-- category has. There every type is equivalent to its shift, so the polarities collapse.
{-# INLINE classical #-}
classical
  :: forall {sc} {k} (a :: DialogueForm k P) d g
   . (StarAutonomous k, KnownObj a) => Expr sc d g (Up a) -> Expr sc d g a
classical x = withSynOb @_ @a (liftExpr (doubleNeg @k @(V a)) (thunk x))
