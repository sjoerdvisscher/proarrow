{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": inputs and outputs in dialogue categories, and duals.
-- It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Dialogue where

import Data.Kind (Type)
import GHC.TypeNats (Nat)
import Proarrow.Adjunction (counitRep, unitRep)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (..), cancelPositive, negateInput)
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..))
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Core (Profunctor (..), Promonad (..), lmap, obj, rmap, type (+->))
import Proarrow.Profunctor.Corepresentable (withObCorep)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted (..), plain, unPlain, pattern Plain)
import Proarrow.Profunctor.Representable (Representable (index, tabulate), withObRep)
import Prelude (($))

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

infixl 1 |>

-- | A computation that consumes an input.
type Consumer :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). Nat -> Context p -> SYN p P -> Type
type Consumer d g a = Expr d g (Neg a)

-- | A computation with no remaining outputs.
type Command :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). Nat -> Context p -> Type
type Command d g = Expr d g Bottom

-- | Abstract a value pattern from a computation. The argument becomes the
-- first port of the output par. For example, @lamC \\x -> give x@ returns
-- its argument. At the dialogue pole, 'move' is just reassociation.
{-# INLINE lamC #-}
lamC
  :: forall {v} {c} {p :: c +-> v} (a :: SYN (Plain p) P) (b :: SYN (Plain p) N) d r t body h
   . (Chirality p, KnownCtx r, KnownObj a, Match d a t h r, ToExpr body (Next d t) h b)
  => (t -> body) -> Expr d r (Neg a :## b)
lamC body =
  withCtxOb @(Plain p) @r $
    withSynOb @(Plain p) @a $
      let f = unPlain $ boundExpr @(Plain p) @d @r @a @b @t @h body
      in Sequent (plain (move @p @(Env r) @(V a) @(C b) f)) \\ f

-- | Supply a value or tuple to the first port of a computation built
-- with 'lamC'. The remaining output retains its negative formula.
{-# INLINE applyC #-}
applyC
  :: forall {v} {c} {p :: c +-> v} (a :: SYN (Plain p) P) (b :: SYN (Plain p) N) d g h t e
   . (Chirality p, Merge g h, KnownObj b, ToExpr t e h a)
  => Expr d g (Neg a :## b) -> t -> Expr d (Union g h) b
applyC (Sequent (Restricted (Plain f))) arg = withSynOb @(Plain p) @b $
  case toExpr @(Plain p) @t @e @h @a arg of
    Sequent (Id x) ->
      withCtxOb @(Plain p) @g $
        let inputs = (obj @(Env g) M.** x) . merge @(Plain p) @g @h
        in Sequent (plain (lmap inputs (restore @p @(Env g) @(V a) @(C b) f))) \\ x

-- | Abstract the only remaining input of a command, keeping any captured
-- values in scope. The right unitor of par removes the empty output
-- from @Neg a :## Bottom@. Use 'thunk' to store the resulting consumer.
{-# INLINE cont #-}
cont
  :: forall {v} {c} {p :: c +-> v} (a :: SYN (Plain p) P) d r t body h
   . (Chirality p, KnownCtx r, KnownObj a, Match d a t h r, ToExpr body (Next d t) h Bottom)
  => (t -> body) -> Consumer d r a
cont body = withSynOb @(Plain p) @a $
  withObCorep @(Negation p) @(V a) $
    case lamC @a @Bottom @d @r @t @body @h body of
      Sequent f -> Sequent (rmap (rightUnitor @c @(C (Neg a))) f)

-- | Give a value to a consumer. The inverse par unitor exposes the empty
-- output for 'applyC'. The consumer may have been captured at an earlier depth.
{-# INLINE cut #-}
cut
  :: forall {v} {c} {p :: c +-> v} (a :: SYN (Plain p) P) d g h t e d'
   . (Chirality p, Merge g h, KnownObj a, ToExpr t e h a)
  => Consumer d g a -> t -> Command d' (Union g h)
cut (Sequent f) arg =
  withSynOb @(Plain p) @a $
    withObCorep @(Negation p) @(V a) $
      applyC @a @Bottom @d' @g @h @t @e (Sequent (rmap (rightUnitorInv @c @(C (Neg a))) f)) arg

-- | Supply a value to a consumer, writing the value first.
{-# INLINE (|>) #-}
(|>)
  :: forall {v} {c} {p :: c +-> v} (a :: SYN (Plain p) P) d g h t e d'
   . (Chirality p, Merge g h, KnownObj a, ToExpr t e h a)
  => t -> Consumer d g a -> Command d' (Union g h)
t |> k = cut @a @d @g @h @t @e @d' k t

-- | Introduce logical double negation on a value. This does not run a computation.
{-# INLINE doubleNegInvV #-}
doubleNegInvV :: forall p (a :: SYN (Plain p) P) d g. (Chirality p) => Expr d g a -> Expr d g (CoNeg (Neg a))
doubleNegInvV (Sequent f) =
  (withObCorep @(Negation p) @(V a) $ Sequent (rmap (unitRep @(Negation p) @(V a)) f)) \\ f

-- | Eliminate logical double negation on a value.
{-# INLINE doubleNegV #-}
doubleNegV :: forall p (a :: SYN (Plain p) P) d g. (Chirality p, KnownObj a) => Expr d g (CoNeg (Neg a)) -> Expr d g a
doubleNegV (Sequent f) =
  withSynOb @(Plain p) @a $
    withObCorep @(Negation p) @(V a) $
      Sequent (rmap (cancelPositive @(Negation p) @(V a)) f)

-- | Present a computation as a consumer of its covalue.
{-# INLINE doubleNegInvC #-}
doubleNegInvC :: forall p (b :: SYN (Plain p) N) d g. (Chirality p) => Expr d g b -> Expr d g (Neg (CoNeg b))
doubleNegInvC (Sequent f) =
  ( withObRep @(Negation p) @(OP (C b)) $
      withObCorep @(Negation p) @(V (CoNeg b)) $
        Sequent (rmap (unOp (counitRep @(Negation p) @(OP (C b)))) f)
  )
    \\ f

-- | Recover a computation from a consumer of its covalue.
{-# INLINE doubleNegC #-}
doubleNegC :: forall p (b :: SYN (Plain p) N) d g. (Chirality p, KnownObj b) => Expr d g (Neg (CoNeg b)) -> Expr d g b
doubleNegC (Sequent f) =
  withSynOb @(Plain p) @b $
    withObRep @(Negation p) @(OP (C b)) $
      Sequent (rmap (negateInput @(Negation p) @(C b) id) f)

-- | Run a computation against a first-class covalue of type @CoNeg b@.
{-# INLINE cutN #-}
cutN
  :: forall {v} {c} {p :: c +-> v} (b :: SYN (Plain p) N) d g h t e d'
   . (Chirality p, Merge g h, KnownObj b, ToExpr t e h (CoNeg b))
  => Expr d g b -> t -> Command d' (Union g h)
cutN f = cut @(CoNeg b) @d @g @h @t @e @d' (doubleNegInvC f)

-- | A new pair of wires, a variable and its dual, from nothing: the unit of the duality. This
-- needs the category to be compact closed.
{-# INLINE create #-}
create :: forall {k} (a :: POS k) d. (CompactClosed k, KnownObj a) => Expr @(Plain Pole) d '[] (a :** Receiver a)
create = withSynOb @(Plain Pole) @a (Sequent (Id (dualityUnit @k @(V a))))

-- | Close a command as a value of the tensor unit. A command in statement
-- position in an @SMC.do@ block uses this conversion implicitly.
{-# INLINE mix #-}
mix :: forall {k} d (g :: Ctx k). (IsoMix k) => Expr @(Plain Pole) d g Bottom -> Expr @(Plain Pole) d g (I :: POS k)
mix (Sequent (Restricted (Plain f))) = Sequent (Id (dualUnit @k . index f))

-- | View a value of the tensor unit as a command. Inverse to 'mix'.
{-# INLINE unmix #-}
unmix :: forall {k} d (g :: Ctx k). (IsoMix k) => Expr @(Plain Pole) d g (I :: POS k) -> Expr @(Plain Pole) d g Bottom
unmix (Sequent (Id f)) = Sequent (plain (tabulate (dualUnitInv @k . f)))

-- | Join a stored consumer and its value into the tensor unit.
{-# INLINE annihilate #-}
annihilate
  :: forall {k} (a :: POS k) d g h
   . (IsoMix k, KnownObj a, Merge g h)
  => Expr @(Plain Pole) d g (Receiver a) -> Expr @(Plain Pole) d h a -> Expr @(Plain Pole) d (Union g h) (I :: POS k)
annihilate x y = withSynOb @(Plain Pole) @a $ case x ** y of
  Sequent f -> Sequent (rmap (dualityCounit @k @(V a)) f)

-- | A computation as its value again: double negation elimination, which only a *-autonomous
-- category has. There every type is equivalent to its shift, so the polarities collapse.
{-# INLINE classical #-}
classical
  :: forall {k} (a :: POS k) d g
   . (StarAutonomous k, KnownObj a) => Expr @(Plain Pole) d g (Up a) -> Expr @(Plain Pole) d g a
classical (Sequent (Restricted (Plain f))) = withSynOb @(Plain Pole) @a (Sequent (Id (doubleNeg @k @(V a) . index f)))
