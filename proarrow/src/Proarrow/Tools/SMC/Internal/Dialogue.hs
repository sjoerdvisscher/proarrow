{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": inputs and outputs in dialogue categories, and duals.
-- It exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Dialogue where

import Proarrow.Adjunction (counitRep, unitRep)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (..), cancelPositive, negateInput)
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..))
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Category.Monoidal.Strength (Strong, second')
import Proarrow.Core (Profunctor (..), Promonad (..), lmap, rmap, (//))
import Proarrow.Profunctor.Corepresentable (withObCorep)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted (..), plain, pattern Plain)
import Proarrow.Profunctor.Representable (Representable (index, tabulate), withObRep)
import Prelude (($))

import Proarrow.Tools.SMC.Internal.Collage (plug)
import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

-- | Abstract a value pattern from a computation. The argument becomes the
-- first port of the output par. For example, @lamC \\x -> give x@ returns
-- its argument. At the dialogue pole, 'move' is just reassociation.
{-# INLINE lamC #-}
lamC
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) (b :: SYN p N) d r t body h
   . (Chirality (Restricted p), KnownCtx r, KnownObj a, Match d a t h r, ToExpr body (Next d t) h b)
  => (t -> body) -> Expr d r (Neg a :## b)
lamC body =
  withCtxOb @p @r $
    withSynOb @p @a $
      let f = boundExpr @p @d @r @a @b @t @h body
      in Sequent (move @(Restricted p) @(Env r) @(V a) @(C b) f) \\ f

-- | Supply a value or tuple to the first port of a computation built
-- with 'lamC'. The remaining output retains its negative formula.
{-# INLINE applyC #-}
applyC
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) (b :: SYN p N) d g h t e
   . (Chirality (Restricted p), Profunctor p, Strong M.Tensor vv, Merge g h, KnownObj b, ToExpr t e h a)
  => Expr d g (Neg a :## b) -> t -> Expr d (Union g h) b
applyC (Sequent f) arg = withSynOb @p @b $
  case toExpr @p @t @e @h @a arg of
    Sequent x ->
      x //
        withCtxOb @p @g $
          let inputs :: Expr @p d (Union g h) (F (Env g) :** a)
              inputs = Sequent (lmap (merge @p @g @h) (second' @(Env g) x))
              k = restore @(Restricted p) @(Env g) @(V a) @(C b) f
          in plug inputs (Sequent k)

-- | Abstract the only remaining input of a command, keeping any captured
-- values in scope. The right unitor of par removes the empty output
-- from @Neg a :## Bottom@. Use 'thunk' to store the resulting consumer.
{-# INLINE cont #-}
cont
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) d r t body h
   . (Chirality (Restricted p), KnownCtx r, KnownObj a, Match d a t h r, ToExpr body (Next d t) h Bottom)
  => (t -> body) -> Expr d r (Neg a)
cont body = withSynOb @p @a $
  withObCorep @(Negation (Restricted p)) @(V a) $
    case lamC @a @Bottom @d @r @t @body @h body of
      Sequent f -> Sequent (rmap (rightUnitor @c @(C (Neg a))) f)

-- | Give a value to a consumer. The inverse par unitor exposes the empty
-- output for 'applyC'. The consumer may have been captured at an earlier depth.
{-# INLINE cut #-}
cut
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) d g h t e d'
   . (Chirality (Restricted p), Profunctor p, Strong M.Tensor vv, Merge g h, KnownObj a, ToExpr t e h a)
  => Expr d g (Neg a) -> t -> Expr d' (Union g h) Bottom
cut (Sequent f) arg =
  withSynOb @p @a $
    withObCorep @(Negation (Restricted p)) @(V a) $
      applyC @a @Bottom @d' @g @h @t @e (Sequent (rmap (rightUnitorInv @c @(C (Neg a))) f)) arg

-- | Introduce logical double negation on a value. This does not run a computation.
{-# INLINE doubleNegInvV #-}
doubleNegInvV
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p P) d g
   . (Profunctor vv, Chirality (Restricted p)) => Expr d g a -> Expr d g (CoNeg (Neg a))
doubleNegInvV (Sequent f) =
  (withObCorep @(Negation (Restricted p)) @(V a) $ Sequent (rmap (unitRep @(Negation (Restricted p)) @(V a)) f)) \\ f

-- | Eliminate logical double negation on a value.
{-# INLINE doubleNegV #-}
doubleNegV
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p P) d g
   . (Profunctor vv, Chirality (Restricted p), KnownObj a) => Expr d g (CoNeg (Neg a)) -> Expr d g a
doubleNegV (Sequent f) =
  withSynOb @p @a $
    withObCorep @(Negation (Restricted p)) @(V a) $
      Sequent (rmap (cancelPositive @(Negation (Restricted p)) @(V a)) f)

-- | Present a computation as a consumer of its covalue.
{-# INLINE doubleNegInvC #-}
doubleNegInvC
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) (b :: SYN p N) d g
   . (Chirality (Restricted p)) => Expr d g b -> Expr d g (Neg (CoNeg b))
doubleNegInvC (Sequent f) =
  ( withObRep @(Negation (Restricted p)) @(OP (C b)) $
      withObCorep @(Negation (Restricted p)) @(V (CoNeg b)) $
        Sequent (rmap (unOp (counitRep @(Negation (Restricted p)) @(OP (C b)))) f)
  )
    \\ f

-- | Recover a computation from a consumer of its covalue.
{-# INLINE doubleNegC #-}
doubleNegC
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) (b :: SYN p N) d g
   . (Chirality (Restricted p), KnownObj b) => Expr d g (Neg (CoNeg b)) -> Expr d g b
doubleNegC (Sequent f) =
  withSynOb @p @b $
    withObRep @(Negation (Restricted p)) @(OP (C b)) $
      Sequent (rmap (negateInput @(Negation (Restricted p)) @(C b) id) f)

-- | Run a computation against a first-class covalue of type @CoNeg b@.
{-# INLINE cutN #-}
cutN
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p N) d g h t e d'
   . (Chirality (Restricted p), Profunctor p, Strong M.Tensor vv, Merge g h, KnownObj b, ToExpr t e h (CoNeg b))
  => Expr d g b -> t -> Expr d' (Union g h) Bottom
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
