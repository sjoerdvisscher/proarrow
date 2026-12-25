{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Dialogue chirality (Mangel, Melliès and Munch-Maccagnoni, Definition 1.2).
-- Each instance chooses the negation equivalence for its shift adjunction.
module Proarrow.Category.Monoidal.Chirality (Chirality (..), carryV, carryC, moveOutput, restoreOutput, turn, cancelPositive, negateInput, DoubleOp (..)) where

import Data.Kind (Constraint)
import Proarrow.Adjunction (AdjointEquivalence, Adjunction, AmbidextrousEqCorep, AmbidextrousEqRep, counitRep)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , StrongMonoidalCorep
  , StrongMonoidalRep
  , SymMonoidal (swap)
  )
import Proarrow.Category.Monoidal.Dialogue (Dialogue, Pole (..))
import Proarrow.Category.Monoidal.Strength (Freyd)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), UN, lmap, obj, rmap, type (+->))
import Proarrow.Object (pattern Objs)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted, plain, unPlain)
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..), withObRep)
import Prelude (($), type (~))

-- | The two strong monoidal structures must respect symmetry and the
-- equivalence. Moving ports must be natural, invertible and coherent
-- with moving a tensor of ports one factor at a time. Both strengths
-- must agree with moving a port out and back through the adjunction.
-- The right strength of 'Induced' must equal 'carryV' and the left
-- strength of 'Coinduced' must equal 'carryC'. The other two strengths
-- are determined by symmetry.
type Chirality :: forall {c} {v}. (c +-> v) -> Constraint
class
  ( Freyd (Induced adj)
  , Freyd (Coinduced adj)
  , SymMonoidal c
  , SymMonoidal v
  , Adjunction adj
  , AdjointEquivalence (Negation adj)
  , StrongMonoidalRep (Negation adj)
  , StrongMonoidalCorep (Negation adj)
  ) =>
  Chirality (adj :: c +-> v)
  where
  -- | Logical negation relates the value category to the opposite of the computation category.
  type Negation adj :: OPPOSITE c +-> v

  -- | Move one input into the output par.
  move :: (Ob x, Ob a, Ob b) => adj (x ** a) b -> adj x (UN OP (Negation adj %% a) ** b)

  -- | Inverse of 'move'.
  restore :: (Ob x, Ob a, Ob b) => adj x (UN OP (Negation adj %% a) ** b) -> adj (x ** a) b

-- | Move the first output to the last input using the inverse negation.
moveOutput
  :: forall p x a b {n}
   . (Chirality p, n ~ Negation p, Ob x, Ob a, Ob b)
  => p x (a ** b) -> p (x ** (n % OP a)) b
moveOutput f =
  withObRep @n @(OP a) $
    withObCorep @n @(n % OP a) $
      restore @p @x @(n % OP a) @b (rmap (unOp (counitRep @n @(OP a)) ** obj @b) f)

-- | Inverse of 'moveOutput'.
restoreOutput
  :: forall p x a b {n}
   . (Chirality p, n ~ Negation p, Ob x, Ob a, Ob b)
  => p (x ** (n % OP a)) b -> p x (a ** b)
restoreOutput f =
  withObRep @n @(OP a) $
    withObCorep @n @(n % OP a) $
      rmap (negateInput @n @a @(n % OP a) (obj @(n % OP a)) ** obj @b) (move @p @x @(n % OP a) @b f)

-- | Carry a computation port on the left. Restore the port as an input
-- to the universal arrow, compose, then move it back to the output.
carryC
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Ob z) => Coinduced p a b -> Coinduced p (z ** a) (z ** b)
carryC (Coinduced f@Objs) =
  withOb2 @c @z @a $
    withObRep @p @(z ** a) $
      let unpack = moveOutput @p @(p % (z ** a)) @z @a (repUniv @p @(z ** a))
      in Coinduced (restoreOutput @p @(p % (z ** a)) @z @b (lmap (index unpack) f))

-- | Carry a value port on the right. Move the port into the output
-- of the universal arrow, compose, then restore it to the input.
carryV
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Ob z) => Induced p a b -> Induced p (a ** z) (b ** z)
carryV (Induced f@Objs) =
  withOb2 @v @b @z $
    withObCorep @p @(b ** z) $
      let pack = move @p @b @z @(p %% (b ** z)) (corepUniv @p @(b ** z))
      in Induced (restore @p @a @z @(p %% (b ** z)) (rmap (coindex pack) f))

-- | Move the input out, exchange the two outputs, then move the old
-- output in using 'moveOutput'.
turn
  :: forall {v} {c} (adj :: c +-> v) a b {neg}
   . (Chirality adj, neg ~ Negation adj, Ob a, Ob b)
  => adj a b -> adj (neg % OP b) (UN OP (neg %% a))
turn f =
  withObCorep @neg @a $
    withObRep @neg @(OP b) $
      let both = move @adj @Unit @a @b (lmap (leftUnitor @v @a) f)
          exchange = swap @c @(UN OP (neg %% a)) @b
          back = moveOutput @adj @Unit @b @(UN OP (neg %% a)) (rmap exchange both)
      in lmap (leftUnitorInv @v @(neg % OP b)) back

-- | Inverse of the unit of the negation equivalence.
cancelPositive :: forall neg x. (AdjointEquivalence neg, AmbidextrousEqRep neg x, Ob x) => neg % (neg %% x) ~> x
cancelPositive = counitRep @(RepCostar neg) @x

-- | Transpose through the inverse of the negation equivalence.
negateInput
  :: forall neg b a
   . (AdjointEquivalence neg, AmbidextrousEqCorep neg (OP b), Ob b, Ob a) => (neg % OP b ~> a) -> UN OP (neg %% a) ~> b
negateInput f = withObCorep @neg @a $ unOp (unCorepStar (cotabulate @(CorepStar neg) @(OP b) @a f))

-- Restricting the ordinary model changes only the wrappers on commands.
-- The associated type also reduces when only the negation is needed.
instance (Chirality p) => Chirality (Restricted (Plain p)) where
  type Negation (Restricted (Plain p)) = Negation p
  move @x @a @b f = plain (move @p @x @a @b (unPlain f))
  restore @x @a @b f = plain (restore @p @x @a @b (unPlain f))

-- | When @c = OPPOSITE v@, the negation equivalence is just double opposition.
type DoubleOp :: forall v. OPPOSITE (OPPOSITE v) +-> v
data DoubleOp a b where
  DoubleOp :: (a ~> b) -> DoubleOp a (OP (OP b))

instance (CategoryOf v) => Profunctor (DoubleOp @v) where
  dimap f (Op (Op g)) (DoubleOp h) = DoubleOp (g . h . f)
  r \\ DoubleOp f = r \\ f

instance (CategoryOf v) => Representable (DoubleOp @v) where
  type DoubleOp % a = UN OP (UN OP a)
  index (DoubleOp f) = f
  tabulate = DoubleOp
  repMap (Op (Op f)) = f

instance (CategoryOf v) => Corepresentable (DoubleOp @v) where
  type DoubleOp %% a = OP (OP a)
  coindex (DoubleOp f) = Op (Op f)
  cotabulate (Op (Op f)) = DoubleOp f
  corepMap f = Op (Op f)

instance (CategoryOf v) => Representable (RepCostar (DoubleOp @v)) where
  type RepCostar DoubleOp % a = OP (OP a)
  index (RepCostar f) = Op (Op f)
  tabulate (Op (Op f)) = RepCostar f \\ f
  repMap f = Op (Op f)

instance (CategoryOf v) => Corepresentable (CorepStar (DoubleOp @v)) where
  type CorepStar DoubleOp %% a = UN OP (UN OP a)
  coindex (CorepStar (Op (Op f))) = f
  cotabulate f = CorepStar (Op (Op f)) \\ f
  corepMap (Op (Op f)) = f

instance (CategoryOf v) => AdjointEquivalence (DoubleOp @v)

instance (Monoidal v) => MonoidalProfunctor (DoubleOp @v) where
  one = DoubleOp one
  DoubleOp f ** DoubleOp g = DoubleOp (f ** g)

instance {-# OVERLAPPING #-} (Monoidal v) => MonoidalProfunctor (RepCostar (DoubleOp @v)) where
  one = RepCostar one
  RepCostar f ** RepCostar g = let h = f ** g in RepCostar h \\ h

instance {-# OVERLAPPING #-} (Monoidal v) => MonoidalProfunctor (CorepStar (DoubleOp @v)) where
  one = CorepStar one
  CorepStar f ** CorepStar g = let h = f ** g in CorepStar h \\ h

instance (Dialogue v) => Chirality (Pole @v) where
  type Negation (Pole @v) = DoubleOp @v
  move @x @a @(OP b) (Pole f) = withOb2 @v @a @b (Pole (f . associatorInv @v @x @a @b))
  restore @x @a @(OP b) (Pole f) = withOb2 @v @x @a (Pole (f . associator @v @x @a @b))
