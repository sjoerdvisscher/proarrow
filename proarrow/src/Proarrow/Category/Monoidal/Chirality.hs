{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The port movement part of dialogue chirality (Mangel, Melliès and
-- Munch-Maccagnoni, Definition 1.2), generalised to a command profunctor.
module Proarrow.Category.Monoidal.Chirality (Chirality (..), moveOutput, restoreOutput, turn, cancelPositive, negateInput, DoubleOp (..)) where

import Data.Kind (Constraint)
import Proarrow.Adjunction (AdjointEquivalence, AmbidextrousEqCorep, AmbidextrousEqRep, counitRep)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , SymMonoidal (swap)
  )
import Proarrow.Category.Monoidal.Dialogue (Dialogue, Pole)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), UN, lmap, obj, rmap, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Pairing (PairingP (..), fromPole, toPole)
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted, plain, unPlain)
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..), withObRep)
import Prelude (($), type (~))

-- | Moving ports must be natural and invertible. When negation is
-- strong monoidal, moving a tensor must agree with moving its factors.
-- When the shifts exist, their strengths must agree with @carryV@ and
-- @carryC@ in "Proarrow.Profunctor.Instance.Induced" respectively.
-- In symmetric models these determine the other two strengths by symmetry.
type Chirality :: forall {c} {v}. (c +-> v) -> Constraint
class
  (Profunctor p, Monoidal c, Monoidal v, AdjointEquivalence (Negation p)) =>
  Chirality (p :: c +-> v)
  where
  -- | Logical negation relates the value category to the opposite of the computation category.
  type Negation p :: OPPOSITE c +-> v

  -- | Move one input into the output par.
  move :: (Ob x, Ob a, Ob b) => p (x ** a) b -> p x (UN OP (Negation p %% a) ** b)

  -- | Inverse of 'move'.
  restore :: (Ob x, Ob a, Ob b) => p x (UN OP (Negation p %% a) ** b) -> p (x ** a) b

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

-- | Move the input out, exchange the two outputs, then move the old
-- output in using 'moveOutput'.
turn
  :: forall {v} {c} (adj :: c +-> v) a b {neg}
   . (Chirality adj, SymMonoidal c, neg ~ Negation adj, Ob a, Ob b)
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

-- Port movement just reassociates the inputs to the command. Neither
-- closure nor a representation of p is needed.
instance (Monoidal k, Profunctor p) => Chirality (PairingP (p :: j +-> k) r) where
  type Negation (PairingP (p :: j +-> k) r) = DoubleOp @k
  move @x @a @(OP b) (Pairing f) = withOb2 @k @a @b (Pairing (lmap (associatorInv @k @x @a @b) f))
  restore @x @a @(OP b) (Pairing f) = withOb2 @k @x @a (Pairing (lmap (associator @k @x @a @b) f))

instance (Dialogue v) => Chirality (Pole @v) where
  type Negation (Pole @v) = DoubleOp @v
  move @x @a @b f = toPole (move @_ @x @a @b (fromPole f))
  restore @x @a @b f = toPole (restore @_ @x @a @b (fromPole f))
