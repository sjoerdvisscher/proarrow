{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Read @p x b@ as a command with inputs @x@ and outputs @b@.
-- 'move' takes the last input across the turnstile, where its negation
-- becomes the first output. 'moveOutput' goes the other way.
-- Neither operation exchanges ports or requires an adjunction for @p@.
--
-- This is the port movement part of dialogue chirality (Mangel, Melliès
-- and Munch-Maccagnoni, Definition 1.2), generalised to a command profunctor.
module Proarrow.Category.Monoidal.Chirality (Chirality (..), moveOutput, restoreOutput, turn, cancelPositive, negateInput, DoubleOp (..)) where

import Data.Kind (Constraint)
import Proarrow.Adjunction.Core (counitRep)
import Proarrow.Adjunction.Equivalence (AdjointEquivalence, AmbidextrousEqCorep, AmbidextrousEqRep)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , StrongMonoidalCorep
  , StrongMonoidalRep
  , SymMonoidal (swap)
  )
import Proarrow.Category.Monoidal.Dialogue (Dialogue, Pole)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), UN, lmap, obj, rmap, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Pairing (PairingP (..), fromPole, toPole)
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..), withObRep)
import Prelude (($), type (~))

-- | Moving a port is a natural bijection (the currification χ of
-- [Definition 1.2](https://arxiv.org/pdf/2502.13033#page=9)).
-- Both directions of the negation equivalence preserve tensor and unit
-- up to coherent isomorphism. The command profunctor @p@ itself need
-- only be a profunctor, and the order of the ports matters.
--
-- Moving the unit leaves a command unchanged up to unitors. Moving
-- @a ** b@ across the turnstile agrees with moving @b@ and then @a@,
-- up to associators and the tensor comparison of 'Negation'. In the
-- opposite direction, 'moveOutput' moves @a@ first. See @testChirality_@.
type Chirality :: forall {c} {v}. (c +-> v) -> Constraint
class
  ( Profunctor p
  , Monoidal c
  , Monoidal v
  , AdjointEquivalence (Negation p)
  , StrongMonoidalCorep (Negation p)
  , StrongMonoidalRep (Negation p)
  ) =>
  Chirality (p :: c +-> v)
  where
  -- | Logical negation relates the value category to the opposite of the computation category.
  type Negation p :: OPPOSITE c +-> v

  -- | Currification χ moves the last input to the first output, applying negation.
  move :: (Ob x, Ob a, Ob b) => p (x ** a) b -> p x (UN OP (Negation p %% a) ** b)

  -- | The inverse χ⁻¹ of 'move'.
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

instance (Monoidal v) => MonoidalProfunctor (RepCostar (DoubleOp @v)) where
  one = RepCostar one
  RepCostar f ** RepCostar g = let h = f ** g in RepCostar h \\ h

instance (Monoidal v) => MonoidalProfunctor (CorepStar (DoubleOp @v)) where
  one = CorepStar one
  CorepStar f ** CorepStar g = let h = f ** g in CorepStar h \\ h

-- Both comparisons just wrap the identity on the underlying objects.
instance (Monoidal v) => StrongMonoidalRep (DoubleOp @v)
instance (Monoidal v) => StrongMonoidalCorep (DoubleOp @v)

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
