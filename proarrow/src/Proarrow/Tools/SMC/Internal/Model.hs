{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Sequent models and rotation of their arrows and structure.
module Proarrow.Tools.SMC.Internal.Model (Model, Rot, unRotArrow, OpModel (..), rotate, unrotate) where

import Data.Kind (Type)
import Proarrow.Adjunction (AdjointEquivalence, Adjunction)
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..))
import Proarrow.Category.Instance.Kleisli qualified as K
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal (MonoidalProfunctor (..), StrongMonoidalCorep, StrongMonoidalRep, Tensor)
import Proarrow.Category.Monoidal.Chirality (Chirality (..), cancelPositive, moveOutput, negateInput, restoreOutput)
import Proarrow.Category.Monoidal.Cut (DnAt, NegativeCut (..), PositiveCut (..), UpAt)
import Proarrow.Category.Monoidal.Rev (REV (R), Rev (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, Strong (..))
import Proarrow.Core (CAT, Profunctor (..), Promonad, UN, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Instance.Restricted (Restricted (..))
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..))
import Prelude (($))

-- | The kind of a sequent interpretation. The two promonads fix the
-- categories of values and stacks and their underlying object kinds.
type Model :: forall k j. CAT k -> CAT j -> Type
type Model c v = K.KLEISLI c +-> K.KLEISLI v

-- Rotate both endpoints while keeping KL outermost.
type Rot a = R (OP a)

unRotArrow :: Rev (Op p) (Rot a) (Rot b) -> p b a
unRotArrow (Rev (Op f)) = f

-- | Reverse the command and exchange its endpoint promonads. Reversing
-- tensor order keeps a focused port adjacent to the cut on either side.
type OpModel :: forall {c} {v} {cc} {vv}. Model @c @v cc vv -> Model (Rev (Op vv)) (Rev (Op cc))
data OpModel p x y where
  Opp :: p (KL a) (KL b) -> OpModel p (KL (Rot b)) (KL (Rot a))

rotate :: Restricted p a b -> Restricted (OpModel p) (Rot b) (Rot a)
rotate (Restricted f) = Restricted (Opp f)

unrotate :: Restricted (OpModel p) (Rot b) (Rot a) -> Restricted p a b
unrotate (Restricted (Opp f)) = Restricted f

instance (Promonad cc, Promonad vv, Profunctor p) => Profunctor (OpModel (p :: Model cc vv)) where
  dimap (Kleisli (Rev (Op f))) (Kleisli (Rev (Op g))) (Opp h) = Opp (dimap (Kleisli g) (Kleisli f) h)
  r \\ Opp f = r \\ f

instance (Promonad cc, Promonad vv, Corepresentable p) => Representable (OpModel (p :: Model cc vv)) where
  type OpModel p % KL (Rot a) = KL (Rot (UpAt p a))
  index (Opp f) = case coindex f of Kleisli g -> Kleisli (Rev (Op g))
  repUniv @(KL (Rot a)) = case corepUniv @p @(KL a) of f -> Opp f \\ f

instance (Promonad cc, Promonad vv, Representable p) => Corepresentable (OpModel (p :: Model cc vv)) where
  type OpModel p %% KL (Rot b) = KL (Rot (DnAt p b))
  coindex (Opp f) = case index f of Kleisli g -> Kleisli (Rev (Op g))
  corepUniv @(KL (Rot b)) = case repUniv @p @(KL b) of f -> Opp f \\ f

instance (PositiveCut p) => NegativeCut (OpModel p) where
  cutN @(Rot a) @(Rot w) @(Rot z) @(Rot y) @(Rot x) g f =
    rotate (cutP @p @a @x @y @z @w (unrotate f) (unrotate g))

instance (NegativeCut p) => PositiveCut (OpModel p) where
  cutP @(Rot a) @(Rot w) @(Rot z) @(Rot y) @(Rot x) g f =
    rotate (cutN @p @a @x @y @z @w (unrotate f) (unrotate g))

-- Induced arrows rotate to coinduced arrows and vice versa. The reversal
-- of tensor exchanges left and right strength even without symmetry.
type RotatedInduced (p :: Model cc vv) =
  (Promonad cc, Promonad vv, Representable vv, Representable p, Freyd (Coinduced (Restricted p)))
instance (RotatedInduced p) => Strong Tensor (Induced (Restricted (OpModel p))) where
  act @(Rot z) (Induced @x f@(Restricted (Opp _))) =
    case act @RightTensor @(Coinduced (Restricted p)) @(R z) (Coinduced @(UnRot x) (unrotate f)) of
      Coinduced g -> Induced (rotate g)
instance (RotatedInduced p) => Strong RightTensor (Induced (Restricted (OpModel p))) where
  act @(R (Rot z)) (Induced @x f@(Restricted (Opp _))) =
    case act @Tensor @(Coinduced (Restricted p)) @z (Coinduced @(UnRot x) (unrotate f)) of
      Coinduced g -> Induced (rotate g)
instance (RotatedInduced p) => Freyd (Induced (Restricted (OpModel p)))

type RotatedCoinduced (p :: Model cc vv) =
  (Promonad cc, Promonad vv, Corepresentable cc, Corepresentable p, Freyd (Induced (Restricted p)))
instance (RotatedCoinduced p) => Strong Tensor (Coinduced (Restricted (OpModel p))) where
  act @(Rot z) (Coinduced @x f@(Restricted (Opp _))) =
    case act @RightTensor @(Induced (Restricted p)) @(R z) (Induced @(UnRot x) (unrotate f)) of
      Induced g -> Coinduced (rotate g)
instance (RotatedCoinduced p) => Strong RightTensor (Coinduced (Restricted (OpModel p))) where
  act @(R (Rot z)) (Coinduced @x f@(Restricted (Opp _))) =
    case act @Tensor @(Induced (Restricted p)) @z (Induced @(UnRot x) (unrotate f)) of
      Induced g -> Coinduced (rotate g)
instance (RotatedCoinduced p) => Freyd (Coinduced (Restricted (OpModel p)))

-- The rotated negation is the inverse equivalence. Its arrows are
-- n % OP b ~> a. Both tensor products reverse their arguments.
type UnRot x = UN OP (UN R x)
type RotNeg :: (OPPOSITE c +-> v) -> OPPOSITE (REV (OPPOSITE v)) +-> REV (OPPOSITE c)
data RotNeg n x y where
  Inv :: RepCostar n (OP b) a -> RotNeg n (Rot b) (OP (Rot a))

instance (AdjointEquivalence n) => Profunctor (RotNeg n) where
  dimap (Rev (Op f)) (Op (Rev (Op g))) (Inv h) = Inv (dimap (Op f) g h)
  r \\ Inv f = r \\ f

instance (AdjointEquivalence n) => Corepresentable (RotNeg n) where
  type RotNeg n %% Rot b = OP (Rot (n % OP b))
  coindex (Inv (RepCostar f)) = Op (Rev (Op f))
  corepUniv @(Rot b) = Inv (corepUniv @(RepCostar n) @(OP b))

instance (AdjointEquivalence n) => Representable (RotNeg n) where
  type RotNeg n % OP (Rot a) = Rot (UN OP (n %% a))
  index (Inv (RepCostar f)) = Rev (Op (negateInput @n f)) \\ f
  repUniv @(OP (Rot a)) = withObCorep @n @a (Inv (RepCostar (cancelPositive @n @a)))

instance (AdjointEquivalence n) => Representable (RepCostar (RotNeg n)) where
  type RepCostar (RotNeg n) % Rot b = OP (Rot (n % OP b))
  index f = unCorepStar (toStar (fromCostar f)) \\ f
  repUniv @(Rot b) = toCostar (repUniv @n @(OP b))

instance (AdjointEquivalence n) => Corepresentable (CorepStar (RotNeg n)) where
  type CorepStar (RotNeg n) %% OP (Rot a) = Rot (UN OP (n %% a))
  coindex f = unRepCostar (toCostar (fromStar f)) \\ f
  corepUniv @(OP (Rot a)) = withObCorep @n @a (toStar (corepUniv @n @a))

instance (AdjointEquivalence n) => AdjointEquivalence (RotNeg n)

type MonoidalNegation n = (AdjointEquivalence n, StrongMonoidalRep n, StrongMonoidalCorep n)
instance (MonoidalNegation n) => MonoidalProfunctor (RotNeg n) where
  one = Inv one
  Inv f ** Inv g = Inv (g ** f)

-- Each presentation of the inverse of RotNeg is just n with rotated
-- endpoints. Use these conversions for both transposition and tensor.
toStar :: forall n a b. (AdjointEquivalence n) => n a (OP b) -> CorepStar (RotNeg n) (OP (Rot a)) (Rot b)
toStar h = CorepStar (Op (Rev (Op (index h)))) \\ h

fromStar :: forall n a b. (AdjointEquivalence n) => CorepStar (RotNeg n) a b -> n (UnRot (UN OP a)) (OP (UnRot b))
fromStar (CorepStar (Op (Rev (Op f)))) = tabulate @n f

toCostar :: forall n a b. (AdjointEquivalence n) => n a (OP b) -> RepCostar (RotNeg n) (OP (Rot a)) (Rot b)
toCostar h = withObCorep @n @a (RepCostar (Rev (Op (unOp (coindex h))))) \\ h

fromCostar :: forall n a b. (AdjointEquivalence n) => RepCostar (RotNeg n) a b -> n (UnRot (UN OP a)) (OP (UnRot b))
fromCostar (RepCostar (Rev (Op f))) = withObCorep @n @(UnRot (UN OP a)) $ cotabulate @n (Op f)

instance {-# OVERLAPPING #-} (MonoidalNegation n) => MonoidalProfunctor (CorepStar (RotNeg n)) where
  one = toStar @n one
  f ** g = toStar (fromStar g ** fromStar f) \\ f \\ g

instance {-# OVERLAPPING #-} (MonoidalNegation n) => MonoidalProfunctor (RepCostar (RotNeg n)) where
  one = toCostar @n one
  f ** g = toCostar (fromCostar g ** fromCostar f) \\ f \\ g

instance
  (Promonad cc, Promonad vv, Corepresentable cc, Representable vv, Adjunction p, Chirality (Restricted p))
  => Chirality (Restricted (OpModel (p :: Model cc vv)))
  where
  type Negation (Restricted (OpModel p)) = RotNeg (Negation (Restricted p))
  move @(Rot x) @(Rot a) @(Rot b) f = rotate (moveOutput @(Restricted p) @b @a @x (unrotate f))
  restore @(Rot x) @(Rot a) @(Rot b) f = rotate (restoreOutput @(Restricted p) @b @a @x (unrotate f))
