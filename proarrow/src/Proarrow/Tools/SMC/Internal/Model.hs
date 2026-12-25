{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeData #-}

-- | Sequent models and rotation of their arrows and structure.
module Proarrow.Tools.SMC.Internal.Model
  ( Model
  , SIDE (..)
  , Target
  , EndoArrow
  , Arrow
  , pattern Value
  , pattern Command
  , pattern Stack
  , compose
  , IsArrow (..)
  , Rot
  , unRotArrow
  , OpModel (..)
  , rotate
  , unrotate
  , withUp
  , withDn
  , returnV
  , resumeC
  , tabulateV
  , cotabulateC
  , indexV
  , coindexC
  , induceAt
  , coinduceAt
  , uncoinduceAt
  , uninduceAt
  ) where

import Data.Kind (Type)
import Proarrow.Adjunction (AdjointEquivalence, Adjunction)
import Proarrow.Category.Instance.Collage (COLLAGE, Collage (..))
import Proarrow.Category.Instance.Collage qualified as Collage
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..))
import Proarrow.Category.Instance.Kleisli qualified as K
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , StrongMonoidalCorep
  , StrongMonoidalRep
  , Tensor
  )
import Proarrow.Category.Monoidal.Chirality (Chirality (..), cancelPositive, moveOutput, negateInput, restoreOutput)
import Proarrow.Category.Monoidal.Cut (CutDn, CutUp, NegativeCut (..), PositiveCut (..))
import Proarrow.Category.Monoidal.Rev (REV (R), Rev (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, PremonoidalProfunctor (..), Strong (..))
import Proarrow.Core (CAT, CategoryOf (Ob), Profunctor (..), Promonad (..), UN, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Instance.Restricted (Restricted (..))
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..), withObRep)
import Prelude (($))

-- | The kind of a sequent interpretation. The two promonads fix the
-- categories of values and stacks and their underlying object kinds.
type Model :: forall k j. CAT k -> CAT j -> Type
type Model c v = K.KLEISLI c +-> K.KLEISLI v

-- Representation supplies the shifts even for models without open cuts.
withUp :: forall p a r. (Corepresentable p, Ob a) => ((Ob (CutUp (Restricted p) a)) => r) -> r
withUp r = withObCorep @p @(KL a) r

withDn :: forall p b r. (Representable p, Ob b) => ((Ob (CutDn (Restricted p) b)) => r) -> r
withDn r = withObRep @p @(KL b) r

returnV :: forall p a. (Corepresentable p, Ob a) => Restricted p a (CutUp (Restricted p) a)
returnV = withObCorep @p @(KL a) (Restricted corepUniv)

resumeC :: forall p b. (Representable p, Ob b) => Restricted p (CutDn (Restricted p) b) b
resumeC = withObRep @p @(KL b) (Restricted repUniv)

indexV :: (Representable (p :: Model cc vv)) => Restricted p a b -> vv a (CutDn (Restricted p) b)
indexV (Restricted f) = case index f of Kleisli x -> x

coindexC :: (Corepresentable (p :: Model cc vv)) => Restricted p a b -> cc (CutUp (Restricted p) a) b
coindexC (Restricted f) = case coindex f of Kleisli k -> k

induceAt
  :: forall p b a. (Corepresentable p, Ob b) => Restricted p a (CutUp (Restricted p) b) -> Restricted (Induced p) a b
induceAt (Restricted f) = withObCorep @p @(KL b) (Restricted (Induced @(KL b) f))

uninduceAt :: forall p b a. (Corepresentable p) => Restricted (Induced p) a b -> Restricted p a (CutUp (Restricted p) b)
uninduceAt (Restricted (Induced f)) = withObCorep @p @(KL b) (Restricted f)

coinduceAt
  :: forall p a b. (Representable p, Ob a) => Restricted p (CutDn (Restricted p) a) b -> Restricted (Coinduced p) a b
coinduceAt (Restricted f) = withObRep @p @(KL a) (Restricted (Coinduced @(KL a) f))

uncoinduceAt
  :: forall p a b. (Representable p) => Restricted (Coinduced p) a b -> Restricted p (CutDn (Restricted p) a) b
uncoinduceAt (Restricted (Coinduced f)) = withObRep @p @(KL a) (Restricted f)

-- | Turn a value arrow into a command by moving its result across the shift.
tabulateV
  :: forall {c} {v} {cc} {vv} (p :: Model @c @v cc vv) b a
   . (Representable p, Ob b) => vv a (CutDn (Restricted p) b) -> Restricted p a b
tabulateV f = withObRep @p @(KL b) (Restricted (tabulate @p @(KL b) (Kleisli f)))

-- | Turn a stack arrow into a command by moving its input across the shift.
cotabulateC
  :: forall {c} {v} {cc} {vv} (p :: Model @c @v cc vv) a b
   . (Corepresentable p, Ob a) => cc (CutUp (Restricted p) a) b -> Restricted p a b
cotabulateC f = withObCorep @p @(KL a) (Restricted (cotabulate @p @(KL a) (Kleisli f)))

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
  type OpModel p % KL (Rot a) = KL (Rot (CutUp (Restricted p) a))
  index (Opp f) = case coindex f of Kleisli g -> Kleisli (Rev (Op g))
  repUniv @(KL (Rot a)) = case corepUniv @p @(KL a) of f -> Opp f \\ f

instance (Promonad cc, Promonad vv, Representable p) => Corepresentable (OpModel (p :: Model cc vv)) where
  type OpModel p %% KL (Rot b) = KL (Rot (CutDn (Restricted p) b))
  coindex (Opp f) = case index f of Kleisli g -> Kleisli (Rev (Op g))
  corepUniv @(KL (Rot b)) = case repUniv @p @(KL b) of f -> Opp f \\ f

instance
  (PositiveCut (Restricted p), Promonad vv, Promonad cc, Profunctor p)
  => NegativeCut (Restricted (OpModel (p :: Model cc vv)))
  where
  covar @(Rot a) = rotate (var @(Restricted p) @a)
  cutN @(Rot a) @(Rot w) @(Rot z) @(Rot y) @(Rot x) g f =
    rotate (cutP @(Restricted p) @a @x @y @z @w (unrotate f) (unrotate g))

instance
  (NegativeCut (Restricted p), Promonad vv, Promonad cc, Profunctor p)
  => PositiveCut (Restricted (OpModel (p :: Model cc vv)))
  where
  var @(Rot a) = rotate (covar @(Restricted p) @a)
  cutP @(Rot a) @(Rot w) @(Rot z) @(Rot y) @(Rot x) g f =
    rotate (cutN @(Restricted p) @a @x @y @z @w (unrotate f) (unrotate g))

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

-- | Keep the sides distinct even when both categories are Hask.
type data SIDE = P | N

-- | The category in which a formula denotes an object.
type Target :: Type -> Type -> SIDE -> Type
type family Target v c s where
  Target v c P = v
  Target v c N = c

-- | The homs of the collage of @p@. A sequent stays in either
-- category or crosses from values to computations via @p@.
-- Values and stacks may carry effects in their respective categories.
-- Structural maps such as port permutations are built separately.
-- There is no arrow in the reverse direction.
-- Only the collage sees the Kleisli tags. Formulas use base objects.
type Port :: forall {k} {v} {c} {cc} {vv}. forall (p :: Model @c @v cc vv) -> SIDE -> k -> COLLAGE p
type family Port p i a where
  Port (p :: Model @c @v cc vv) P (a :: v) = Collage.L (KL a)
  Port (p :: Model @c @v cc vv) N (b :: c) = Collage.R (KL b)

-- Eval infers the common endpoint kind from its result.
-- At that kind this is Arrow p s s.
type EndoArrow :: forall k {cc} {vv}. Model cc vv -> SIDE -> CAT k
type EndoArrow @k p s = Tagged p s s k k
type Arrow :: forall {v} {c} {cc} {vv}. Model @c @v cc vv -> forall i o -> Target v c o +-> Target v c i
type Arrow (p :: Model @c @v cc vv) i o = Tagged p i o (Target v c i) (Target v c o)

-- GHC rejects Target applications in instance heads. Arrow fixes these
-- two endpoint kinds for callers.
newtype Tagged p i o j k (x :: j) (y :: k) = Arrow (Collage (Port p i x) (Port p o y))

pattern Value :: vv a b -> Arrow (p :: Model cc vv) P P a b
pattern Value f = Arrow (InL (Kleisli f))
pattern Stack :: cc a b -> Arrow (p :: Model cc vv) N N a b
pattern Stack f = Arrow (InR (Kleisli f))
pattern Command :: Restricted p a b -> Arrow p P N a b
pattern Command f <- Arrow (L2R (Restricted -> f))
  where
    Command (Restricted f) = Arrow (L2R f)
{-# COMPLETE Value #-}
{-# COMPLETE Command #-}
{-# COMPLETE Stack #-}

type Via cls f = (IsArrow f, cls (Native f))

instance (CategoryOf k, CategoryOf l, Via Profunctor (Tagged p i s l k)) => Profunctor (Tagged p i s l k) where
  dimap f g x = inject (dimap f g (lower x))
  r \\ x = r \\ lower x

instance (Via Promonad (Tagged p i i k k)) => Promonad (Tagged p i i k k) where
  id = inject id
  f . g = inject (lower f . lower g)

instance (Monoidal k, Monoidal l, Via MonoidalProfunctor (Tagged p i s l k)) => MonoidalProfunctor (Tagged p i s l k) where
  one = inject one
  x ** y = inject (lower x ** lower y)

instance (Via PremonoidalProfunctor (Tagged p i s l k)) => PremonoidalProfunctor (Tagged p i s l k) where
  preone = inject preone
  premon x y = inject (premon (lower x) (lower y))

instance (Via Representable (Tagged p i s l k)) => Representable (Tagged p i s l k) where
  type Tagged p i s l k % b = Native (Tagged p i s l k) % b
  index f = index (lower f)
  repUniv = inject repUniv

instance (Via Corepresentable (Tagged p i s l k)) => Corepresentable (Tagged p i s l k) where
  type Tagged p i s l k %% a = Native (Tagged p i s l k) %% a
  coindex f = coindex (lower f)
  corepUniv = inject corepUniv

-- | Compose at a shared port, including when its polarity is abstract.
compose :: (Profunctor p) => Arrow p i j a b -> Arrow p j k b c -> Arrow p i k a c
compose (Arrow f) (Arrow g) = Arrow (g . f)

-- | The native morphism is determined by the two ends of the arrow.
class IsArrow (f :: k +-> l) where
  type Native f :: k +-> l
  inject :: Native f a b -> f a b
  lower :: f a b -> Native f a b

instance IsArrow (Tagged (p :: Model cc (vv :: CAT v)) P P v v) where
  type Native (Tagged (p :: Model cc (vv :: CAT v)) P P v v) = vv
  inject = Value
  lower (Value f) = f
instance IsArrow (Tagged (p :: Model @c @v cc vv) P N v c) where
  type Native (Tagged (p :: Model @c @v cc vv) P N v c) = Restricted p
  inject = Command
  lower (Command f) = f
instance IsArrow (Tagged (p :: Model (cc :: CAT c) vv) N N c c) where
  type Native (Tagged (p :: Model (cc :: CAT c) vv) N N c c) = cc
  inject = Stack
  lower (Stack f) = f
