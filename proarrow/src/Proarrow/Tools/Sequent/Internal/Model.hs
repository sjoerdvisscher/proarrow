{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Sequent models and rotation of their arrows and structure.
module Proarrow.Tools.Sequent.Internal.Model
  ( Model
  , SIDE
  , Base
  , P
  , N
  , Arrow (..)
  , pattern Value
  , pattern Command
  , pattern Stack
  , compose
  , PairTerms (..)
  , SameSide
  , IsArrow (..)
  , Rot
  , unRotArrow
  , OpModel (..)
  , rotate
  , unrotate
  ) where

import Proarrow.Adjunction (AdjComonad (..), AdjMonad (..), AdjointEquivalence, NegativeBind, PositiveBind)
import Proarrow.Category.Instance.Collage (COLLAGE, Collage (..))
import Proarrow.Category.Instance.Collage qualified as Collage
import Proarrow.Category.Instance.Kleisli (KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , StrongMonoidalCorep
  , StrongMonoidalRep
  , Tensor
  )
import Proarrow.Category.Monoidal.Chirality (Chirality (..), cancelPositive, moveOutput, negateInput, restoreOutput)
import Proarrow.Category.Monoidal.Cut (NegativeCut (..), PositiveCut (..))
import Proarrow.Category.Monoidal.Rev (REV (R), Rev (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..), Freyd (premon, preone), Strong (..))
import Proarrow.Core (CategoryOf, Hom, Profunctor (..), Promonad (..), UN, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..))
import Prelude (($), type (~))

-- | Commands from values to computations.
type Model c v = c +-> v

type Rot a = R (OP a)

unRotArrow :: Rev (Op p) (Rot a) (Rot b) -> p b a
unRotArrow (Rev (Op f)) = f

-- | Reverse commands and tensor order, keeping foci adjacent.
type OpModel :: Model c v -> Model (REV (OPPOSITE v)) (REV (OPPOSITE c))
data OpModel p x y where
  Opp :: p a b -> OpModel p (Rot b) (Rot a)

rotate :: p a b -> OpModel p (Rot b) (Rot a)
rotate = Opp

unrotate :: OpModel p (Rot b) (Rot a) -> p a b
unrotate (Opp f) = f

instance (Profunctor p) => Profunctor (OpModel p) where
  dimap (Rev (Op f)) (Rev (Op g)) (Opp h) = Opp (dimap g f h)
  r \\ Opp f = r \\ f

instance (MonoidalProfunctor p) => MonoidalProfunctor (OpModel p) where
  one = Opp one
  Opp f ** Opp g = Opp (g ** f)

instance (Corepresentable p) => Representable (OpModel p) where
  type OpModel p % Rot a = Rot (p %% a)
  index (Opp f) = Rev (Op (coindex f))
  repUniv @(Rot a) = Opp (corepUniv @p @a)

instance (Representable p) => Corepresentable (OpModel p) where
  type OpModel p %% Rot b = Rot (p % b)
  coindex (Opp f) = Rev (Op (index f))
  corepUniv @(Rot b) = Opp (repUniv @p @b)

instance (PositiveCut p) => NegativeCut (OpModel p) where
  cutWithN @(Rot a) @(Rot w) @(Rot z) @(Rot y) @(Rot x) (Opp g) (Opp f) =
    Opp (cutWithP @p @a @x @y @z @w f g)

instance (NegativeCut p) => PositiveCut (OpModel p) where
  cutWithP @(Rot b) @(Rot w) @(Rot z) @(Rot y) @(Rot x) (Opp g) (Opp f) =
    Opp (cutWithN @p @b @x @y @z @w f g)

-- AdjMonad arrows rotate to coinduced arrows and vice versa. The reversal
-- of tensor exchanges left and right strength even without symmetry.
instance (NegativeBind (p :: Model c v), Monoidal c) => Strong Tensor (AdjMonad (OpModel p)) where
  act @(Rot z) (AdjMonad @x f@(Opp _)) =
    case act @RightTensor @(AdjComonad p) @(R z) (AdjComonad @(UnRot x) (unrotate f)) of
      AdjComonad g -> AdjMonad (rotate g)
instance (Representable (p :: Model c v), Monoidal c, Strong Tensor (AdjComonad p)) => Strong RightTensor (AdjMonad (OpModel p)) where
  act @(R (Rot z)) (AdjMonad @x f@(Opp _)) =
    case act @Tensor @(AdjComonad p) @z (AdjComonad @(UnRot x) (unrotate f)) of
      AdjComonad g -> AdjMonad (rotate g)
instance
  (Representable (p :: Model c v), Monoidal c, Costrong RightTensor (AdjComonad p))
  => Costrong Tensor (AdjMonad (OpModel p))
  where
  coact @(Rot u) @(Rot x) @(Rot y) (AdjMonad f) =
    case coact @RightTensor @(AdjComonad p) @(R u) @y @x (AdjComonad (unrotate f)) of
      AdjComonad g -> AdjMonad (rotate g)
instance
  (Representable (p :: Model c v), Monoidal c, Costrong Tensor (AdjComonad p))
  => Costrong RightTensor (AdjMonad (OpModel p))
  where
  coact @(R (Rot u)) @(Rot x) @(Rot y) (AdjMonad f) =
    case coact @Tensor @(AdjComonad p) @u @y @x (AdjComonad (unrotate f)) of
      AdjComonad g -> AdjMonad (rotate g)
instance (Representable p, Freyd (AdjComonad p)) => Freyd (AdjMonad (OpModel p))

instance
  (Corepresentable (p :: Model c v), Monoidal v, Strong RightTensor (AdjMonad p))
  => Strong Tensor (AdjComonad (OpModel p))
  where
  act @(Rot z) (AdjComonad @x f@(Opp _)) =
    case act @RightTensor @(AdjMonad p) @(R z) (AdjMonad @(UnRot x) (unrotate f)) of
      AdjMonad g -> AdjComonad (rotate g)
instance (PositiveBind (p :: Model c v), Monoidal v) => Strong RightTensor (AdjComonad (OpModel p)) where
  act @(R (Rot z)) (AdjComonad @x f@(Opp _)) =
    case act @Tensor @(AdjMonad p) @z (AdjMonad @(UnRot x) (unrotate f)) of
      AdjMonad g -> AdjComonad (rotate g)
instance
  (Corepresentable (p :: Model c v), Monoidal v, Costrong RightTensor (AdjMonad p))
  => Costrong Tensor (AdjComonad (OpModel p))
  where
  coact @(Rot u) @(Rot x) @(Rot y) (AdjComonad f) =
    case coact @RightTensor @(AdjMonad p) @(R u) @y @x (AdjMonad (unrotate f)) of
      AdjMonad g -> AdjComonad (rotate g)
instance
  (Corepresentable (p :: Model c v), Monoidal v, Costrong Tensor (AdjMonad p))
  => Costrong RightTensor (AdjComonad (OpModel p))
  where
  coact @(R (Rot u)) @(Rot x) @(Rot y) (AdjComonad f) =
    case coact @Tensor @(AdjMonad p) @u @y @x (AdjMonad (unrotate f)) of
      AdjMonad g -> AdjComonad (rotate g)
instance (Corepresentable p, Freyd (AdjMonad p)) => Freyd (AdjComonad (OpModel p))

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
instance (MonoidalNegation n) => StrongMonoidalRep (RotNeg n)
instance (MonoidalNegation n) => StrongMonoidalCorep (RotNeg n)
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

instance (MonoidalNegation n) => MonoidalProfunctor (CorepStar (RotNeg n)) where
  one = toStar @n one
  f ** g = toStar (fromStar g ** fromStar f) \\ f \\ g

instance (MonoidalNegation n) => MonoidalProfunctor (RepCostar (RotNeg n)) where
  one = toCostar @n one
  f ** g = toCostar (fromCostar g ** fromCostar f) \\ f \\ g

instance
  (Chirality p)
  => Chirality (OpModel p)
  where
  type Negation (OpModel p) = RotNeg (Negation p)
  move @(Rot x) @(Rot a) @(Rot b) f = rotate (moveOutput @p @b @a @x (unrotate f))
  restore @(Rot x) @(Rot a) @(Rot b) f = rotate (restoreOutput @p @b @a @x (unrotate f))

-- | Values use the left injection of the collage.
type P = Collage.L

-- | Computations use the right injection.
type N = Collage.R

-- | A polarity is the injection of an endpoint into the collage.
-- Its kind records the model and the endpoint category, even when
-- both endpoints have the same base category.
type SIDE p k = k -> COLLAGE p

type Base (s :: SIDE p k) = k

-- | A sequent arrow in the collage of the command profunctor.
type Arrow :: forall {j} {k}. forall p -> SIDE p j -> SIDE p k -> k +-> j
newtype Arrow p i o x y = Arrow (Collage (i x) (o y))

pattern Value :: Hom v a b -> Arrow (p :: Model c v) P P a b
pattern Value f = Arrow (InL f)
pattern Stack :: Hom c a b -> Arrow (p :: Model c v) N N a b
pattern Stack f = Arrow (InR f)
pattern Command :: p a b -> Arrow p P N a b
pattern Command f = Arrow (L2R f)
{-# COMPLETE Value #-}
{-# COMPLETE Command #-}
{-# COMPLETE Stack #-}

type Via cls f = (IsArrow f, cls (Native f))

instance (CategoryOf (Base s), CategoryOf (Base i), Via Profunctor (Arrow p i s)) => Profunctor (Arrow p i s) where
  dimap f g x = inject (dimap f g (lower x))
  r \\ x = r \\ lower x

instance (Via Promonad (Arrow p i i)) => Promonad (Arrow p i i) where
  id = inject id
  f . g = inject (lower f . lower g)

instance (Monoidal (Base s), Monoidal (Base i), Via MonoidalProfunctor (Arrow p i s)) => MonoidalProfunctor (Arrow p i s) where
  one = inject one
  x ** y = inject (lower x ** lower y)

-- Both sides of the collage carry the ordinary hom of their category.
type SameSide p (s :: SIDE p k) = (IsArrow (Arrow p s s), Native (Arrow p s s) ~ Hom k)

-- | Pair two leaves of a tuple. Values and stacks use their category's
-- tensor. A Kleisli command sequences effects without requiring interchange.
class (Profunctor (Arrow p i s)) => PairTerms p i s where
  unitTerm :: Arrow p i s Unit Unit
  pairTerms :: Arrow p i s a b -> Arrow p i s c d -> Arrow p i s (a ** c) (b ** d)

instance (Monoidal k, SameSide p (s :: SIDE p k)) => PairTerms p s s where
  unitTerm = one
  pairTerms = (**)

instance {-# OVERLAPPABLE #-} (MonoidalProfunctor p) => PairTerms p P N where
  unitTerm = one
  pairTerms = (**)

instance (Freyd p) => PairTerms (KleisliForget p) P N where
  unitTerm = Command (KleisliForget preone)
  pairTerms (Command (KleisliForget f)) (Command (KleisliForget g)) = Command (KleisliForget (premon f g))

instance (Freyd p) => PairTerms (KleisliFree p) P N where
  unitTerm = Command (KleisliFree preone)
  pairTerms (Command (KleisliFree f)) (Command (KleisliFree g)) = Command (KleisliFree (premon f g))

instance (Profunctor p, PairTerms p P N) => PairTerms (OpModel p) P N where
  unitTerm = Command (Opp (lower (unitTerm @p @P @N)))
  pairTerms (Command (Opp f)) (Command (Opp g)) = Command (Opp (lower (pairTerms (Command g) (Command f))))

instance (CategoryOf k, SameSide p (s :: SIDE p k)) => Representable (Arrow p s s) where
  type Arrow p s s % b = b
  index = lower
  repUniv = inject id

instance (Representable p) => Representable (Arrow p P N) where
  type Arrow p P N % b = p % b
  index (Command f) = index f
  repUniv = Command repUniv

instance (CategoryOf k, SameSide p (s :: SIDE p k)) => Corepresentable (Arrow p s s) where
  type Arrow p s s %% a = a
  coindex = lower
  corepUniv = inject id

instance (Corepresentable p) => Corepresentable (Arrow p P N) where
  type Arrow p P N %% a = p %% a
  coindex (Command f) = coindex f
  corepUniv = Command corepUniv

-- | Compose at a shared port, including when its polarity is abstract.
compose :: (Profunctor p) => Arrow p i j a b -> Arrow p j k b c -> Arrow p i k a c
compose (Arrow f) (Arrow g) = Arrow (g . f)

-- | The native morphism is determined by the two ends of the arrow.
class IsArrow (f :: k +-> l) where
  type Native f :: k +-> l
  inject :: Native f a b -> f a b
  lower :: f a b -> Native f a b

instance IsArrow (Arrow (p :: Model c v) P P) where
  type Native (Arrow (p :: Model c v) P P) = Hom v
  inject = Value
  lower (Value f) = f
instance IsArrow (Arrow p P N) where
  type Native (Arrow p P N) = p
  inject = Command
  lower (Command f) = f
instance IsArrow (Arrow (p :: Model c v) N N) where
  type Native (Arrow (p :: Model c v) N N) = Hom c
  inject = Stack
  lower (Stack f) = f
