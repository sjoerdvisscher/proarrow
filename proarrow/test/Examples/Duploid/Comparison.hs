-- | A countermodel to the unit law. Composition and tensor
-- are addition modulo two in a one-object category.
module Examples.Duploid.Comparison where

import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..))
import Proarrow.Category.Instance.Free (FREE, retract)
import Proarrow.Category.Instance.Monoid (MONOID (..), Mon (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DialogueStructures, Pole, uncurryDual)
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), dimapDefault, type (+->))
import Proarrow.Monoid (CommutativeMonoid)
import Proarrow.Profunctor.Instance.Constant (Constant)
import Proarrow.Profunctor.Instance.Initial (InitialProfunctor)
import Proarrow.Profunctor.Representable (Rep, Representable (..))
import Proarrow.Tools.Laws (Labelled (..), Law (..), Laws (..), withSides)
import Prelude (Bool (..), all, not, (&&), (/=), (==), type (~))
import Prelude qualified as P

type data Z2 = Point

data Bit (a :: Z2) (b :: Z2) where
  Bit :: Bool -> Bit Point Point

instance CategoryOf Z2 where
  type (~>) = Bit
  type Ob a = a ~ Point

instance Profunctor Bit where
  dimap = dimapDefault
  r \\ Bit _ = r

instance Promonad Bit where
  id = Bit False
  Bit f . Bit g = Bit (f /= g)

instance MonoidalProfunctor Bit where
  one = id
  Bit f ** Bit g = Bit (f /= g)

instance Monoidal Z2 where
  type Unit = Point
  type Point ** Point = Point
  withOb2 r = r
  leftUnitor = id
  leftUnitorInv = id
  rightUnitor = id
  rightUnitorInv = id
  associator = id
  associatorInv = id

instance SymMonoidal Z2 where
  swap = id

-- Deliberately unlawful at the unit. Both directions
-- of the representation toggle the bit. Distribution toggles it twice.
instance Dialogue Z2 where
  type Dual Point = Point
  withObDual r = r
  curryDual (Bit f) = Bit (not f)
  applyDual = Bit True

readBit :: Bit Point Point -> Bool
readBit (Bit b) = b

representation :: Bool
representation = all check [False, True]
  where
    check b =
      let f = Bit b
      in readBit (uncurryDual @Point (curryDual @Z2 @Point @Point f)) == b
           && readBit (curryDual @Z2 @Point @Point (uncurryDual @Point f)) == b
           && readBit (linDist @Z2 @Point @Point @Point f) == b
           && readBit (dual f) == b

type Syntax = FREE DialogueStructures (InitialProfunctor :: CAT ())
type Answer = Dual (Unit @Syntax)

-- No generating objects or arrows are needed by either term.
phase :: Answer ~> Answer
phase = applyDual @Syntax @Unit . rightUnitorInv @Syntax @Answer

inverse :: Answer ~> Answer
inverse = curryDual @Syntax @Answer @Unit (rightUnitor @Syntax @Answer)

observe :: (Answer ~> Answer) -> Bool
observe f = readBit (retract @DialogueStructures @(Rep (Constant Point :: () +-> Z2)) f)

instance Labelled Z2 where
  label _ f = f

-- Run the registered equation against the countermodel. It has no
-- arrow parameters, so any request for a generator is a test failure.
rejectsTwist :: Bool
rejectsTwist = case [ body @Point @Point @Point @Point @Point @Point (\_ -> P.Nothing)
                    | Law "applyDual unit" body <- laws @DialogueStructures
                    ] of
  [P.Just eq] -> withSides eq (\(Bit l) (Bit r) -> l /= r)
  _ -> False

distinct :: Bool
distinct =
  observe phase /= observe id
    && observeCommand (asCommand phase) /= observeCommand (asCommand id)
    && observe (phase . inverse) == observe id
    && observe (inverse . phase) == observe id

type Commands = DUPLOID (Pole @Syntax)
type Probe = Duploid (P Answer :: Commands) (N (OP Unit))

asCommand :: (Answer ~> Answer) -> Probe
asCommand f = Duploid (tabulate f)

observeCommand :: Probe -> Bool
observeCommand (Duploid p) = observe (index p)

-- A nontrivial control with the canonical evaluation in MONOID.
newtype Parity = Parity Bool
instance P.Semigroup Parity where
  Parity f <> Parity g = Parity (f /= g)
instance P.Monoid Parity where
  mempty = Parity False
instance CommutativeMonoid Parity

type Ordinary = MONOID Parity

ordinary :: Mon (M :: Ordinary) M -> Bool
ordinary (Mon f) = case f () of Parity c -> c

canonical :: Bool
canonical = all check [False, True] && interpret phase == interpret id
  where
    interpret :: (Answer ~> Answer) -> Bool
    interpret f = ordinary (retract @DialogueStructures @(Rep (Constant M :: () +-> Ordinary)) f)
    check b =
      let f = Mon (\() -> Parity b) :: Mon (M :: Ordinary) M
      in ordinary (linDist @Ordinary @M @M @M f) == b
           && ordinary (linDistInv @Ordinary @M @M @M f) == b
