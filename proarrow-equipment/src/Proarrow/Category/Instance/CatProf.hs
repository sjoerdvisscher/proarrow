{-# LANGUAGE AllowAmbiguousTypes #-}

module Proarrow.Category.Instance.CatProf where

import Data.Type.Nat (Nat (..))

import Proarrow.Category.Instance.Discrete (DISCRETE (..), Discrete (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..), UnOp (..))
import Proarrow.Category.Instance.Product (Diag, Fst, Snd, (:**:) (..))
import Proarrow.Category.Instance.Unit (Unit (..))
import Proarrow.Category.Monoidal
  ( Monoidal, Premonoidal (..)
  , MonoidalProfunctor (..)
  , MultRep
  , SymMonoidal (..)
  , UnitRep
  , swap
  )
import Proarrow.Category.Monoidal.Action (MonoidalAction)
import Proarrow.Category.Monoidal.Cartesian (Cartesian, distLProd, distRProd)
import Proarrow.Category.Monoidal.Closed (LeftClosed, RightClosed (..))
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..), coactCC, dualityUnitDefault)
import Proarrow.Category.Monoidal.CopyDiscard (CopyDiscard)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..), dualityCounitDefault)
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Category.Monoidal.Rev qualified as Rev
import Proarrow.Category.Monoidal.Strength (Costrong (..), TracedMonoidal, trace)
import Proarrow.Category.Monoidal.Strictified ()
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..), HasBiproducts)
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Colimit.NaturalNumbers (HasParamNNO (..))
import Proarrow.Core
  ( CAT
  , CategoryOf (..)
  , Is
  , Kind
  , Profunctor (..)
  , Promonad (..)
  , UN
  , dimapDefault
  , type (+->)
  )
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Limit.BinaryProduct
  ( HasBinaryProducts (..)
  , associatorProd
  , associatorProdInv
  , diag
  , leftUnitorProd
  , leftUnitorProdInv
  , rightUnitorProd
  , rightUnitorProdInv
  )
import Proarrow.Limit.Terminal (HasTerminalObject (..), Semicartesian)
import Proarrow.Monoid (CocommutativeComonoid, Comonoid (..), Monoid (..))
import Proarrow.Profunctor.Corepresentable (Corep)
import Proarrow.Profunctor.Instance.Composition ((:.:))
import Proarrow.Profunctor.Instance.Constant (Constant)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Representable (Rep)

newtype KIND = K Kind

type Cat :: CAT KIND
data Cat a b where
  Cat :: forall {j} {k} p. (Profunctor (p :: j +-> k)) => Cat (K j) (K k)

-- | The category of categories and profunctors between them.
instance CategoryOf KIND where
  type (~>) = Cat
  type Ob c = (Is K c, CategoryOf (UN K c))

instance Promonad Cat where
  id = Cat @Id
  Cat @p . Cat @q = Cat @(p :.: q)

instance Profunctor Cat where
  dimap = dimapDefault
  r \\ Cat = r

instance HasTerminalObject KIND where
  type TerminalObject = K ()
  terminate = Cat @(Rep (Constant '()))

instance HasInitialObject KIND where
  type InitialObject = K ()
  initiate = Cat @(Corep (Constant '()))

instance HasBinaryProducts KIND where
  type l && r = K (UN K l, UN K r)
  withObProd r = r
  fst = Cat @(Rep Fst)
  snd = Cat @(Rep Snd)
  Cat @p &&& Cat @q = Cat @((p :**: q) :.: Rep Diag)

instance HasBinaryCoproducts KIND where
  type K l || K r = K (l, r)
  withObCoprod r = r
  lft = Cat @(Corep Fst)
  rgt = Cat @(Corep Snd)
  Cat @p ||| Cat @q = Cat @(Corep Diag :.: (p :**: q))

instance HasBiproducts KIND

instance MonoidalProfunctor Cat where
  one = id
  Cat @p ** Cat @q = Cat @(p :**: q)

-- | Products as monoidal structure.
instance Monoidal KIND

instance Premonoidal KIND where
  type Unit = K ()
  type l ** r = K (UN K l, UN K r)
  withOb2 r = r
  leftUnitor = leftUnitorProd
  leftUnitorInv = leftUnitorProdInv
  rightUnitor = rightUnitorProd
  rightUnitorInv = rightUnitorProdInv
  associator = associatorProd
  associatorInv = associatorProdInv

data family Swap :: (j, k) +-> (k, j)
instance (CategoryOf j, CategoryOf k) => FunctorForRep (Swap :: (j, k) +-> (k, j)) where
  type Swap @ '(a, b) = '(b, a)
  fmap (f1 :**: f2) = f2 :**: f1
instance SymMonoidal KIND where
  swap @(K j) @(K k) = Cat @(Rep Swap :: (j, k) +-> (k, j))

instance Distributive KIND where
  distL @a @b @c = distLProd @a @b @c
  distR @a @b @c = distRProd @a @b @c
  absorbL = snd
  absorbR = fst

-- | A strictified monoidal category as a monoid in Cat.
instance (Monoidal k) => Monoid (K [k]) where
  mempty = Cat @(Rep UnitRep)
  mappend = Cat @(Rep MultRep)

instance (Ob a) => Comonoid (a :: KIND) where
  counit = terminate
  comult = diag
instance (Ob a) => CocommutativeComonoid (a :: KIND)
instance CopyDiscard KIND

type Curry :: (i, j) +-> k -> i +-> (OPPOSITE j, k)
data Curry p a b where
  Curry :: p c '(a, b) -> Curry p '(OP b, c) a
instance (Profunctor (p :: (i, j) +-> k), CategoryOf i, CategoryOf j) => Profunctor (Curry p :: i +-> (OPPOSITE j, k)) where
  dimap (Op l1 :**: l2) r (Curry p) = Curry (dimap l2 (r :**: l1) p) \\ r \\ l2
  r \\ Curry f = r \\ f

type Uncurry :: i +-> (OPPOSITE j, k) -> (i, j) +-> k
data Uncurry p a b where
  Uncurry :: p '(OP b, c) a -> Uncurry p c '(a, b)
instance (Profunctor (p :: i +-> (OPPOSITE j, k)), CategoryOf j, CategoryOf k) => Profunctor (Uncurry p :: (i, j) +-> k) where
  dimap l (r1 :**: r2) (Uncurry p) = Uncurry (dimap (Op r2 :**: l) r1 p)
  r \\ Uncurry f = r \\ f

instance LeftClosed KIND

instance RightClosed KIND where
  type K a ~~> K b = K (OPPOSITE a, b)
  withObExp r = r
  curry (Cat @p) = Cat @(Curry p)
  apply = Cat @(Uncurry Id)
  Cat @p ^^^ Cat @q = Cat @(Op q :**: p)

instance Dialogue KIND where
  type Dual (K a) = K (OPPOSITE a)
  withObDual r = r
  dual (Cat @p) = Cat @(Op p)
  linDist (Cat @p) = Cat @(Rep CombineDual :.: Curry p)
  linDistInv (Cat @p) = Cat @(Uncurry (Rep DistribDual :.: p))

instance StarAutonomous KIND where
  dualInv (Cat @p) = Cat @(UnOp p)

data family CombineDual :: (OPPOSITE j, OPPOSITE k) +-> OPPOSITE (j, k)
instance (CategoryOf j, CategoryOf k) => FunctorForRep (CombineDual :: (OPPOSITE j, OPPOSITE k) +-> OPPOSITE (j, k)) where
  type CombineDual @ '(OP a, OP b) = OP '(a, b)
  fmap (Op l :**: Op r) = Op (l :**: r)

data family DistribDual :: OPPOSITE (j, k) +-> (OPPOSITE j, OPPOSITE k)
instance (CategoryOf j, CategoryOf k) => FunctorForRep (DistribDual :: OPPOSITE (j, k) +-> (OPPOSITE j, OPPOSITE k)) where
  type DistribDual @ OP '(a, b) = '(OP a, OP b)
  fmap (Op (l :**: r)) = Op l :**: Op r

data family DualUnit :: OPPOSITE () +-> ()
instance FunctorForRep (DualUnit :: OPPOSITE () +-> ()) where
  type DualUnit @ OP '() = '()
  fmap (Op Unit) = Unit

data family DualUnitInv :: () +-> OPPOSITE ()
instance FunctorForRep (DualUnitInv :: () +-> OPPOSITE ()) where
  type DualUnitInv @ '() = OP '()
  fmap Unit = Op Unit

instance IsoMix KIND where
  dualUnit = Cat @(Rep DualUnit)
  dualUnitInv = Cat @(Rep DualUnitInv)
  dualityCounit @a = dualityCounitDefault @a

instance CompactClosed KIND where
  distribDual = Cat @(Rep DistribDual)
  dualityUnit @a = dualityUnitDefault @a

data family Succ :: DISCRETE Nat +-> DISCRETE Nat
instance FunctorForRep Succ where
  type Succ @ D n = D (S n)
  fmap Refl = Refl
type NNOUniv :: a +-> x -> x +-> x -> (a, DISCRETE Nat) +-> x
data NNOUniv z s a b where
  NNOZ :: (Ob x) => z x a -> NNOUniv z s x '(a, D Z)
  NNOS :: (s :.: NNOUniv z s) x '(a, D n) -> NNOUniv z s x '(a, D (S n))
instance (Profunctor z, Profunctor s) => Profunctor (NNOUniv z s) where
  dimap l (ra :**: Refl) (NNOZ z) = NNOZ (dimap l ra z) \\ l
  dimap l (ra :**: Refl) (NNOS s) = NNOS (dimap l (ra :**: Refl) s) \\ s
  r \\ NNOZ z = r \\ z
  r \\ NNOS s = r \\ s
instance HasParamNNO KIND where
  type NNO = K (DISCRETE Nat)
  zero = Cat @(Rep (Constant (D Z)))
  succ = Cat @(Rep Succ)
  nnoUniv (Cat @z) (Cat @s) = Cat @(NNOUniv z s)

instance (MonoidalAction (t :: (KIND, KIND) +-> KIND)) => Costrong t Cat where
  coact @u = coactCC @t @u

instance Costrong Rev.RightTensor Cat where
  coact @(Rev.R u) = trace @Cat @u

instance TracedMonoidal KIND

instance Semicartesian KIND
instance Cartesian KIND
