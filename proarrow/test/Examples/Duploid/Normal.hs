{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Dialogue operations directly on intrinsic normal forms.
module Examples.Duploid.Normal (Forms (..), NF (..), Form (..), command, Polar, Positive, Negative, Boundary, bind, body, generator, same) where

import Data.Kind (Type)
import Examples.Duploid.Focused (Syntax)
import Examples.Duploid.Substitution (Adjacent (..), Packed (..), beside, clean, compose, flipSplit, pack)
import Examples.Duploid.Typed
import GHC.TypeLits (KnownSymbol)
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..), IsPN (..), Neg, Pos)
import Proarrow.Category.Instance.Free (FREE (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..), UnitF, type (**!))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DualF, Pole (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), UN, WrappedOb, dimapDefault, type (+->))
import Prelude hiding (id, (**), (.))

apart :: (Ob a, Ob b) => Split x a Unit -> Split y b Unit -> Split (x ** y) a b
apart i j = Branch i (flipSplit j) (skipRight (fst (sizes i))) SkipL

tensor :: (Ob a, Ob b) => Term sig x a -> Term sig y b -> Term sig (x ** y) (a ** b)
tensor f g = case (pack f, pack g) of
  (Packed i l, Packed j r) -> Together (apart i j) l r

class (Ob x) => Form (x :: Syntax) where
  eta :: Term sig x x

instance Form UnitF where
  eta = Trivial Zero
instance (KnownSymbol s) => Form (EMB s) where
  eta = Variable L
instance (Form a, Form b) => Form (a **! b) where
  eta = tensor (eta @a) (eta @b)
instance (Form a) => Form (DualF a) where
  eta = case pack (eta @a) of
    Packed i v -> MuTilde Bound (apart L i) v

-- Unit insertion and removal act on the free part of the outer split.
change :: (Ob y) => (forall l r. Split x l r -> Split y l r) -> Term sig x a -> Term sig y a
change f (Variable p) = Variable (f p)
change f (Trivial p) = Trivial (f p)
change f (Together p l r) = Together (f p) l r
change f (MuTilde hd (Branch p q h k) v) = MuTilde hd (Branch (f p) q h k) v

type data Forms (sig :: Syntax -> Type) = Fm Syntax
data NF (a :: Forms sig) (b :: Forms sig) where
  NF :: (Form x, Form y) => Term sig x y -> NF (Fm x :: Forms sig) (Fm y)

instance CategoryOf (Forms sig) where
  type (~>) = NF
  type Ob a = (WrappedOb Fm a, Form (UN Fm a))
instance Profunctor (NF :: Forms sig +-> Forms sig) where
  dimap = dimapDefault
  r \\ NF{} = r
instance Promonad (NF :: Forms sig +-> Forms sig) where
  id @(Fm x) = NF (eta @x)
  NF g . NF f = NF (compose f g)
instance MonoidalProfunctor (NF :: Forms sig +-> Forms sig) where
  one = id
  NF f ** NF g = NF (tensor f g)
instance Monoidal (Forms sig) where
  type Unit = Fm Unit
  type a ** b = Fm (UN Fm a ** UN Fm b)
  withOb2 @(Fm _) @(Fm _) r = r
  leftUnitor @(Fm x) = NF (change (\p -> case sizes p of (l, r) -> withSize l $ withSize r $ Branch Zero p SkipL SkipL) (eta @x))
  leftUnitorInv @(Fm x) = NF (change (\(Branch Zero p SkipL SkipL) -> p) (eta @(Unit ** x)))
  rightUnitor @(Fm x) = NF (change addRight (eta @x))
  rightUnitorInv @(Fm x) = NF (change dropRight (eta @(x ** Unit)))
  associator @(Fm a) @(Fm b) @(Fm c) = case (pack (eta @a), pack (eta @b), pack (eta @c)) of
    (Packed i x, Packed j y, Packed k z) -> case beside (fst (clean j)) (fst (clean k)) of
      Adjacent m p -> NF (Together (Branch (apart i j) (flipSplit k) (skipRight (fst (sizes i))) m) x (Together p y z))
  associatorInv @(Fm a) @(Fm b) @(Fm c) = case (pack (eta @a), pack (eta @b), pack (eta @c)) of
    (Packed i x, Packed j y, Packed k z) -> case beside (fst (clean i)) (fst (clean j)) of
      Adjacent m p -> NF (Together (Branch i (apart j k) m SkipL) (Together p x y) z)
instance SymMonoidal (Forms sig) where
  swap @(Fm a) @(Fm b) = case (pack (eta @a), pack (eta @b)) of
    (Packed i x, Packed j y) -> NF (Together (flipSplit (apart i j)) y x)
instance Dialogue (Forms sig) where
  type Dual a = Fm (Dual (UN Fm a))
  withObDual @(Fm _) r = r
  applyDual @(Fm a) = case pack (eta @a) of
    Packed i v -> NF (MuTilde Bound (addRight (apart L i)) v)
  curryDual @(Fm _) @(Fm _) (NF c) = NF (abstract c)

command :: forall a sig. (Form a) => sig a -> NF (Fm a :: Forms sig) (Fm (Dual Unit))
command e = case pack (eta @a) of
  Packed i v -> NF (MuTilde (Named e) (addRight (flipSplit i)) v)

-- The two endpoints determine the single input block of a command.
-- A negative source or a positive target contributes a consumer.
type Polar sig = DUPLOID (Pole @(Forms sig))
type Positive sig a = P (Fm a) :: Polar sig
type Negative sig a = N (OP (Fm a)) :: Polar sig
type Boundary (x :: Polar sig) (y :: Polar sig) = UN Fm (Pos x) ** UN Fm (UN OP (Neg y))

-- A command already has the result type expected by the pole.
bind :: forall {sig} (x :: Polar sig) y. (Ob x, Ob y) => Body sig (Boundary x y) -> Duploid x y
bind c = withPosOb @x $ withNegOb @y $ Duploid (Pole (NF c))

body :: Duploid (x :: Polar sig) y -> Body sig (Boundary x y)
body (Duploid (Pole (NF c))) = c

generator :: forall {sig} (x :: Polar sig) y. (Ob x, Ob y) => sig (Boundary x y) -> Duploid x y
generator e = withPosOb @x $ withNegOb @y $ Duploid (Pole (command e))

same :: Match sig -> Duploid (x :: Polar sig) y -> Duploid x y -> Bool
same match f g = equal match (body f) (body g)
