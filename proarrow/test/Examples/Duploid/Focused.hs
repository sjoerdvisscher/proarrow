{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The structural dialogue fragment interpreted directly in eta-long
-- focused terms. Only the smart constructors below produce arrows.
module Examples.Duploid.Focused (Syntax, NoArrows, direct) where

import Examples.Duploid.Hereditary (Call (..), Term (..), compose)
import GHC.TypeLits (Symbol)
import Proarrow.Category.Instance.Free (FREE, Free, fold)
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DialogueStructures)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), dimapDefault, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Profunctor.Representable (Rep)
import Proarrow.Tools.Diagrams.Dot (SymRefl (..))
import Prelude hiding (fmap, id, (**), (.))
import Prelude qualified as P

type data Formula = Atom Symbol | I | Pair Formula Formula | D Formula

-- Expand a block of input variables at the requested type. In particular
-- a consumer k is represented by the binder which sends its inputs to k.
class Expand (a :: Formula) where
  width :: Int
  expand :: (Int -> v) -> [Term v]

instance Expand (Atom s) where
  width = 1
  expand name = [Use (name 0)]
instance Expand I where
  width = 0
  expand _ = []
instance (Expand a, Expand b) => Expand (Pair a b) where
  width = width @a + width @b
  expand name = expand @a name ++ expand @b (\i -> name (width @a + i))
instance (Expand a) => Expand (D a) where
  width = 1
  expand name = [Bind (width @a) (Call (Right (name 0)) (expand @a Left))]

data Focused (a :: Formula) (b :: Formula) where
  Normal :: (Expand a, Expand b) => [Term Int] -> Focused a b

terms :: Focused a b -> [Term Int]
terms (Normal xs) = xs

-- Unit and association have disappeared in the flattened context.
unchanged :: forall a b. (Expand a, Expand b) => Focused a b
unchanged = Normal (expand @a id)

instance CategoryOf Formula where
  type (~>) = Focused
  type Ob a = Expand a
instance Profunctor Focused where
  dimap = dimapDefault
  r \\ Normal _ = r
instance Promonad Focused where
  id = unchanged
  Normal g . Normal f = case compose f g of
    Just h -> Normal h
    Nothing -> error "invalid slot or binder arity in focused composition"

instance MonoidalProfunctor Focused where
  one = unchanged
  (Normal f :: Focused a b) ** Normal g =
    Normal (f ++ map (P.fmap (+ width @a)) g)
instance Monoidal Formula where
  type Unit = I
  type a ** b = Pair a b
  withOb2 r = r
  leftUnitor = unchanged
  leftUnitorInv = unchanged
  rightUnitor = unchanged
  rightUnitorInv = unchanged
  associator = unchanged
  associatorInv = unchanged
instance SymMonoidal Formula where
  swap @a @b = Normal (expand @b (+ width @a) ++ expand @a id)

instance Dialogue Formula where
  type Dual a = D a
  withObDual r = r

  -- A pairing is a command under a zero-argument binder. Replace
  -- that binder by one binding the final block of free inputs.
  curryDual @a @b (Normal [Bind 0 body]) = Normal [Bind (width @b) (P.fmap bind body)]
    where
      bind (Right i)
        | i < width @a = Right i
        | otherwise = Left (i - width @a)
      bind (Left _) = error "bound variable in an empty context"
  curryDual _ = error "expected a focused pairing"
  applyDual @a = Normal [Bind 0 (Call (Right 0) (expand @a (\i -> Right (i + 1))))]

-- Only object generators. The empty signature prevents an opaque arrow
-- from entering the structural normaliser.
data NoArrows (a :: Symbol) (b :: Symbol)
type Syntax = FREE DialogueStructures NoArrows

data family AsTerm :: Symbol +-> Formula
instance FunctorForRep AsTerm where
  type AsTerm @ s = Atom s
  fmap SymRefl = id

direct :: Free (a :: Syntax) b -> [Term Int]
direct f = terms (fold @DialogueStructures @(Rep AsTerm) (\case {}) f)
