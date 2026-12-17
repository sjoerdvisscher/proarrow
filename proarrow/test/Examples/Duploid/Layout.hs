-- | Addressed port layouts shared by game and IsoMix net readback.
module Examples.Duploid.Layout (Layout (..), Partition (..), partitionInputs) where

import Data.Proxy (Proxy)
import Examples.Duploid.Typed
import GHC.TypeLits (KnownSymbol)
import Proarrow.Category.Instance.Free (FREE (..))
import Proarrow.Category.Monoidal (Unit, type (**))
import Proarrow.Category.Monoidal.Dialogue (Dual)
import Proarrow.Core (Ob)
import Prelude (Bool)

data Layout v (a :: Tree cs) where
  Empty :: Layout v Unit
  Label :: (KnownSymbol s) => v -> Proxy s -> Layout v (EMB s)
  Neg :: (Ob a) => v -> Layout v a -> Layout v (Dual a)
  Pair :: (Ob a, Ob b) => Layout v a -> Layout v b -> Layout v (a ** b)

-- Each input occurrence contributes one choice. Packing results only
-- records whether either child has become empty.
data Partition v a where
  Partition :: (Ob x, Ob y) => Layout v x -> Layout v y -> Split a x y -> Partition v a

data PrunedPair v a b where
  PrunedPair :: (Ob x) => Layout v x -> Merge a b x -> PrunedPair v a b

portSize :: (Ob x) => Layout v x -> Size x
portSize Empty = EmptyBlock
portSize Label{} = Nonempty
portSize Neg{} = Nonempty
portSize Pair{} = Nonempty

packPair :: (Ob a, Ob b) => Layout v a -> Layout v b -> PrunedPair v a b
packPair a b = case joinBlocks (portSize a) (portSize b) of
  Joined _ SkipL -> PrunedPair b SkipL
  Joined _ SkipR -> PrunedPair a SkipR
  Joined _ Keep -> PrunedPair (Pair a b) Keep

partitionInputs :: forall a v. (Ob a) => (v -> Bool) -> Layout v a -> Partition v a
partitionInputs choose (Pair a b) =
  case (partitionInputs choose a, partitionInputs choose b) of
    (Partition x y f, Partition z w g) -> case (packPair x z, packPair y w) of
      (PrunedPair l h, PrunedPair r k) -> Partition l r (Branch f g h k)
partitionInputs _ Empty = Partition Empty Empty Zero
partitionInputs choose a@(Label m _) = if choose m then Partition a Empty L else Partition Empty a R
partitionInputs choose a@(Neg m _) = if choose m then Partition a Empty L else Partition Empty a R
