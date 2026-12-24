-- | Ordinary composition of sequents in the collage of their profunctor.
module Proarrow.Tools.SMC.Internal.Collage where

import Proarrow.Category.Instance.Collage qualified as Col
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..))
import Proarrow.Core (Profunctor, Promonad ((.)), type (+->))
import Proarrow.Profunctor.Instance.Restricted (Restricted (..))
import Proarrow.Tools.SMC.Internal.Syntax (Model, SIDE (..), Target)
import Proarrow.Tools.SMC.Internal.Term
  ( Assemble (..)
  , Coexpr
  , Expr
  , Interface
  , Judgement (..)
  , ObjectOf
  , Open
  , Sequent
  , Single
  )

-- | Interpret a whole context as one object of the collage.
type Endpoint (g :: Interface p s) = AtSide p s (ObjectOf g)

type AtSide
  :: forall {v} {c} {cc :: c +-> c} {vv :: v +-> v}. forall (p :: Model cc vv) -> forall s -> Target v c s -> Col.COLLAGE p
type family AtSide p s x where
  AtSide p P x = Col.L (KL x)
  AtSide p N x = Col.R (KL x)

-- | Forget the port labels at the boundary with the underlying category.
-- Values and stacks can enter the collage without a Profunctor instance for p.
class AsCollage (g :: Interface p i) (d :: Interface p o) where
  toCollage :: Judgement p depth g d -> Col.Collage (Endpoint g) (Endpoint d)
  fromCollage :: Col.Collage (Endpoint g) (Endpoint d) -> Judgement p depth g d

instance AsCollage (g :: Interface p P) (h :: Interface p P) where
  toCollage (Sequent f) = Col.InL (Kleisli f)
  fromCollage (Col.InL (Kleisli f)) = Sequent f

instance AsCollage (g :: Interface p P) (d :: Interface p N) where
  toCollage (Sequent (Restricted f)) = Col.L2R f
  fromCollage (Col.L2R f) = Sequent (Restricted f)

instance AsCollage (d :: Interface p N) (e :: Interface p N) where
  toCollage (Sequent k) = Col.InR (Kleisli k)
  fromCollage (Col.InR (Kleisli k)) = Sequent k

-- | Compose at a common interface, including a single shared focus.
{-# INLINE plug #-}
plug
  :: (Profunctor p, AsCollage g x, AsCollage x d, AsCollage g d)
  => Judgement p depth g x
  -> Judgement p depth x d
  -> Judgement p depth g d
plug f k = fromCollage (toCollage k . toCollage f)

infixl 1 |>
infixr 1 <|

-- Both notations accept tuples of terms at the source and tuples of
-- stacks at the target. The two sides share one focused formula.
type Connect p depth f k g d a =
  ( Profunctor p
  , AsCollage (Open g) (Single a)
  , AsCollage (Single a) (Open d)
  , AsCollage (Open g) (Open d)
  , Assemble p P depth f (Expr @p depth g a)
  , Assemble p N depth k (Coexpr @p depth d a)
  )

-- | Compose at a single formula, from left to right.
{-# INLINE (|>) #-}
(|>) :: forall p f k depth g d a. (Connect p depth f k g d a) => f -> k -> Sequent p depth g d
f |> k = plug (assemble @p @P @depth f) (assemble @p @N @depth k)

-- | Compose at a single formula, in the order of categorical composition.
{-# INLINE (<|) #-}
(<|) :: (Connect p depth f k g d a) => k -> f -> Sequent p depth g d
k <| f = f |> k
