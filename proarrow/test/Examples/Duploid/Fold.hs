{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Strict interpretation of intrinsic forms and their induced duploid.
module Examples.Duploid.Fold (Assignment, term, command, arrow, At, cut) where

import Examples.Duploid.Focused (Syntax)
import Examples.Duploid.Normal (Forms (..), NF (..), Polar, body)
import Examples.Duploid.Typed
import GHC.TypeLits (Symbol)
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..), IsPN (..), Neg, Pos, SDuploidObj (..))
import Proarrow.Category.Instance.Free (Lower, withLowerOb)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), swapInner)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..))
import Proarrow.Core (CategoryOf (..), Promonad (..), UN, obj, type (+->))
import Proarrow.Profunctor.Representable (Representable)
import Prelude (($), type (~))

type Assignment (f :: Symbol +-> k) sig =
  forall (a :: Syntax). (Ob a) => sig a -> Lower f a ~> (Dual Unit :: k)

-- Interpret the stable partition in the target. Each branch groups
-- the two left outputs together and the two right outputs together.
route
  :: forall {k} (f :: Symbol +-> k) (x :: Syntax) l r
   . (Dialogue k, Representable f)
  => Split x l r -> Lower f x ~> (Lower f l ** Lower f r)
route Zero = leftUnitorInv
route (L @a) = withLowerOb @f @a rightUnitorInv
route (R @a) = withLowerOb @f @a leftUnitorInv
route (Branch @a @b @c @d p q h i) =
  withLowerOb @f @a $
    withLowerOb @f @b $
      withLowerOb @f @c $
        withLowerOb @f @d $
          (join h ** join i) . swapInner @(Lower f a) @(Lower f b) @(Lower f c) @(Lower f d) . (route @f p ** route @f q)
  where
    join :: forall u v w. (Ob (Lower f u), Ob (Lower f v)) => Merge u v w -> (Lower f u ** Lower f v) ~> Lower f w
    join SkipL = leftUnitor
    join SkipR = rightUnitor
    join Keep = withOb2 @k @(Lower f u) @(Lower f v) id

term
  :: forall {k} (f :: Symbol +-> k) sig x a
   . (Dialogue k, Representable f)
  => Assignment f sig -> Term sig x a -> Lower f x ~> Lower f a
term _ (Variable p) = withLowerOb @f @a (rightUnitor . route @f p)
term _ (Trivial p) = rightUnitor . route @f p
term assign (Together p l r) = (term @f assign l ** term @f assign r) . route @f p
term assign (MuTilde @_ @b @t @r hd p v) =
  withLowerOb @f @x $
    withLowerOb @f @b $
      curryDual @k @(Lower f x) @(Lower f b) $ case hd of
        Bound ->
          withLowerOb @f @t $
            withObDual @k @(Lower f t) $
              applyDual @k @(Lower f t) . (obj @(Dual (Lower f t)) ** term @f assign v) . route @f p
        Named e -> withLowerOb @f @r $ assign e . term @f assign v . leftUnitor . route @f p

command
  :: forall {k} (f :: Symbol +-> k) sig x
   . (Dialogue k, Representable f)
  => Assignment f sig -> Body sig x -> Lower f x ~> (Dual Unit :: k)
command = term @f

arrow
  :: forall {k} (f :: Symbol +-> k) sig x a
   . (Dialogue k, Representable f)
  => Assignment f sig -> NF (Fm x :: Forms sig) (Fm a) -> Lower f x ~> Lower f a
arrow assign (NF v) = term @f assign v

type family At (f :: Symbol +-> k) (x :: Polar sig) :: DUPLOID (Pole @k) where
  At f (P (Fm a)) = P (Lower f a)
  At f (N (OP (Fm a))) = N (OP (Lower f a))

-- Lowering commutes with the two boundary projections since it
-- preserves Dual. Recover both equalities by inspecting the polarity.
endpoint
  :: forall {k} (f :: Symbol +-> k) {sig} (x :: Polar sig) r
   . (Dialogue k, Representable f, Ob x)
  => ( ( Ob (At f x)
       , Pos (At f x) ~ Lower f (UN Fm (Pos x))
       , Neg (At f x) ~ OP (Lower f (UN Fm (UN OP (Neg x))))
       )
       => r
     )
  -> r
endpoint r = case pn @x of
  SP @(Fm a) -> withLowerOb @f @a r
  SN @(OP (Fm a)) -> withLowerOb @f @a r

cut
  :: forall {k} (f :: Symbol +-> k) sig (x :: Polar sig) y
   . (Dialogue k, Representable f)
  => Assignment f sig -> Duploid x y -> Duploid (At f x) (At f y)
cut assign t@Duploid{} =
  endpoint @f @x $
    endpoint @f @y $
      withPosOb @(At f x) $
        withNegOb @(At f y) $
          Duploid (Pole (command @f assign (body t)))
