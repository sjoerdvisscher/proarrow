-- | Ordered linear contexts. A binder names an occurrence by its position.
module Examples.Duploid.Binding where

import Data.Kind (Type)
import Examples.Duploid.Adjunction (Command, Term (..), compile)
import Proarrow.Category.Instance.Duploid (DUPLOID, Duploid, IsPN (..), SDuploidObj (..), (•), (◦))

type D s = DUPLOID (Command s)

type family Append (xs :: [k]) (ys :: [k]) :: [k] where
  Append '[] ys = ys
  Append (x ': xs) ys = x ': Append xs ys

data Pick (a :: k) (xs :: [k]) (rest :: [k]) where
  Here :: Pick a (a ': xs) xs
  There :: Pick a xs rest -> Pick a (b ': xs) (b ': rest)

data family Ports s (xs :: [D s]) (ys :: [D s]) :: Type

data Open s (xs :: [D s]) (ys :: [D s]) where
  Single :: Duploid x y -> Open s '[x] '[y]
  Primitive :: Ports s xs ys -> Open s xs ys
  -- Keep the cut tree wherever the unary adjunction gives no reduction.
  Residual :: SDuploidObj a -> Producer s xs ys a -> Consumer s us vs a -> Open s (Append xs us) (Append ys vs)

data Producer s xs ys (a :: D s) where
  Mu :: Pick a outputs ys -> Open s xs outputs -> Producer s xs ys a

data Consumer s xs ys (a :: D s) where
  MuTilde :: Pick a inputs xs -> Open s inputs ys -> Consumer s xs ys a

cut
  :: forall s xs ys us vs a. (IsPN a) => Producer s xs ys a -> Consumer s us vs a -> Open s (Append xs us) (Append ys vs)
cut (Mu Here (Single f)) (MuTilde Here (Single g)) = case pn @a of
  SP -> Single (g • f)
  SN -> Single (g ◦ f)
cut p c = Residual (pn @a) p c

-- Translate every internal cut through the binders. Only the leaves
-- use the original compiler.
bindTerm :: Term s x y -> Open s '[x] '[y]
bindTerm (ThenP f g) = cut (Mu Here (bindTerm f)) (MuTilde Here (bindTerm g))
bindTerm (ThenN f g) = cut (Mu Here (bindTerm f)) (MuTilde Here (bindTerm g))
bindTerm t = Single (compile t)
