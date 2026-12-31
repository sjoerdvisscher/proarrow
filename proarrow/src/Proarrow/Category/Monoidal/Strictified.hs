{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | The strictification of a monoidal category: objects are /lists/ of objects of @k@, tensoring is
-- list concatenation, and a morphism @as ~> bs@ is a @'Fold' as ~> 'Fold' bs@ in @k@ (the
-- 'Strictified' arrow). Unitors and associators become identities, which makes composing long
-- tensor expressions, string diagrams in particular, much more convenient.
module Proarrow.Category.Monoidal.Strictified
  ( -- * Lists of objects
    type (++)
  , IsList (..)
  , Obs
  , withObs
  , withIsListOf
  , Fold
  , fold
  , withObFold

    -- * The strictified category
  , Strictified (Identity, Str, unStr)
  , (==)
  , singleton
  , obj1
  , concatMany
  , splitMany
  , swap2

    -- * Folding and splitting
  , concatFold
  , splitFold
  , foldAppendCase
  , splitThen
  , thenConcat
  ) where

import Data.Kind (Constraint)
import Prelude (($), type (~))

import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , Strictly
  , SymMonoidal (..)
  , associatorDefault
  )
import Proarrow.Core (CAT, CategoryOf (..), Ob', Obj, Profunctor (..), Promonad (..), dimapDefault, obj)
import Proarrow.Object (ListOf (..), type (++))

infixl 7 ==

(==) :: (CategoryOf k) => ((a :: k) ~> b) -> (b ~> c) -> a ~> c
f == g = g . f

type IsList :: forall {k}. [k] -> Constraint
class (CategoryOf k, Obs as, Strictly as) => IsList (as :: [k]) where
  listCase
    :: ((as ~ '[]) => r)
    -> (forall a. (Ob a, as ~ '[a]) => r)
    -> (forall b bs c cs. (Ob b, Ob bs, Ob cs, as ~ (b ': bs), bs ~ (c ': cs)) => r)
    -> r
  sList :: ListOf Ob' as
  withIsList2 :: (IsList bs) => ((IsList (as ++ bs)) => r) -> r
  swap1 :: (Ob b, SymMonoidal k) => as ++ '[b] ~> b ': as
  swap1Inv :: (Ob b, SymMonoidal k) => b ': as ~> as ++ '[b]
  swap' :: (IsList (bs :: [k]), SymMonoidal k) => as ++ bs ~> bs ++ as
instance (CategoryOf k) => IsList ('[] :: [k]) where
  listCase n _ _ = n
  sList = Nil
  withIsList2 r = r
  swap1 = id
  swap1Inv = id
  swap' = id
instance (Ob (a :: k), CategoryOf k) => IsList '[a] where
  listCase _ s _ = s
  sList = Cons Nil
  withIsList2 @bs r = listCase @bs r r r
  swap1 @b = Str (swap @k @a @b)
  swap1Inv @b = Str (swap @k @b @a)
  swap' @bs = swap1Inv @bs @a
instance (Ob (a1 :: k), IsList (a2 ': as), IsList as) => IsList (a1 ': a2 ': as) where
  listCase _ _ c = c
  sList = Cons (sList @(a2 ': as))
  withIsList2 @bs r = withIsList2 @(a2 ': as) @bs $ withIsList2 @as @bs r
  swap1 @b = case swap1 @(a2 ': as) @b of f -> (Str @[a1, b] @[b, a1] (swap @_ @a1 @b) ** obj @(a2 ': as)) . (obj @'[a1] ** f)
  swap1Inv @b = case swap1Inv @(a2 ': as) @b of f -> (obj @'[a1] ** f) . (Str @[b, a1] @[a1, b] (swap @_ @b @a1) ** obj @(a2 ': as))
  swap' @bs = case swap' @(a2 ': as) @bs of
    f -> associator @_ @bs @'[a1] @(a2 ': as) . (swap1Inv @bs @a1 ** obj @(a2 ': as)) . (obj @'[a1] ** f)

type family Fold (as :: [k]) :: k where
  Fold ('[] :: [k]) = Unit :: k
  Fold '[a] = a
  Fold (a ': as) = a ** Fold as

fold :: forall {k} (as :: [k]). (Monoidal k, Ob as) => Obj (Fold as)
fold = listCase @as one obj \ @b @bs -> obj @b ** fold @bs

withObFold :: forall {k} (as :: [k]) r. (Monoidal k, Ob as) => ((Ob (Fold as)) => r) -> r
withObFold r = listCase @as r r \ @b @bs -> withObFold @bs $ withOb2 @k @b @(Fold bs) r

type family Obs (as :: [k]) :: Constraint where
  Obs '[] = ()
  Obs (a ': as) = (Ob a, Obs as)

withObs :: forall {k} (as :: [k]) r. (Monoidal k, Ob as) => ((Obs as) => r) -> r
withObs r = listCase @as r r \ @_ @bs -> withObs @bs r

concatFold
  :: forall {k} (as :: [k]) (bs :: [k])
   . (Ob as, Ob bs, Monoidal k)
  => Fold as ** Fold bs ~> Fold (as ++ bs)
concatFold =
  let fbs = fold @bs
      h :: forall (cs :: [k]) r. (Ob cs) => ((Ob (Fold cs)) => Fold cs ** Fold bs ~> Fold (cs ++ bs) -> r) -> r
      h k =
        listCase @cs
          (k leftUnitor)
          (\ @c -> k $ listCase @bs rightUnitor (withObFold @(c ': bs) id) (withObFold @(c ': bs) id))
          (\ @c @cs' -> h @cs' \cbs -> withOb2 @k @c @(Fold cs') $ k $ (obj @c ** cbs) . associator @_ @c @(Fold cs') @(Fold bs))
          \\ fbs
  in h @as id

splitFold
  :: forall {k} (as :: [k]) (bs :: [k])
   . (Ob as, Ob bs, Monoidal k)
  => Fold (as ++ bs) ~> (Fold as ** Fold bs)
splitFold =
  let fbs = fold @bs
      h :: forall (cs :: [k]) r. (Ob cs) => ((Ob (Fold cs)) => Fold (cs ++ bs) ~> Fold cs ** Fold bs -> r) -> r
      h k =
        listCase @cs
          (k leftUnitorInv)
          (\ @c -> k $ listCase @bs rightUnitorInv (withObFold @(c ': bs) id) (withObFold @(c ': bs) id))
          (\ @c @cs' -> h @cs' \cbs -> withOb2 @k @c @(Fold cs') $ k $ associatorInv @_ @c @(Fold cs') @(Fold bs) . (obj @c ** cbs))
          \\ fbs
  in h @as id

-- | Whether @Fold (as ++ bs)@ already is @Fold as ** Fold bs@: when @as@ is one object and @bs@
-- is not empty.
foldAppendCase
  :: forall {k} (as :: [k]) (bs :: [k]) r
   . (Ob as, Ob bs, Monoidal k)
  => ((Fold (as ++ bs) ~ (Fold as ** Fold bs)) => r) -> r -> r
foldAppendCase yes no = listCase @as no (listCase @bs no yes yes) no

-- | Precompose 'splitFold', unless it is the identity.
splitThen
  :: forall {k} (as :: [k]) (bs :: [k]) x
   . (Ob as, Ob bs, Monoidal k)
  => (Fold as ** Fold bs ~> x) -> Fold (as ++ bs) ~> x
splitThen h = foldAppendCase @as @bs h (h . splitFold @as @bs)

-- | Postcompose 'concatFold', unless it is the identity.
thenConcat
  :: forall {k} (as :: [k]) (bs :: [k]) x
   . (Ob as, Ob bs, Monoidal k)
  => (x ~> Fold as ** Fold bs) -> x ~> Fold (as ++ bs)
thenConcat h = foldAppendCase @as @bs h (concatFold @as @bs . h)

-- | The class from the list of its elements.
withIsListOf
  :: forall {k} (c :: k -> Constraint) (as :: [k]) r
   . (CategoryOf k, forall x. (c x) => Ob' x) => ListOf c as -> ((IsList as) => r) -> r
withIsListOf Nil r = r
withIsListOf (Cons @x @rest rest) r = withIsListOf rest (withIsList2 @'[x] @rest r)

type Strictified :: CAT [k]

-- | Recorded identities avoid redundant composition and tensoring with the
-- empty identity. 'Str' remains a total view of the underlying morphism.
data Strictified as bs where
  Identity :: forall {k} (as :: [k]). (Monoidal k, Ob as) => Strictified as as
  Morphism :: (Ob as, Ob bs) => (Fold as ~> Fold bs) -> Strictified as bs

-- | Compatibility view: matching 'Str' also exposes a recorded identity as the
-- underlying identity. Constructing 'Str' keeps an arbitrary arrow opaque.
pattern Str :: forall {k} (as :: [k]) bs. () => (Ob as, Ob bs) => (Fold as ~> Fold bs) -> Strictified as bs
pattern Str{unStr} <- (materialize -> Morphism unStr)
  where
    Str f = Morphism f

{-# COMPLETE Str #-}

materialize :: forall {k} (as :: [k]) bs. Strictified as bs -> Strictified as bs
materialize Identity = withObFold @as (Morphism id)
materialize f@Morphism{} = f

singleton :: (CategoryOf k) => (a :: k) ~> b -> '[a] ~> '[b]
singleton a = Str a \\ a

obj1 :: forall {k} (a :: k). (Monoidal k, Ob a) => Obj '[a]
obj1 = obj @'[a]

concatMany :: forall {k} (as :: [k]). (Ob as, Monoidal k) => as ~> '[Fold as]
concatMany = withObFold @as (Str id)

splitMany :: forall {k} (as :: [k]). (Ob as, Monoidal k) => '[Fold as] ~> as
splitMany = withObFold @as (Str id)

instance (Monoidal k) => Profunctor (Strictified :: CAT [k]) where
  dimap = dimapDefault
  r \\ Identity = r
  r \\ Morphism{} = r

instance (Monoidal k) => Promonad (Strictified :: CAT [k]) where
  id = Identity
  Identity . g = g
  f . Identity = f
  Morphism f . Morphism g = Morphism (f . g)

-- | The strictified monoidal category, making the unitors and associators identities.
instance (Monoidal k) => CategoryOf [k] where
  type (~>) = Strictified
  type Ob as = IsList as

instance (Monoidal k) => MonoidalProfunctor (Strictified :: CAT [k]) where
  one = id
  Identity @as ** Identity @cs = withIsList2 @as @cs Identity
  i@(Identity @as) ** g@Morphism{} = listCase @as g (tensor i g) (tensor i g)
  f@Morphism{} ** i@(Identity @cs) = listCase @cs f (tensor f i) (tensor f i)
  f@Morphism{} ** g@Morphism{} = tensor f g

tensor
  :: forall {k} (as :: [k]) bs cs ds
   . (Monoidal k) => Strictified as bs -> Strictified cs ds -> Strictified (as ++ cs) (bs ++ ds)
tensor (Str f) (Str g) =
  withOb2 @[k] @as @cs $
    withOb2 @[k] @bs @ds $
      Str (thenConcat @bs @ds (splitThen @as @cs (f ** g)))

-- | List concatenation as monoidal tensor.
instance (Monoidal k) => Monoidal [k]

instance (Monoidal k) => Premonoidal [k] where
  type Unit = '[]
  type as ** bs = as ++ bs
  withOb2 @as @bs r = withIsList2 @as @bs r
  associator @as @bs @cs = associatorDefault @as @bs @cs
  associatorInv @as @bs @cs = associatorDefault @as @bs @cs

instance (SymMonoidal k) => SymMonoidal [k] where
  swap @as @bs = swap' @as @bs

swap2 :: forall {k} (a :: k) (b :: k). (SymMonoidal k, Ob a, Ob b) => '[a, b] ~> '[b, a]
swap2 = swap @[k] @'[a] @'[b]
