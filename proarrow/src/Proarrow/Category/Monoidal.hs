{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Monoidal categories, as kinds with a tensor: 'Premonoidal' provides 'Unit', the tensor @('**')@,
-- and the unitor and associator isomorphisms; 'SymMonoidal' adds the symmetry 'swap'. A
-- 'MonoidalProfunctor' is a lax monoidal profunctor with 'one' and a value-level @('**')@, and a
-- category is 'Monoidal' if and only if its hom-profunctor is.
module Proarrow.Category.Monoidal where

import Data.Kind (Constraint)
import Data.Type.Nat (Nat (..), SNat (..), SNatI, snat)
import Prelude (Show, ($), type (~))
import Prelude qualified as P

import Type.Reflection (SomeTypeRep (..), typeRep)

import Proarrow.Category.Instance.Free
  ( Elem
  , Elems
  , FREE (..)
  , Free (..)
  , FreeChild (..)
  , HasStructure (..)
  , IsFreeOb (..)
  , Lower
  , WithShow
  , checkFree
  , freeObjectPair
  , fromAll
  , withLowerOb
  )
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Instance.Product (Fst, Snd, (:**:) (..))
import Proarrow.Category.Instance.Unit qualified as U
import Proarrow.Core
  ( CAT
  , CategoryOf (..)
  , Kind
  , Obj
  , Profunctor (..)
  , Promonad (..)
  , UN
  , obj
  , src
  , tgt
  , type (+->)
  )
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Object (SomeOf (..))
import Proarrow.Optic (PIso, iso)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), corepUniv)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Identity qualified as Id
import Proarrow.Profunctor.Representable (CorepStar (..), Rep, RepCostar (..), Representable (..), repUniv)
import Proarrow.Tools.Laws (Inverses (..), Law (..), Laws (..), ProLaw (..), ProLaws (..), inverses, (=:=), (===))

infixl 8 **
infixl 7 ==

-- | Unital, associative pairing natural in all maps of both endpoint
-- categories. For representable profunctors this gives a lax monoidal
-- functor, and for corepresentable profunctors an oplax monoidal functor.
-- For a promonad, naturality concerns base maps. Lifting the tensor to
-- the Kleisli category additionally requires interchange with composition.
type MonoidalProfunctor :: forall {j} {k}. j +-> k -> Constraint
class (Monoidal j, Monoidal k, Profunctor p) => MonoidalProfunctor (p :: j +-> k) where
  one :: p Unit Unit
  (**) :: p x1 x2 -> p y1 y2 -> p (x1 ** y1) (x2 ** y2)

-- | The tensor preserves promonad identities and composition. In particular
-- independent effects can run in either order. These are the additional
-- laws needed for the Kleisli tensor, beyond naturality in base maps.
--
-- @
-- one = id
-- id ** id = id
-- (g . f) ** (k . h) = (g ** k) . (f ** h)
-- @
type CommutativePromonad :: forall {k}. CAT k -> Constraint
class (Promonad p, MonoidalProfunctor p) => CommutativePromonad p

instance (Monoidal k) => CommutativePromonad (Id.Id :: CAT k)
instance (CommutativePromonad p) => CommutativePromonad (Op p)

-- Split interchange into functoriality in each slot and the two
-- factorisations of a pair. This needs at most three generated arrows.
instance ProLaws CommutativePromonad where
  proLaws =
    [ ProLaw "unit identity" \ @p _ _ _ -> one @p =:= id @p @Unit
    , ProLaw "tensor identity" \ @p @a @b _ _ _ ->
        withOb2 @_ @a @b (id @p @a ** id @p @b =:= id)
    , ProLaw3 "first preserves composition" \ @p @_ @b @c @_ @x f g _ mor _ -> do
        h <- mor @b @c "h"
        let q = lmap h g
        (q . f) ** id @p @x =:= (q ** id @p @x) . (f ** id @p @x)
    , ProLaw3 "second preserves composition" \ @p @_ @b @c @_ @x f g _ mor _ -> do
        h <- mor @b @c "h"
        let q = lmap h g
        id @p @x ** (q . f) =:= (id @p @x ** q) . (id @p @x ** f)
    , ProLaw3 "left then right" \ @p @_ @b @c f g _ _ _ ->
        f ** g =:= (id @p @b ** g) . (f ** id @p @c)
    , ProLaw3 "right then left" \ @p @a @_ @_ @d f g _ _ _ ->
        f ** g =:= (f ** id @p @d) . (id @p @a ** g)
    ]

instance MonoidalProfunctor U.Unit where
  one = U.Unit
  U.Unit ** U.Unit = U.Unit

instance (MonoidalProfunctor p, MonoidalProfunctor q) => MonoidalProfunctor (p :**: q) where
  one = one :**: one
  (f1 :**: f2) ** (g1 :**: g2) = (f1 ** g1) :**: (f2 ** g2)

instance (Monoidal k) => MonoidalProfunctor (Id.Id :: k +-> k) where
  one = Id.Id one
  Id.Id f ** Id.Id g = Id.Id (f ** g)

instance (MonoidalProfunctor p, MonoidalProfunctor q) => MonoidalProfunctor (p :.: q) where
  one = one :.: one
  (p :.: q) ** (r :.: s) = (p ** r) :.: (q ** s)

-- | A representable profunctor that is a 'MonoidalProfunctor': its functor @p '%'@ is /lax/
-- monoidal, splitting as 'par0Rep' and 'parRep'.
type LaxMonoidal p = (MonoidalProfunctor p, Representable p)

par0Rep :: (LaxMonoidal p) => Unit ~> p % Unit
par0Rep @p = index @p one

parRep :: (LaxMonoidal p, Ob x, Ob y) => (p % x) ** (p % y) ~> p % (x ** y)
parRep @p @x @y = index @p (repUniv @p @x ** repUniv @p @y)

-- | A corepresentable profunctor that is a 'MonoidalProfunctor': its functor @p '%%'@ is /oplax/
-- monoidal, splitting as 'unpar0Corep' and 'unparCorep'.
type OplaxMonoidal p = (MonoidalProfunctor p, Corepresentable p)

unpar0Corep :: (OplaxMonoidal p) => p %% Unit ~> Unit
unpar0Corep @p = coindex @p one

unparCorep :: (OplaxMonoidal p, Ob x, Ob y) => p %% (x ** y) ~> (p %% x) ** (p %% y)
unparCorep @p @x @y = coindex @p (corepUniv @p @x ** corepUniv @p @y)

-- | A __representable__ profunctor whose functor @p '%'@ is /oplax/ monoidal. Stating the oplax
-- structure of a representable functor means naming that same functor in its other variance, as
-- 'RepCostar' does. So the postfix here says which presentation @p@ is in, not which structure it
-- carries.
type OplaxMonoidalRep p = (Representable p, OplaxMonoidal (RepCostar p))

unpar0Rep :: (OplaxMonoidalRep p) => p % Unit ~> Unit
unpar0Rep @p = unpar0Corep @(RepCostar p)

unparRep :: (OplaxMonoidalRep p, Ob x, Ob y) => p % (x ** y) ~> (p % x) ** (p % y)
unparRep @p @x @y = unparCorep @(RepCostar p) @x @y

-- | A __corepresentable__ profunctor whose functor @p '%%'@ is /lax/ monoidal, dually through
-- 'CorepStar'.
type LaxMonoidalCorep p = (Corepresentable p, LaxMonoidal (CorepStar p))

par0Corep :: (LaxMonoidalCorep p) => Unit ~> p %% Unit
par0Corep @p = par0Rep @(CorepStar p)

parCorep :: (LaxMonoidalCorep p, Ob x, Ob y) => (p %% x) ** (p %% y) ~> p %% (x ** y)
parCorep @p @x @y = parRep @(CorepStar p) @x @y

-- | The representing functor is strong monoidal. Instances assert that the
-- two comparisons are mutual inverses (see @testStrongMonoidalRep@).
--
-- @
-- par0Rep . unpar0Rep = id
-- unpar0Rep . par0Rep = id
-- parRep . unparRep = id
-- unparRep . parRep = id
-- @
class (LaxMonoidal p, OplaxMonoidalRep p) => StrongMonoidalRep p

-- | The corepresenting functor is strong monoidal. Instances assert that the
-- two comparisons are mutual inverses (see @testStrongMonoidalCorep@).
--
-- @
-- par0Corep . unpar0Corep = id
-- unpar0Corep . par0Corep = id
-- parCorep . unparCorep = id
-- unparCorep . parCorep = id
-- @
class (OplaxMonoidal p, LaxMonoidalCorep p) => StrongMonoidalCorep p

instance (Monoidal k) => MonoidalProfunctor (RepCostar (Id.Id :: CAT k)) where
  one = RepCostar one
  RepCostar f ** RepCostar g = let h = f ** g in RepCostar h \\ h

instance (Monoidal k) => MonoidalProfunctor (CorepStar (Id.Id :: CAT k)) where
  one = CorepStar one
  CorepStar f ** CorepStar g = let h = f ** g in CorepStar h \\ h

instance (Monoidal k) => StrongMonoidalRep (Id.Id :: CAT k)
instance (Monoidal k) => StrongMonoidalCorep (Id.Id :: CAT k)

-- Taking opposites exchanges the two presentations of the comparison maps.
instance (OplaxMonoidalRep (p :: j +-> k)) => MonoidalProfunctor (CorepStar (Op p)) where
  one = CorepStar (Op (unpar0Rep @p))
  CorepStar @a (Op f) ** CorepStar @b (Op g) =
    withOb2 @j @(UN OP a) @(UN OP b) (CorepStar (Op ((f ** g) . unparRep @p @(UN OP a) @(UN OP b))))

instance (LaxMonoidalCorep (p :: j +-> k)) => MonoidalProfunctor (RepCostar (Op p)) where
  one = RepCostar (Op (par0Corep @p))
  RepCostar @a (Op f) ** RepCostar @b (Op g) =
    withOb2 @k @(UN OP a) @(UN OP b) (RepCostar (Op (parCorep @p @(UN OP a) @(UN OP b) . (f ** g))))

instance (StrongMonoidalRep p) => StrongMonoidalCorep (Op p)
instance (StrongMonoidalCorep p) => StrongMonoidalRep (Op p)

-- | Tensoring with a fixed object on either side is functorial.
-- The unitors and associator are central natural isomorphisms satisfying
-- the triangle and pentagon laws. An arrow is central when tensoring
-- it with any other arrow gives the same result in either order.
-- The defaults use the tensor on arrows of a 'Monoidal' category.
type Premonoidal :: Kind -> Constraint
class (CategoryOf k, Ob (Unit :: k)) => Premonoidal k where
  -- | The tensor unit.
  type Unit :: k

  -- | The tensor product of two objects.
  type (a :: k) ** (b :: k) :: k

  -- Quantifying the fixed object after the arrow lets GHC instantiate
  -- the defaults even when the tensor is not injective.

  -- | Run the arrow on the left and pass the right wire through unchanged.
  -- See 'first' for the same operation with the type argument first.
  wireRight :: (a ~> b) -> forall (c :: k). (Ob c) => (a ** c) ~> (b ** c)
  default wireRight :: (Monoidal k) => (a ~> b) -> forall (c :: k). (Ob c) => (a ** c) ~> (b ** c)
  wireRight f @c = f ** obj @c

  -- | Run the arrow on the right and pass the left wire through unchanged.
  -- See 'second' for the same operation with the type argument first.
  wireLeft :: (a ~> b) -> forall (c :: k). (Ob c) => (c ** a) ~> (c ** b)
  default wireLeft :: (Monoidal k) => (a ~> b) -> forall (c :: k). (Ob c) => (c ** a) ~> (c ** b)
  wireLeft f @c = obj @c ** f

  -- | Recovers @'Ob' (a '**' b)@ from the objecthood of the factors.
  withOb2 :: (Ob (a :: k), Ob b) => ((Ob (a ** b)) => r) -> r

  -- | Cancels a 'Unit' on the left.
  leftUnitor :: (Ob (a :: k)) => Unit ** a ~> a
  default leftUnitor :: (Ob (a :: k), (Unit ** a) ~ a) => Unit ** a ~> a
  leftUnitor = id

  -- | Introduces a 'Unit' on the left; inverse to 'leftUnitor'.
  leftUnitorInv :: (Ob (a :: k)) => a ~> Unit ** a
  default leftUnitorInv :: (Ob (a :: k), (Unit ** a) ~ a) => a ~> Unit ** a
  leftUnitorInv = id

  -- | Cancels a 'Unit' on the right.
  rightUnitor :: (Ob (a :: k)) => a ** Unit ~> a
  default rightUnitor :: (Ob (a :: k), (a ** Unit) ~ a) => a ** Unit ~> a
  rightUnitor = id

  -- | Introduces a 'Unit' on the right; inverse to 'rightUnitor'.
  rightUnitorInv :: (Ob (a :: k)) => a ~> a ** Unit
  default rightUnitorInv :: (Ob (a :: k), (a ** Unit) ~ a) => a ~> a ** Unit
  rightUnitorInv = id

  -- | Reassociates the tensor to the right.
  associator :: (Ob (a :: k), Ob b, Ob c) => (a ** b) ** c ~> a ** (b ** c)

  -- | Reassociates the tensor to the left; inverse to 'associator'.
  associatorInv :: (Ob (a :: k), Ob b, Ob c) => a ** (b ** c) ~> (a ** b) ** c

-- | A monoidal category: a tensor @'**'@ with a 'Unit', associative and unital up to the coherent
-- isomorphisms of 'Premonoidal'. All arrows are central. The tensor on arrows is @**@ at
-- @('~>')@, which the superclass supplies.
--
-- __Laws:__
--
-- The three isomorphisms must be mutually inverse:
--
-- * @'leftUnitor' . 'leftUnitorInv' = 'id'@ and @'leftUnitorInv' . 'leftUnitor' = 'id'@
-- * @'rightUnitor' . 'rightUnitorInv' = 'id'@ and @'rightUnitorInv' . 'rightUnitor' = 'id'@
-- * @'associator' . 'associatorInv' = 'id'@ and @'associatorInv' . 'associator' = 'id'@
--
-- and natural in every argument:
--
-- * @'leftUnitor' . ('id' '**' f) = f . 'leftUnitor'@
-- * @'rightUnitor' . (f '**' 'id') = f . 'rightUnitor'@
-- * @'associator' . ((f '**' g) '**' h) = (f '**' (g '**' h)) . 'associator'@
--
-- subject to the two coherence conditions:
--
-- * Triangle: @('id' '**' 'leftUnitor') . 'associator' = 'rightUnitor' '**' 'id'@
-- * Pentagon: @('id' '**' 'associator') . 'associator' . ('associator' '**' 'id')
--   = 'associator' . 'associator'@
--
-- Checked by 'Proarrow.Testing.Laws.testMonoidal'.
type Monoidal :: Kind -> Constraint
class (Premonoidal k, MonoidalProfunctor ((~>) :: CAT k)) => Monoidal k

leftUnitorIso :: (Premonoidal k, Ob (a :: k), Ob (a' :: k)) => PIso (Unit ** a) (Unit ** a') a a'
leftUnitorIso = iso leftUnitor leftUnitorInv

rightUnitorIso :: (Premonoidal k, Ob (a :: k), Ob (a' :: k)) => PIso (a ** Unit) (a' ** Unit) a a'
rightUnitorIso = iso rightUnitor rightUnitorInv

associatorIso
  :: (Premonoidal k, Ob (a :: k), Ob b, Ob c, Ob (a' :: k), Ob b', Ob c')
  => PIso ((a ** b) ** c) ((a' ** b') ** c') (a ** (b ** c)) (a' ** (b' ** c'))
associatorIso @k @a @b @c @a' @b' @c' = iso (associator @k @a @b @c) (associatorInv @k @a' @b' @c')

class (((a ** b) ** c) ~ (a ** (b ** c))) => StrictlyAssoc a b c
instance (((a ** b) ** c) ~ (a ** (b ** c))) => StrictlyAssoc a b c

-- | The @n@-fold tensor power of @x@: @x '**' x '**' … '**' x@, @n@ times, terminated by 'Unit'.
type family NFold (n :: Nat) (x :: k) :: k where
  NFold Z x = Unit
  NFold (S n) x = x ** NFold n x

-- | The 'Proarrow.Category.Monoidal.Strictified.Strictified' counterpart of 'NFold': @n@ copies
-- of @x@ as a list, rather than nested tensors.
type family NFoldS (n :: Nat) (x :: k) :: [k] where
  NFoldS Z x = '[]
  NFoldS (S n) x = x ': NFoldS n x

-- | @'NFold' n a@ is an object whenever @a@ is.
withObNFold :: forall {k} n (a :: k) r. (SNatI n, Ob a, Premonoidal k) => ((Ob (NFold n a)) => r) -> r
withObNFold r = case snat @n of
  SZ -> r
  SS @n' -> withObNFold @n' @a (withOb2 @k @a @(NFold n' a) r)

-- | If your monoidal category is a strict monoidal category, add 'Strictly' to your 'Ob' constraint.
-- This will let GHC know that the unitors and associators are strict, so you won't have to provide proof of that.
--
-- The four unitors then default to 'id'. The defaults need only @'Unit' '**' a ~ a@ and
-- @a '**' 'Unit' ~ a@, so they also fire for a strictly unital category such as
-- 'Proarrow.Category.Instance.Mat.MatK' or 'Proarrow.Category.Instance.ZX.ZX'. Both associators
-- can use 'associatorDefault':
--
-- @
-- associator \@a \@b \@c = associatorDefault \@a \@b \@c
-- associatorInv \@a \@b \@c = associatorDefault \@a \@b \@c
-- @
type Strictly :: forall {k}. k -> Constraint
class (a ** Unit ~ a, Unit ** a ~ a, forall b c. StrictlyAssoc a b c) => Strictly (a :: k) where
  associatorDefault :: forall b c. (Monoidal k, Ob a, Ob b, Ob c) => (a ** b) ** c ~> a ** (b ** c)

instance (a ** Unit ~ a, Unit ** a ~ a, forall b c. StrictlyAssoc a b c) => Strictly (a :: k) where
  associatorDefault @b @c = withOb2 @_ @b @c (withOb2 @_ @a @(b ** c) id)

instance Monoidal ()

instance Premonoidal () where
  type Unit = '()

  -- a wildcard, not @'()@, so that @a ** b@ reduces for an abstract @a@, as on pairs
  type _ ** _ = '()
  withOb2 @'() @'() r = r
  leftUnitor = U.Unit
  leftUnitorInv = U.Unit
  rightUnitor = U.Unit
  rightUnitorInv = U.Unit
  associator = U.Unit
  associatorInv = U.Unit

instance (Monoidal j, Monoidal k) => Monoidal (j, k)

instance (Premonoidal j, Premonoidal k) => Premonoidal (j, k) where
  wireRight (f :**: g) @'(x, y) = first @x f :**: first @y g
  wireLeft (f :**: g) @'(x, y) = second @x f :**: second @y g
  type Unit = '(Unit, Unit)

  -- Projections let the tensor reduce for abstract pair objects.
  type a ** b = '(Fst @ a ** Fst @ b, Snd @ a ** Snd @ b)
  withOb2 @'(a1, a2) @'(b1, b2) r = withOb2 @j @a1 @b1 (withOb2 @k @a2 @b2 r)
  leftUnitor @'(a1, a2) = leftUnitor @j @a1 :**: leftUnitor @k @a2
  leftUnitorInv @'(a1, a2) = leftUnitorInv @j @a1 :**: leftUnitorInv @k @a2
  rightUnitor @'(a1, a2) = rightUnitor @j @a1 :**: rightUnitor @k @a2
  rightUnitorInv @'(a1, a2) = rightUnitorInv @j @a1 :**: rightUnitorInv @k @a2
  associator @'(a1, a2) @'(b1, b2) @'(c1, c2) = associator @j @a1 @b1 @c1 :**: associator @k @a2 @b2 @c2
  associatorInv @'(a1, a2) @'(b1, b2) @'(c1, c2) = associatorInv @j @a1 @b1 @c1 :**: associatorInv @k @a2 @b2 @c2

instance (MonoidalProfunctor p) => MonoidalProfunctor (Op p) where
  one = Op one
  Op l ** Op r = Op (l ** r)

-- | The opposite of a monoidal category is also monoidal, with the same tensor product.
instance (Monoidal k) => Monoidal (OPPOSITE k)

instance (Premonoidal k) => Premonoidal (OPPOSITE k) where
  wireRight (Op f) @(OP x) = Op (first @x f)
  wireLeft (Op f) @(OP x) = Op (second @x f)
  type Unit = OP Unit
  type a ** b = OP (UN OP a ** UN OP b)
  withOb2 @(OP a) @(OP b) r = withOb2 @k @a @b r
  leftUnitor = Op leftUnitorInv
  leftUnitorInv = Op leftUnitor
  rightUnitor = Op rightUnitorInv
  rightUnitorInv = Op rightUnitor
  associator @(OP a) @(OP b) @(OP c) = Op (associatorInv @k @a @b @c)
  associatorInv @(OP a) @(OP b) @(OP c) = Op (associator @k @a @b @c)

instance (SymMonoidal k) => SymMonoidal (OPPOSITE k) where
  swap @(OP a) @(OP b) = Op (swap @k @b @a)

(==) :: (CategoryOf k) => (a :: k) ~> b -> b ~> c -> a ~> c
f == g = g . f

-- | The identity on a tensor. It is built from 'withOb2' rather than as @obj \@a '**' obj \@b@,
-- so that an instance's own '**' can use it without calling itself.
obj2 :: forall {k} a b. (Premonoidal k, Ob (a :: k), Ob b) => Obj (a ** b)
obj2 = withOb2 @k @a @b (obj @(a ** b))

leftUnitor' :: (Premonoidal k) => (a :: k) ~> b -> Unit ** a ~> b
leftUnitor' f = f . leftUnitor \\ f

leftUnitorInv' :: (Premonoidal k) => (a :: k) ~> b -> a ~> Unit ** b
leftUnitorInv' f = leftUnitorInv . f \\ f

rightUnitor' :: (Premonoidal k) => (a :: k) ~> b -> a ** Unit ~> b
rightUnitor' f = f . rightUnitor \\ f

rightUnitorInv' :: (Premonoidal k) => (a :: k) ~> b -> a ~> b ** Unit
rightUnitorInv' f = rightUnitorInv . f \\ f

associator' :: forall {k} a b c. (Premonoidal k) => Obj (a :: k) -> Obj b -> Obj c -> (a ** b) ** c ~> a ** (b ** c)
associator' a b c = associator @k @a @b @c \\ a \\ b \\ c

associatorInv' :: forall {k} a b c. (Premonoidal k) => Obj (a :: k) -> Obj b -> Obj c -> a ** (b ** c) ~> (a ** b) ** c
associatorInv' a b c = associatorInv @k @a @b @c \\ a \\ b \\ c

leftUnitorWith :: forall {k} a b. (Premonoidal k, Ob (a :: k)) => b ~> Unit -> b ** a ~> a
leftUnitorWith f = leftUnitor . first @a f

leftUnitorInvWith :: forall {k} a b. (Premonoidal k, Ob (a :: k)) => Unit ~> b -> a ~> b ** a
leftUnitorInvWith f = first @a f . leftUnitorInv

rightUnitorWith :: forall {k} a b. (Premonoidal k, Ob (a :: k)) => b ~> Unit -> a ** b ~> a
rightUnitorWith f = rightUnitor . second @a f

rightUnitorInvWith :: forall {k} a b. (Premonoidal k, Ob (a :: k)) => Unit ~> b -> a ~> a ** b
rightUnitorInvWith f = second @a f . rightUnitorInv

unitObj :: (Premonoidal k) => Obj (Unit :: k)
unitObj = obj

-- | @first \@c f@ is @wireRight f \@c@.
first :: forall {k} c a b. (Premonoidal k, Ob (c :: k)) => (a ~> b) -> (a ** c) ~> (b ** c)
first f = wireRight f @c

-- | @second \@c f@ is @wireLeft f \@c@.
second :: forall {k} c a b. (Premonoidal k, Ob (c :: k)) => (a ~> b) -> (c ** a) ~> (c ** b)
second f = wireLeft f @c

type State a = Unit ~> a
type Costate a = a ~> Unit
type Scalar k = (Unit :: k) ~> Unit

class (Monoidal k) => SymMonoidal k where
  swap :: (Ob (a :: k), Ob b) => (a ** b) ~> (b ** a)

instance SymMonoidal () where
  swap = U.Unit

instance (SymMonoidal j, SymMonoidal k) => SymMonoidal (j, k) where
  swap @'(a1, a2) @'(b1, b2) = swap @j @a1 @b1 :**: swap @k @a2 @b2

swap' :: forall {k} (a :: k) a' b b'. (SymMonoidal k) => a ~> a' -> b ~> b' -> (a ** b) ~> (b' ** a')
swap' f g = swap @k @a' @b' . (f ** g) \\ f \\ g

swapInner'
  :: (SymMonoidal k)
  => (a :: k) ~> a'
  -> b ~> b'
  -> c ~> c'
  -> d ~> d'
  -> ((a ** b) ** (c ** d)) ~> ((a' ** c') ** (b' ** d'))
swapInner' a b c d =
  associatorInv' (tgt a) (tgt c) (tgt b ** tgt d)
    . (a ** (associator' (tgt c) (tgt b) (tgt d) . (swap' b c ** d) . associatorInv' (src b) (src c) (src d)))
    . associator' (src a) (src b) (src c ** src d)

swapInner
  :: forall {k} a b c d. (SymMonoidal k, Ob (a :: k), Ob b, Ob c, Ob d) => ((a ** b) ** (c ** d)) ~> ((a ** c) ** (b ** d))
swapInner =
  withOb2 @k @b @d $
    withOb2 @k @c @d $
      associatorInv @k @a @c @(b ** d)
        . (obj @a ** (associator @k @c @b @d . (swap @k @b @c ** obj @d) . associatorInv @k @b @c @d))
        . associator @k @a @b @(c ** d)

swapFst
  :: forall {k} (a :: k) b c d. (SymMonoidal k, Ob a, Ob b, Ob c, Ob d) => (a ** b) ** (c ** d) ~> (c ** b) ** (a ** d)
swapFst = (swap @k @b @c ** obj2 @a @d) . swapInner @b @a @c @d . (swap @k @a @b ** obj2 @c @d)

swapSnd
  :: forall {k} a (b :: k) c d. (SymMonoidal k, Ob a, Ob b, Ob c, Ob d) => (a ** b) ** (c ** d) ~> (a ** d) ** (c ** b)
swapSnd = (obj2 @a @d ** swap @k @b @c) . swapInner @a @b @d @c . (obj2 @a @b ** swap @k @c @d)

swapOuter
  :: forall {k} a b c d. (SymMonoidal k, Ob (a :: k), Ob b, Ob c, Ob d) => ((a ** b) ** (c ** d)) ~> ((d ** b) ** (c ** a))
swapOuter = (obj2 @d @b ** swap @k @a @c) . swapFst @a @b @d @c . (obj2 @a @b ** swap @k @c @d)

data UnitRep :: () +-> k
instance (Monoidal k) => FunctorForRep (UnitRep :: () +-> k) where
  type UnitRep @ '() = Unit
  fmap U.Unit = unitObj
data MultRep :: (k, k) +-> k
instance (Monoidal k) => FunctorForRep (MultRep :: (k, k) +-> k) where
  type MultRep @ '(a, b) = a ** b
  fmap (f :**: g) = f ** g
type Tensor = Rep MultRep

data family UnitF :: k
instance (Monoidal `Elem` cs) => IsFreeOb (UnitF :: FREE cs p) where
  type Lower f UnitF = Unit
  withTypeableFreeOb r = r
  lowerOb @k' @_ r = fromAll @Monoidal @cs @k' r
data family (**!) (a :: k) (b :: k) :: k
instance (IsFreeOb (a :: FREE cs p), IsFreeOb b, Monoidal `Elem` cs) => IsFreeOb (a **! b) where
  type Lower f (a **! b) = Lower f a ** Lower f b
  withTypeableFreeOb r = withTypeableFreeOb @a (withTypeableFreeOb @b r)
  freeObChildren = [Some @a, Some @b]
  lowerOb @k' @f r = fromAll @Monoidal @cs @k' (withLowerOb @f @a (withLowerOb @f @b (withOb2 @k' @(Lower f a) @(Lower f b) r)))
instance (Monoidal `Elem` cs) => HasStructure cs (p :: CAT k) Monoidal where
  data Struct Monoidal i o where
    Par0 :: Struct Monoidal UnitF UnitF
    Par :: a ~> b -> c ~> d -> Struct Monoidal (a **! c) (b **! d)
    LeftUnitor :: (Ob a) => Struct Monoidal (UnitF **! a) a
    LeftUnitorInv :: (Ob a) => Struct Monoidal a (UnitF **! a)
    RightUnitor :: (Ob a) => Struct Monoidal (a **! UnitF) a
    RightUnitorInv :: (Ob a) => Struct Monoidal a (a **! UnitF)
    Associator :: (Ob a, Ob b, Ob c) => Struct Monoidal ((a **! b) **! c) (a **! (b **! c))
    AssociatorInv :: (Ob a, Ob b, Ob c) => Struct Monoidal (a **! (b **! c)) ((a **! b) **! c)
  sameStructure Par0 Par0 = P.True
  sameStructure (Par _ _) (Par _ _) = P.True
  sameStructure LeftUnitor LeftUnitor = P.True
  sameStructure LeftUnitorInv LeftUnitorInv = P.True
  sameStructure RightUnitor RightUnitor = P.True
  sameStructure RightUnitorInv RightUnitorInv = P.True
  sameStructure Associator Associator = P.True
  sameStructure AssociatorInv AssociatorInv = P.True
  sameStructure _ _ = P.False
  recoverStructureObject resolve rep =
    case freeObjectPair (typeRep @((**!) :: FREE cs p -> FREE cs p -> FREE cs p)) resolve rep of
      P.Just (Some @a, Some @b) -> P.Just (Some @(a **! b))
      P.Nothing -> P.Just (Some @(UnitF :: FREE cs p))
  rebuildStructure @(_ :: FREE ds q) Par0 _ [] = checkFree (one @Free :: Free (UnitF :: FREE ds q) UnitF)
  rebuildStructure (Par _ _) _ [FreeChild l, FreeChild r] = checkFree (l ** r)
  rebuildStructure @_ @y LeftUnitor _ [] = checkFree (leftUnitor @_ @y)
  rebuildStructure @x LeftUnitorInv _ [] = checkFree (leftUnitorInv @_ @x)
  rebuildStructure @_ @y RightUnitor _ [] = checkFree (rightUnitor @_ @y)
  rebuildStructure @x RightUnitorInv _ [] = checkFree (rightUnitorInv @_ @x)
  rebuildStructure @x Associator resolve [] = do
    (Some @ab, Some @c) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @x))
    (Some @a, Some @b) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @ab))
    checkFree (associator @_ @a @b @c)
  rebuildStructure @_ @y AssociatorInv resolve [] = do
    (Some @ab, Some @c) <- freeObjectPair (typeRep @(y **! y)) resolve (SomeTypeRep (typeRep @y))
    (Some @a, Some @b) <- freeObjectPair (typeRep @(y **! y)) resolve (SomeTypeRep (typeRep @ab))
    checkFree (associatorInv @_ @a @b @c)
  rebuildStructure _ _ _ = P.Nothing
  foldStructure _ Par0 = P.pure one
  foldStructure go (Par f g) =
    (**)
      P.<$> go f
      P.<*> go g
  foldStructure @f _ (LeftUnitor @a) = P.pure P.$ withLowerOb @f @a leftUnitor
  foldStructure @f _ (LeftUnitorInv @a) = P.pure P.$ withLowerOb @f @a leftUnitorInv
  foldStructure @f _ (RightUnitor @a) = P.pure P.$ withLowerOb @f @a rightUnitor
  foldStructure @f _ (RightUnitorInv @a) = P.pure P.$ withLowerOb @f @a rightUnitorInv
  foldStructure @f _ (Associator @a @b @c') =
    P.pure P.$
      withLowerOb @f @a (withLowerOb @f @b (withLowerOb @f @c' (associator @_ @(Lower f a) @(Lower f b) @(Lower f c'))))
  foldStructure @f _ (AssociatorInv @a @b @c') =
    P.pure P.$
      withLowerOb @f @a (withLowerOb @f @b (withLowerOb @f @c' (associatorInv @_ @(Lower f a) @(Lower f b) @(Lower f c'))))

instance (WithShow a) => Show (Struct Monoidal a b) where
  showsPrec _ Par0 = P.showString "one"
  showsPrec d (Par f g) = P.showParen (d P.> 8) $ P.showsPrec 9 f . P.showString " ** " . P.showsPrec 9 g
  showsPrec _ LeftUnitor = P.showString "leftUnitor"
  showsPrec _ LeftUnitorInv = P.showString "leftUnitorInv"
  showsPrec _ RightUnitor = P.showString "rightUnitor"
  showsPrec _ RightUnitorInv = P.showString "rightUnitorInv"
  showsPrec _ Associator = P.showString "associator"
  showsPrec _ AssociatorInv = P.showString "associatorInv"

instance (Monoidal `Elem` cs) => MonoidalProfunctor (Free :: CAT (FREE cs (p :: CAT k))) where
  one = St Par0 Nil
  f ** g = St (Par f g) Nil \\ f \\ g
instance (Monoidal `Elem` cs) => Monoidal (FREE cs (p :: CAT k))

instance (Monoidal `Elem` cs) => Premonoidal (FREE cs (p :: CAT k)) where
  type Unit = UnitF
  type a ** b = a **! b
  withOb2 r = r
  leftUnitor = St LeftUnitor Nil
  leftUnitorInv = St LeftUnitorInv Nil
  rightUnitor = St RightUnitor Nil
  rightUnitorInv = St RightUnitorInv Nil
  associator = St Associator Nil
  associatorInv = St AssociatorInv Nil

-- | The structures the free category needs for 'SymMonoidal', and those its laws are stated for.
type SymMonoidalStructures :: [Kind -> Constraint]
type SymMonoidalStructures = '[Monoidal, SymMonoidal]

instance (SymMonoidalStructures `Elems` cs) => HasStructure cs (p :: CAT k) SymMonoidal where
  data Struct SymMonoidal i o where
    Swap :: (Ob a, Ob b) => Struct SymMonoidal (a **! b) (b **! a)
  sameStructure Swap Swap = P.True
  rebuildStructure @x Swap resolve [] = do
    (Some @a, Some @b) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @x))
    checkFree (swap @_ @a @b)
  rebuildStructure _ _ _ = P.Nothing
  foldStructure @f _ (Swap @a @b) = P.pure P.$ withLowerOb @f @a (withLowerOb @f @b (swap @_ @(Lower f a) @(Lower f b)))

instance Show (Struct SymMonoidal a b) where
  showsPrec _ Swap = P.showString "swap"

instance (SymMonoidalStructures `Elems` cs) => SymMonoidal (FREE cs (p :: CAT k)) where
  swap = St Swap Nil

-- | The tensor is a bifunctor, and the unitors and the associator are natural isomorphisms
-- satisfying the triangle and pentagon identities. Unitors on a tensor are
-- compatible with reassociation; these equations are oriented toward one unitor.
instance Laws '[Monoidal] where
  laws =
    inverses "leftUnitor" (\ @a -> Inverses (leftUnitor @_ @a) (leftUnitorInv @_ @a))
      P.++ inverses "rightUnitor" (\ @a -> Inverses (rightUnitor @_ @a) (rightUnitorInv @_ @a))
      P.++ inverses
        "associator"
        (\ @a @b @c -> Inverses (associator @_ @a @b @c) (associatorInv @_ @a @b @c))
      P.++ [ Law "tensor identity" \ @a @b _ -> withOb2 @_ @a @b (obj @a ** obj @b === id)
           , Law "leftUnitor tensor" \ @a @b _ ->
               withOb2 @_ @a @b $
                 (leftUnitor @_ @a ** obj @b) . associatorInv @_ @Unit @a @b === leftUnitor @_ @(a ** b)
           , Law "rightUnitor tensor" \ @a @b _ ->
               withOb2 @_ @a @b $
                 (obj @a ** rightUnitor @_ @b) . associator @_ @a @b @Unit === rightUnitor @_ @(a ** b)
           , Law "tensor interchange" \ @a @b @c @d @e @f mor -> do
               f <- mor @a @b "f"
               g <- mor @b @c "g"
               h <- mor @d @e "h"
               i <- mor @e @f "i"
               (g ** i) . (f ** h) === (g . f) ** (i . h)
           , Law "leftUnitor naturality" \ @a @b mor -> do
               f <- mor @a @b "f"
               leftUnitor @_ @b . (one ** f) === f . leftUnitor @_ @a
           , Law "leftUnitorInv naturality" \ @a @b mor -> do
               f <- mor @a @b "f"
               (one ** f) . leftUnitorInv @_ @a === leftUnitorInv @_ @b . f
           , Law "rightUnitor naturality" \ @a @b mor -> do
               f <- mor @a @b "f"
               rightUnitor @_ @b . (f ** one) === f . rightUnitor @_ @a
           , Law "rightUnitorInv naturality" \ @a @b mor -> do
               f <- mor @a @b "f"
               (f ** one) . rightUnitorInv @_ @a === rightUnitorInv @_ @b . f
           , Law "associator naturality" \ @a @b @c @d @e @f mor -> do
               f <- mor @a @b "f"
               g <- mor @c @d "g"
               h <- mor @e @f "h"
               associator @_ @b @d @f . ((f ** g) ** h) === (f ** (g ** h)) . associator @_ @a @c @e
           , Law "associatorInv naturality" \ @a @b @c @d @e @f mor -> do
               f <- mor @a @b "f"
               g <- mor @c @d "g"
               h <- mor @e @f "h"
               associatorInv @_ @b @d @f . (f ** (g ** h)) === ((f ** g) ** h) . associatorInv @_ @a @c @e
           , Law "triangle identity" \ @a @b _ ->
               (obj @a ** leftUnitor @_ @b) . associator @_ @a @Unit @b === rightUnitor @_ @a ** obj @b
           , Law "pentagon identity" \ @a @b @c @d _ ->
               withOb2 @_ @a @b $
                 withOb2 @_ @b @c $
                   withOb2 @_ @c @d $
                     (obj @a ** associator @_ @b @c @d)
                       . associator @_ @a @(b ** c) @d
                       . (associator @_ @a @b @c ** obj @d)
                       === associator @_ @a @b @(c ** d)
                         . associator @_ @(a ** b) @c @d
           ]

-- | 'swap' is a natural self-inverse satisfying the hexagon identity.
instance Laws SymMonoidalStructures where
  laws =
    [ Law "swap self-inverse" \ @a @b _ -> (swap @_ @b @a . swap @_ @a @b === id) \\ swap @_ @a @b
    , Law "swap naturality" \ @a @b @c @d mor -> do
        f <- mor @a @c "f"
        g <- mor @b @d "g"
        swap @_ @c @d . (f ** g) === (g ** f) . swap @_ @a @b
    , Law "hexagon identity" \ @a @b @c _ ->
        withOb2 @_ @b @c $
          associator @_ @b @c @a
            . swap @_ @a @(b ** c)
            . associator @_ @a @b @c
            === (obj @b ** swap @_ @a @c)
              . associator @_ @b @a @c
              . (swap @_ @a @b ** obj @c)
    ]

-- | 'one' is a unit for '**' up to the unitors, '**' is associative up to the associators, and
-- '**' is natural.
instance ProLaws MonoidalProfunctor where
  proLaws =
    [ ProLaw "left unit" \ @_ @a @b p _ _ -> p =:= dimap (leftUnitorInv @_ @a) (leftUnitor @_ @b) (one ** p)
    , ProLaw "right unit" \ @_ @a @b p _ _ -> p =:= dimap (rightUnitorInv @_ @a) (rightUnitor @_ @b) (p ** one)
    , ProLaw3 "associativity" \ @_ @a @b @c @d @e @f p p' p'' _ _ ->
        (p ** p') ** p'' =:= dimap (associator @_ @a @c @e) (associatorInv @_ @b @d @f) (p ** (p' ** p''))
    , ProLaw3 "** naturality" \ @_ @a @b @c @d @e @f p p' _ morK morJ -> do
        g <- morK @e @a "g"
        g' <- morK @e @c "g'"
        h <- morJ @b @f "h"
        h' <- morJ @d @f "h'"
        dimap (g ** g') (h ** h') (p ** p') =:= dimap g h p ** dimap g' h' p'
    ]
