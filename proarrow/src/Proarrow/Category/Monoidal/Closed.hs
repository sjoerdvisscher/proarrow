{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Closed monoidal categories. 'RightClosed' provides the internal hom @a '~~>' b@, right adjoint to
-- tensoring, with 'curry', 'apply' and functoriality @('^^^')@. Also defines cartesian closed
-- ('CCC') and bicartesian closed ('BiCCC') categories.
module Proarrow.Category.Monoidal.Closed where

import Data.Kind (Constraint, Type)
import Prelude (($), type (~))
import Prelude qualified as P

import Type.Reflection (SomeTypeRep (..), typeRep)

import Proarrow.Category.Instance.Bool (BOOL (..), BoolLeq, Booleans (..))
import Proarrow.Category.Instance.Free
  ( Elems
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
import Proarrow.Category.Instance.Product ((:**:) (..))
import Proarrow.Category.Instance.Unit qualified as U
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..), type (**!))
import Proarrow.Category.Monoidal.Rev (REV (R), Rev (..))
import Proarrow.Category.Monoidal.Strictified (Fold, Strictified (..), concatMany, obj1, singleton, splitMany, (==))
import Proarrow.Core (CAT, CategoryOf (..), Kind, Profunctor (..), Promonad (..), UN, obj, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Limit.BinaryProduct ()
import Proarrow.Object (SomeOf (..), pattern Objs)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Rep (..))
import Proarrow.Tools.Laws (Bijection (..), Law (..), Laws (..), bijection, (===))

infixr 2 ~~>, ~>>

-- | A (right) closed monoidal category: every @b '~~>' c@ is an internal hom, right adjoint to
-- tensoring with @b@. 'curry' and 'Proarrow.Category.Monoidal.Closed.uncurry' witness the
-- adjunction @Hom(a '**' b, c) ≅ Hom(a, b '~~>' c)@.
--
-- __Laws:__
--
-- * @'curry'@ and @'Proarrow.Category.Monoidal.Closed.uncurry'@ are mutually inverse:
--   @'Proarrow.Category.Monoidal.Closed.uncurry' ('curry' f) = f@ and
--   @'curry' ('Proarrow.Category.Monoidal.Closed.uncurry' g) = g@
-- * and natural in all three variables: for @f :: a' '~>' a@, @g :: b' '~>' b@, @h :: c '~>' c'@,
--   @'curry' . 'dimap' (f '**' g) h = 'dimap' f (h '^^^' g) . 'curry'@
--
-- Together these say @'curry'@ is a natural isomorphism, which also forces the familiar
-- @'apply' . ('curry' f '**' 'id') = f@. The exponential is thereby functorial: @'(^^^)'@ is
-- contravariant in its second argument and covariant in its first.
--
-- Checked by 'Proarrow.Testing.Laws.testClosed'.
class (Monoidal k) => RightClosed k where
  -- | The internal hom (exponential) object.
  type (a :: k) ~~> (b :: k) :: k

  -- | Recovers @'Ob' (a '~~>' b)@ from the objecthood of the ends.
  withObExp :: (Ob (a :: k), Ob b) => ((Ob (a ~~> b)) => r) -> r

  -- | Transposes an arrow out of a tensor into one into an exponential.
  curry :: (Ob (a :: k), Ob b) => a ** b ~> c -> a ~> b ~~> c

  -- | Evaluation: the counit of the adjunction.
  apply :: (Ob (a :: k), Ob b) => (a ~~> b) ** a ~> b

  -- | The exponential's action on arrows: covariant in the result, contravariant in the argument.
  (^^^) :: forall (a :: k) b x y. b ~> y -> x ~> a -> a ~~> b ~> x ~~> y
  f@Objs ^^^ g@Objs =
    withObExp @k @a @b $
      let ab = obj @(a ~~> b) in curry @k @(a ~~> b) @x (f . apply @k @a @b . (ab ** g))

uncurry :: forall {k} b c (a :: k). (RightClosed k) => (Ob b, Ob c) => a ~> b ~~> c -> a ** b ~> c
uncurry f = apply @k @b @c . (f ** obj @b)

curryS :: forall {k} b c (a :: k). (RightClosed k) => [a, b] ~> '[c] -> '[a] ~> '[b ~~> c]
curryS (Str f) = withObExp @k @b @c $ Str (curry @k @a @b @c f)

curryS'
  :: forall {k} as c (b :: k). (RightClosed k, Ob as, Ob b) => (as ** '[b]) ~> '[c] -> as ~> '[b ~~> c]
curryS' f = concatMany == curryS @b @c @(Fold as) (splitMany @as ** obj1 == f)

applyS :: forall {k} (a :: k) b. (RightClosed k, Ob a, Ob b) => '[a ~~> b, a] ~> '[b]
applyS = withObExp @k @a @b $ Str (apply @k @a @b)

uncurryS :: forall {k} b c (a :: k). (RightClosed k, Ob b, Ob c) => '[a] ~> '[b ~~> c] -> '[a, b] ~> '[c]
uncurryS f = f ** obj1 == applyS

uncurryS' :: forall {k} as b (c :: k). (RightClosed k, Ob b, Ob c) => as ~> '[b ~~> c] -> (as ** '[b]) ~> '[c]
uncurryS' f@Str{} = concatMany @as ** obj1 == uncurryS @b @c @(Fold as) (splitMany == f)

compS :: forall {k} (a :: k) b c. (RightClosed k, Ob a, Ob b, Ob c) => '[b ~~> c, a ~~> b] ~> '[a ~~> c]
compS =
  withObExp @k @b @c $
    withObExp @k @a @b $
      curryS' (obj1 ** applyS @a @b == applyS @b @c)

comp :: forall {k} (a :: k) b c. (RightClosed k, Ob a, Ob b, Ob c) => (b ~~> c) ** (a ~~> b) ~> a ~~> c
comp = unStr (compS @a @b @c)

mkExponentialS :: forall {k} (a :: k) b. (RightClosed k) => '[a] ~> '[b] -> '[] ~> '[a ~~> b]
mkExponentialS f@Str{} = curryS' f

mkExponential :: forall {k} a b. (RightClosed k) => (a :: k) ~> b -> Unit ~> (a ~~> b)
mkExponential ab = unStr (mkExponentialS (singleton ab))

lowerS :: forall {k} (a :: k) b. (RightClosed k, Ob a, Ob b) => ('[] ~> '[a ~~> b]) -> '[a] ~> '[b]
lowerS = uncurryS'

lower :: forall {k} (a :: k) b. (RightClosed k, Ob a, Ob b) => (Unit ~> (a ~~> b)) -> a ~> b
lower f = unStr (lowerS (Str f)) \\ f

toEl :: forall {k} (a :: k). (RightClosed k, Ob a) => a ~> Unit ~~> a
toEl = curry @k @a @Unit @a rightUnitor

-- | Left closure gives the natural bijection
-- @Hom(b '**' a, c) ≅ Hom(a, b '~>>' c)@. The defaults use right closure
-- and symmetry. The laws are those of 'RightClosed' with tensor reversed.
class (Monoidal k) => LeftClosed k where
  type (a :: k) ~>> (b :: k) :: k
  type a ~>> b = a ~~> b

  withObExpL :: (Ob (a :: k), Ob b) => ((Ob (a ~>> b)) => r) -> r
  default withObExpL :: (RightClosed k, (a ~>> b) ~ (a ~~> b), Ob (a :: k), Ob b) => ((Ob (a ~>> b)) => r) -> r
  withObExpL @a @b r = withObExp @k @a @b r

  curryL :: (Ob (a :: k), Ob b) => b ** a ~> c -> a ~> b ~>> c
  default curryL
    :: forall a b c. (RightClosed k, SymMonoidal k, (b ~>> c) ~ (b ~~> c), Ob (a :: k), Ob b) => b ** a ~> c -> a ~> b ~>> c
  curryL = curryLViaSwap @k @a @b

  applyL :: (Ob (a :: k), Ob b) => a ** (a ~>> b) ~> b
  default applyL :: (RightClosed k, SymMonoidal k, (a ~>> b) ~ (a ~~> b), Ob (a :: k), Ob b) => a ** (a ~>> b) ~> b
  applyL @a @b = applyLViaSwap @k @a @b

curryLViaSwap :: forall k (a :: k) b c. (SymMonoidal k, RightClosed k, Ob a, Ob b) => b ** a ~> c -> a ~> b ~~> c
curryLViaSwap f = curry @k @a @b (f . swap @k @a @b)

applyLViaSwap :: forall k (a :: k) b. (SymMonoidal k, RightClosed k, Ob a, Ob b) => a ** (a ~~> b) ~> b
applyLViaSwap = withObExp @k @a @b (apply @k @a @b . swap @k @a @(a ~~> b))

uncurryL :: forall {k} b c (a :: k). (LeftClosed k, Ob b, Ob c) => a ~> b ~>> c -> b ** a ~> c
uncurryL f = applyL @k @b @c . (obj @b ** f)

-- | The left internal hom acts on arrows as the right hom in 'REV'.
mapExpL :: forall {k} (a :: k) b x y. (LeftClosed k) => b ~> y -> x ~> a -> a ~>> b ~> x ~>> y
mapExpL f g = case Rev f ^^^ Rev g of Rev h -> h

-- | Symmetric monoidal closure. The two internal homs are canonically
-- isomorphic by transposing evaluation across the symmetry.
class (SymMonoidal k, LeftClosed k, RightClosed k) => Closed k

instance (SymMonoidal k, LeftClosed k, RightClosed k) => Closed k

instance (LeftClosed k) => RightClosed (REV k) where
  type R a ~~> R b = R (a ~>> b)
  withObExp @(R a) @(R b) r = withObExpL @k @a @b r
  curry @(R a) @(R b) (Rev f) = Rev (curryL @k @a @b f)
  apply @(R a) @(R b) = Rev (applyL @k @a @b)

instance (RightClosed k) => LeftClosed (REV k) where
  type R a ~>> R b = R (a ~~> b)
  withObExpL @(R a) @(R b) r = withObExp @k @a @b r
  curryL @(R a) @(R b) (Rev f) = Rev (curry @k @a @b f)
  applyL @(R a) @(R b) = Rev (apply @k @a @b)

instance LeftClosed Type
instance LeftClosed ()
instance LeftClosed BOOL where
  withObExpL @a @b r = withObExp @BOOL @a @b r
  curryL @a @b = curryLViaSwap @BOOL @a @b
  applyL @a @b = applyLViaSwap @BOOL @a @b

instance RightClosed Type where
  type a ~~> b = a -> b
  withObExp r = r
  curry = P.curry
  apply = P.uncurry id
  (^^^) = P.flip dimap

instance RightClosed () where
  type '() ~~> '() = '()
  withObExp r = r
  curry U.Unit = U.Unit
  apply = U.Unit
  U.Unit ^^^ U.Unit = U.Unit

-- | Implication is the internal hom of the walking arrow: @a ~~> b@ is @'BoolLeq' a b@.
instance RightClosed BOOL where
  type a ~~> b = BoolLeq a b
  withObExp @a @b r = case (obj @a, obj @b) of
    (Fls, Fls) -> r
    (Fls, Tru) -> r
    (Tru, Fls) -> r
    (Tru, Tru) -> r
  curry @a @b @c f =
    ( case (obj @a, obj @b, obj @c) of
        (Fls, Fls, Fls) -> F2T
        (Fls, Fls, Tru) -> F2T
        (Fls, Tru, Fls) -> Fls
        (Fls, Tru, Tru) -> F2T
        (Tru, Fls, Fls) -> Tru
        (Tru, Fls, Tru) -> Tru
        (Tru, Tru, Fls) -> case f of {}
        (Tru, Tru, Tru) -> Tru
    )
      \\ f
  apply @a @b = case (obj @a, obj @b) of
    (Fls, Fls) -> Fls
    (Fls, Tru) -> F2T
    (Tru, Fls) -> Fls
    (Tru, Tru) -> Tru

instance (RightClosed j, RightClosed k) => RightClosed (j, k) where
  type '(a1, a2) ~~> '(b1, b2) = '(a1 ~~> b1, a2 ~~> b2)
  withObExp @'(a1, a2) @'(b1, b2) r = withObExp @j @a1 @b1 (withObExp @k @a2 @b2 r)
  curry @'(a1, a2) @'(b1, b2) (f1 :**: f2) = curry @j @a1 @b1 f1 :**: curry @k @a2 @b2 f2
  apply @'(a1, a2) @'(b1, b2) = apply @j @a1 @b1 :**: apply @k @a2 @b2
  (f1 :**: f2) ^^^ (g1 :**: g2) = (f1 ^^^ g1) :**: (f2 ^^^ g2)

instance (LeftClosed j, LeftClosed k) => LeftClosed (j, k) where
  type '(a1, a2) ~>> '(b1, b2) = '(a1 ~>> b1, a2 ~>> b2)
  withObExpL @'(a1, a2) @'(b1, b2) r = withObExpL @j @a1 @b1 (withObExpL @k @a2 @b2 r)
  curryL @'(a1, a2) @'(b1, b2) (f1 :**: f2) = curryL @j @a1 @b1 f1 :**: curryL @k @a2 @b2 f2
  applyL @'(a1, a2) @'(b1, b2) = applyL @j @a1 @b1 :**: applyL @k @a2 @b2

data family ExpRep :: (OPPOSITE k, k) +-> k
instance (RightClosed k) => FunctorForRep (ExpRep :: (OPPOSITE k, k) +-> k) where
  type ExpRep @ '(OP a, b) = a ~~> b
  fmap (Op f :**: g) = g ^^^ f

data family Not (r :: k) :: OPPOSITE k +-> k
instance (RightClosed k, Ob r) => FunctorForRep (Not (r :: k)) where
  type Not r @ OP a = a ~~> r
  fmap (Op f) = obj @r ^^^ f

-- | The "reader"\/exponential-by-@m@ functor, covariant unlike 'Not' (which fixes the codomain).
data family Exp (m :: k) :: k +-> k

instance (RightClosed k, Ob m) => FunctorForRep (Exp m :: k +-> k) where
  type Exp m @ a = m ~~> a
  fmap f = f ^^^ obj @m

-- | Currying opposite factors gives the continuation adjunction.
-- The two internal homs need not coincide.
instance (RightClosed k, LeftClosed k, Ob r) => Corepresentable (Rep (Not (r :: k))) where
  type Rep (Not r) %% a = OP (a ~>> r)
  cotabulate @a @b (Op f) = Rep (curry @k @a @(UN OP b) (uncurryL @a @r f)) \\ f
  coindex @a @b (Rep f) = Op (curryL @k @(UN OP b) @a (uncurry @(UN OP b) @r f)) \\ f
  corepMap f = Op (mapExpL (obj @r) f)

swapClosed :: forall {k} (c :: k) a b. (RightClosed k, SymMonoidal k, Ob b, Ob c) => a ~> b ~~> c -> b ~> a ~~> c
swapClosed f = curry @k @b @a (uncurry @b @c f . swap @k @b @a) \\ f

data family (-->) (a :: k) (b :: k) :: k

-- | The structures the free category needs for 'RightClosed', and those its laws are stated for.
type ClosedStructures :: [Kind -> Constraint]
type ClosedStructures = '[Monoidal, RightClosed]

instance (IsFreeOb (a :: FREE cs p), IsFreeOb b, ClosedStructures `Elems` cs) => IsFreeOb (a --> b) where
  type Lower f (a --> b) = Lower f a ~~> Lower f b
  withTypeableFreeOb r = withTypeableFreeOb @a (withTypeableFreeOb @b r)
  freeObChildren = [Some @a, Some @b]
  lowerOb @k' @f r = fromAll @RightClosed @cs @k' (withLowerOb @f @a (withLowerOb @f @b (withObExp @k' @(Lower f a) @(Lower f b) r)))
instance (ClosedStructures `Elems` cs) => HasStructure cs (p :: CAT k) RightClosed where
  data Struct RightClosed a b where
    Apply :: (Ob a, Ob b) => Struct RightClosed ((a --> b) **! a) b
    Curry :: forall a b c. (Ob a, Ob b) => (a **! b) ~> c -> Struct RightClosed a (b --> c)
  sameStructure Apply Apply = P.True
  sameStructure (Curry _) (Curry _) = P.True
  sameStructure _ _ = P.False
  recoverStructureObject resolve rep = do
    (Some @a, Some @b) <- freeObjectPair (typeRep @((-->) :: FREE cs p -> FREE cs p -> FREE cs p)) resolve rep
    P.pure (Some @(a --> b))
  rebuildStructure @x @y Apply resolve [] = do
    (_, Some @arg) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @x))
    checkFree (apply @_ @arg @y)
  rebuildStructure @x (Curry _) resolve [FreeChild @input @result body] = do
    (_, Some @arg) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @input))
    body' <- checkFree @(x **! arg) @result body
    checkFree (curry @_ @x @arg body')
  rebuildStructure _ _ _ = P.Nothing
  foldStructure @f _ (Apply @a @b) = P.pure P.$ withLowerOb @f @a (withLowerOb @f @b (apply @_ @(Lower f a) @(Lower f b)))
  foldStructure @f go (Curry @a @b f) =
    withLowerOb @f @a (withLowerOb @f @b (curry @_ @(Lower f a) @(Lower f b)))
      P.<$> go f

instance (WithShow a) => P.Show (Struct RightClosed a b) where
  showsPrec _ Apply = P.showString "apply"
  showsPrec d (Curry f) = P.showParen (d P.> 10) $ P.showString "curry " . P.showsPrec 11 f

instance (ClosedStructures `Elems` cs) => RightClosed (FREE cs (p :: CAT k)) where
  type a ~~> b = a --> b
  withObExp r = r
  curry f = St (Curry f) Nil \\ f
  apply = St Apply Nil

instance (ClosedStructures `Elems` cs, SymMonoidal (FREE cs p)) => LeftClosed (FREE cs (p :: CAT k))

-- | 'apply' undoes 'curry' and every arrow into an exponential is the 'curry' of one ('curry' is
-- a bijection with inverse @f |-> 'apply' . (f '**' 'id')@), 'curry' is natural in all three
-- objects, and '^^^' is the exponential's action on arrows defined from 'curry' and 'apply'.
-- Together these make @(- ** b)@ left adjoint to @(b ~~> -)@, and '^^^' a profunctor.
instance Laws ClosedStructures where
  laws =
    bijection
      "curry"
      ( \ @a @b @c mor ->
          withOb2 @_ @a @b $
            withObExp @_ @b @c $
              Bijection (mor @(a ** b) @c "p") (mor @a @(b ~~> c) "q") (curry @_ @a @b) (\q -> apply @_ @b @c . (q ** obj @b))
      )
      P.++ [ Law "curry naturality" \ @a @b @c @d @e @f mor -> withOb2 @_ @a @b $ withOb2 @_ @d @e do
               p <- mor @(a ** b) @c "p"
               f <- mor @d @a "f"
               g <- mor @e @b "g"
               h <- mor @c @f "h"
               (h ^^^ g) . curry @_ @a @b p . f === curry @_ @d @e (h . p . (f ** g))
           , Law "internal hom on arrows" \ @a @b @c @d mor -> do
               f <- mor @b @d "f"
               g <- mor @c @a "g"
               withObExp @_ @a @b (f ^^^ g === curry @_ @(a ~~> b) @c (f . apply @_ @a @b . (obj @(a ~~> b) ** g)))
           ]
