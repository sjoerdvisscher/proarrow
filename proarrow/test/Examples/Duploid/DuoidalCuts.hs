{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE GeneralizedNewtypeDeriving #-}
{-# LANGUAGE QualifiedDo #-}

-- | Day on inputs and composition on ordered outputs. See DuoidalCuts.md
-- for the module construction, the cut laws and the mixed counterexample.
module Examples.Duploid.DuoidalCuts (ModelAt, test) where

import Data.Kind (Type)
import Proarrow.Category.Instance.Prof (Prof (..))
import Proarrow.Category.Instance.Sub (SUBCAT (..), Sub (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..), Tensor)
import Proarrow.Category.Monoidal.Cut (NegativeAction (..), NegativeCut (..), PositiveAction (..), PositiveCut (..))
import Proarrow.Category.Monoidal.EndoProf (ENDO (..), Endo (..), OnE)
import Proarrow.Category.Monoidal.Rev (RightTensor)
import Proarrow.Category.Monoidal.Strength (Strong (..), second')
import Proarrow.Core
  ( CAT
  , CategoryOf (..)
  , OB
  , Profunctor (..)
  , Promonad (..)
  , dimapDefault
  , obj
  , rmap
  , tgt
  , type (+->)
  , type (:~>)
  )
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Coproduct ((:+:) (..))
import Proarrow.Profunctor.Instance.Day (Day (..), DayUnit (..), day)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted (..), pattern Plain)
import Proarrow.Profunctor.Representable (Rep (..), Representable (..))
import Proarrow.Testing (expect)
import Proarrow.Tools.SMC (consume, liftExpr, mu, plain, produce, runExpr, unPlain, (<|), type F, type G, type (:**))
import Proarrow.Tools.SMC qualified as SMC
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude (Bool (..), Int, ($), (*), (+))

-- Computation arrows must preserve strength. SUBCAT checks only the
-- endpoints. Commands into the underlying profunctor have no such law.
type StrongSub k = SUBCAT (OnE (Strong Tensor) :: OB (ENDO k))
data family ForgetStrong :: StrongSub k +-> (k +-> k)
instance (Monoidal k) => FunctorForRep (ForgetStrong :: StrongSub k +-> (k +-> k)) where
  type ForgetStrong @ SUB (E p) = p
  fmap (Sub (Endo n)) = Prof n

type Command k = Rep (ForgetStrong :: StrongSub k +-> (k +-> k))
type ModelAt k = Plain (Command k)

-- Pick the strength acting on the Id factor locally. Day admits other
-- strengths, so avoid a global instance for Day Id.
newtype FreeStrong a x y = FreeStrong {unFree :: Day Id a x y}
  deriving newtype (Profunctor)

instance (Monoidal k, Profunctor (a :: k +-> k)) => Strong Tensor (FreeStrong a) where
  act @m (FreeStrong (Day @c @d @e @h l (Id i) a r)) =
    FreeStrong $
      Day
        (associatorInv @k @m @c @e . (obj @m ** l))
        (Id (obj @m ** i))
        a
        ((obj @m ** r) . associator @k @m @d @h)
        \\ i
        \\ a

extend :: (Monoidal k, Strong Tensor (w :: k +-> k)) => (a :~> w) -> Day Id a :~> w
extend n (Day @c l (Id i) a r) = dimap l (r . (i ** tgt (n a))) (second' @c (n a)) \\ i

instance (Monoidal k) => Corepresentable (Rep (ForgetStrong :: StrongSub k +-> (k +-> k))) where
  type Rep ForgetStrong %% a = SUB (E (FreeStrong a))
  coindex @_ @b (Rep (Prof n)) = case obj @b of Sub (Endo _) -> Sub (Endo (extend n . unFree))
  corepUniv = Rep (Prof \a -> FreeStrong $ Day leftUnitorInv (Id one) a leftUnitor \\ a)

-- Only the residual output y needs strength here.
distribute
  :: (Monoidal k, Profunctor (z :: k +-> k), Profunctor a, Strong Tensor y)
  => Day z (a :.: y) :~> (Day z a :.: y)
distribute (Day @_ @d f z (a :.: y) g) =
  Day f z a (tgt z ** tgt a) :.: rmap g (second' @d y) \\ z

cut
  :: (Monoidal k, Profunctor (z :: k +-> k), Profunctor a, Strong Tensor y)
  => (x :~> (a :.: y)) -> (Day z a :~> w) -> Day z x :~> (w :.: y)
cut f g (Day l z x r) = case distribute (Day l z (f x) r) of
  za :.: y -> g za :.: y

instance (Monoidal k) => NegativeAction Tensor (Rep (ForgetStrong :: StrongSub k +-> (k +-> k))) where
  cutWithN @(SUB (E _)) @_ @(SUB (E _)) @_ @(SUB (E _)) (Rep (Prof f)) (Rep (Prof g)) =
    Rep (Prof (cut f g))

-- Move the free Id past the residual input, entirely inside Day.
instance (SymMonoidal k) => PositiveAction RightTensor (Rep (ForgetStrong :: StrongSub k +-> (k +-> k))) where
  cutWithP @a @_ @(SUB (E _)) @_ @(SUB (E _)) (Rep (Prof f)) (Rep (Prof g)) =
    Rep (Prof (cut f (extend g . unProf (associator . (swap ** obj @a) . associatorInv . (id ** Prof unFree)))))

-- The producer returns a value and leaves a computation on the right.
-- Consume the value alongside z, keeping that computation last.
program
  :: forall k (a :: k +-> k) x y z w
   . (SymMonoidal k, Profunctor a, Profunctor x, Strong Tensor y, Profunctor z, Strong Tensor w)
  => (x :~> (FreeStrong a :.: y))
  -> (Day z a :~> w)
  -> Day z x :~> (w :.: y)
program f g = unProf (index command)
  where
    command :: Command k (Day z x) (SUB (E (w :.: y)))
    command = unPlain $ runExpr @(ModelAt k) @(F _ :** F _) @(G _ :** G _) \(z, x) ->
      mu \(done, kept) -> SMC.do
        a <- produce @(F a) \next -> (next, kept) <| liftExpr (plain (Rep (Prof f))) x
        done <| liftExpr (plain (Rep (Prof g))) (z, a)

type H = Id :: CAT Type
type X = FreeStrong H :.: H

openCut :: (Int, (Int, Int))
openCut = case program id (extend id) input of
  Id firstStep :.: Id nextStep -> nextStep (firstStep (3, (10, 20)))
  where
    input :: Day H X (Int, (Int, Int)) (Int, (Int, Int))
    input = day (Id (+ 7)) (FreeStrong (day (Id (+ 1)) (Id (+ 3))) :.: Id (\(a, b) -> (a * 2, b * 5)))

-- A discrete category with tensor max. The two diagonal entries
-- distinguish the unit of Day from the unit of composition.
type data Bit = O | L
data B :: CAT Bit where
  Zero :: B O O
  One :: B L L
class Known (a :: Bit) where bit :: B a a
instance Known O where bit = Zero
instance Known L where bit = One
instance CategoryOf Bit where
  type (~>) = B
  type Ob a = Known a
instance Profunctor B where
  dimap = dimapDefault
  r \\ Zero = r
  r \\ One = r
instance Promonad B where
  id = bit
  Zero . f = f
  One . f = f
type family Join (a :: Bit) (b :: Bit) :: Bit where
  Join O b = b
  Join L b = L
instance MonoidalProfunctor B where
  one = Zero
  Zero ** x = x
  One ** _ = One
instance Monoidal Bit where
  type Unit = O
  type a ** b = Join a b
  withOb2 @a @b r = r \\ (bit @a ** bit @b)
  rightUnitor @a = case bit @a of Zero -> Zero; One -> One
  rightUnitorInv @a = case bit @a of Zero -> Zero; One -> One
  associator @a @b @c = case bit @a of Zero -> bit @b ** bit @c; One -> One
  associatorInv @a @b @c = case bit @a of Zero -> bit @b ** bit @c; One -> One
instance SymMonoidal Bit where
  swap @a @b = case (bit @a, bit @b) of
    (Zero, Zero) -> Zero
    (Zero, One) -> One
    (One, Zero) -> One
    (One, One) -> One

type Q = Command Bit
type J = Id :: CAT Bit
type I0 = DayUnit :: CAT Bit
type BOut = SUB (E J) :: StrongSub Bit
type DOut = SUB (E (J :+: J)) :: StrongSub Bit

-- Empty residual contexts. Exercise both SMC cuts through Plain.
pos :: forall a x w. (Profunctor a, Profunctor x, Ob w) => Q x (Q %% a) -> Q a w -> Q x w
pos f g = case cutP @(Restricted (ModelAt Bit)) @a @x @Unit @Unit @w
  (Restricted (Plain (rmap rightUnitorInv f)))
  (Restricted (Plain (lmap leftUnitor g))) of
  Restricted (Plain h) -> dimap leftUnitorInv rightUnitor h

neg :: forall b x w. (Ob b, Profunctor x, Ob w) => Q x b -> Q (Q % b) w -> Q x w
neg f g = case cutN @(Restricted (ModelAt Bit)) @b @x @Unit @Unit @w
  (Restricted (Plain (rmap rightUnitorInv f)))
  (Restricted (Plain (lmap leftUnitor g))) of
  Restricted (Plain h) -> dimap leftUnitorInv rightUnitor h

-- J ≅ F I and the unit map I → J.
feed :: Q J (Q %% I0)
feed = Rep (Prof \(Id i) -> FreeStrong $ Day rightUnitorInv (Id i) (DayUnit Zero Zero) rightUnitor \\ i)

middle :: Q I0 BOut
middle = Rep (Prof \(DayUnit l r) -> Id (r . l))

-- A legal command that changes its tag when strength moves 0 to 1.
tag :: Q J DOut
tag = Rep (Prof \i -> case i of Id Zero -> InjL i; Id One -> InjR i)

-- Both diagonal entries determine the transformation on this base.
observe :: Q J DOut -> (Bool, Bool)
observe (Rep (Prof n)) = (at Zero, at One)
  where
    at :: B a a -> Bool
    at i = case n (Id i) of InjL _ -> False; InjR _ -> True

-- The first bind is the outer cut. Only the order of the binds changes.
tagAfter, tagBefore :: Q J DOut
tagAfter = unPlain $ runExpr @(ModelAt Bit) @(F _) @(G _) \x ->
  mu \done -> SMC.do
    k <- consume @(G BOut) \q -> done <| liftExpr (plain tag) q
    a <- produce @(F I0) \next -> next <| liftExpr (plain feed) x
    k <| liftExpr (plain middle) a
tagBefore = unPlain $ runExpr @(ModelAt Bit) @(F _) @(G _) \x ->
  mu \done -> SMC.do
    a <- produce @(F I0) \next -> next <| liftExpr (plain feed) x
    k <- consume @(G BOut) \q -> done <| liftExpr (plain tag) q
    k <| liftExpr (plain middle) a

test :: TestTree
test =
  testGroup
    "Duoidal cuts"
    [ testProperty "positive cut preserves input and output order" $
        expect "add before scaling" (10, (22, 115)) openCut
    , testProperty "closed cuts agree with the adjunction" $ do
        let end = neg middle tag
        expect "positive" (observe (rmap (coindex end) feed)) (observe (pos @I0 feed end))
        let first = pos @I0 feed middle
        expect "negative" (observe (lmap (index first) tag)) (observe (neg first tag))
    , testProperty "associativity" $ do
        let pass :: Q J BOut
            pass = Rep (Prof id)
            start :: Q I0 (Q %% I0)
            start = corepUniv
            end = neg middle tag
        expect "negative then negative" (observe (neg (neg pass pass) tag)) (observe (neg pass (neg pass tag)))
        expect "negative then positive" (observe (pos @I0 (neg pass feed) end)) (observe (neg pass (pos @I0 feed end)))
        expect
          "positive then positive"
          (observe (pos @I0 (pos @I0 feed start) end))
          (observe (pos @I0 feed (pos @I0 start end)))
    , testProperty "positive then negative can distinguish bracketings" $ do
        expect "tag after extending" (False, True) (observe (neg (pos @I0 feed middle) tag))
        expect "extend after tagging" (False, False) (observe (pos @I0 feed (neg middle tag)))
        expect "consume first" (observe (neg (pos @I0 feed middle) tag)) (observe tagAfter)
        expect "produce first" (observe (pos @I0 feed (neg middle tag))) (observe tagBefore)
    ]
