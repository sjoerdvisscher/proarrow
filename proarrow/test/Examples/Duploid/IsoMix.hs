{-# LANGUAGE AllowAmbiguousTypes #-}

-- | IsoMix with binary sums. Interpret typed arrows by
-- evaluation and quote at the boundary, including under consumers.
module Examples.Duploid.IsoMix (Syntax, Value (..), Call (..), Head (..), Slot, Result, direct, test) where

import Control.Applicative (empty)
import Data.List (sort)
import Data.List qualified as List
import Data.List.NonEmpty (NonEmpty (..))
import Data.List.NonEmpty qualified as NE
import Data.Proxy (Proxy (..))
import Data.Typeable (Typeable, eqT, typeRep, (:~:) (Refl))
import Examples.Duploid.Additives (caseDual)
import Examples.Duploid.Focused (NoArrows)
import GHC.TypeLits (KnownSymbol, Symbol)
import Proarrow.Category.Instance.Free (FREE (..), Free, fold)
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), tripleNeg)
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..), IsoMixStructures, dualityCounitDefault)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), dimapDefault, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Profunctor.Representable (Rep)
import Proarrow.Testing
  ( Testable (..)
  , TestableProfunctor
  , TestableType (..)
  , TestingEqShow (..)
  , check
  , genSomeDef
  , optGen
  )
import Proarrow.Testing.Laws
  ( testBinaryCoproducts_
  , testCategory
  , testDialogue_
  , testIsoMix_
  , testMonoidal_
  , testSymMonoidal_
  )
import Proarrow.Tools.Diagrams.Dot (SymRefl (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (fmap, id, (**), (.), (||))
import Prelude qualified as H

-- A block with no surviving ports is canonically I, as are all its
-- iterated negations.
type data Ty = At Symbol | I | T Ty Ty | D Ty | S Ty Ty

type A = At "a"

data Shape a where
  Atom :: Shape (At s)
  Trivial :: Shape I
  Tensor :: (Known a, Known b) => Shape (T a b)
  Sum :: (Known a, Known b) => Shape (S a b)
  Consumer :: (Known a) => Shape (D a)

class (Typeable a) => Known (a :: Ty) where
  shape :: Shape a

instance (KnownSymbol s) => Known (At s) where shape = Atom
instance Known I where shape = Trivial
instance (Known a, Known b) => Known (T a b) where shape = Tensor
instance (Known a) => Known (D a) where shape = Consumer

instance (Known a, Known b) => Known (S a b) where shape = Sum

-- Two empty alternatives are still distinguishable. Only a single
-- empty row can be identified with the tensor unit.
unitBlock :: forall a. (Known a) => Bool
unitBlock = case shape @a of
  Atom -> False
  Trivial -> True
  Tensor @l @r -> unitBlock @l && unitBlock @r
  Consumer @b -> unitBlock @b
  Sum -> False

-- Levels name freshly reflected inputs. On leaving a binder, convert
-- just its own level to indices. Moving a closed call across the binder
-- then leaves all its internal references unchanged.
type Slot = (Int, Int)
data Value v = Wire v | Tag Bool | Lam (NonEmpty [Call (Either Int v)]) deriving (Eq, Ord, Show, Functor, Foldable)
data Head v = Port v | Op String deriving (Eq, Ord, Show, Functor, Foldable)
data Call v = Call (Head v) [Value v] deriving (Eq, Ord, Show, Functor, Foldable)
type Result a = (a, [Call Slot])

-- Factor only identical calls independent of the argument in every
-- alternative. List difference counts occurrences, unlike intersect.
abstract :: Int -> NonEmpty [Call Slot] -> Result [Value Slot]
abstract d rows = ([Lam (H.fmap residual rows)], outside)
  where
    first :| rest = rows
    outside = foldl' common (filter (all ((/= d) . fst)) first) rest
    common xs ys = xs List.\\ (xs List.\\ ys)
    residual cs = canonical (map (H.fmap bind) (cs List.\\ outside))
    bind x@(level, i)
      | level == d = Left i
      | otherwise = Right x

-- Binding can change the order of the free names inside nested boxes.
canonical :: (Ord v) => [Call v] -> [Call v]
canonical cs = sort [Call h (map tidy args) | Call h args <- cs]

tidy :: (Ord v) => Value v -> Value v
tidy (Lam cs) = Lam (H.fmap canonical cs)
tidy x = x

-- Values at evaluation time. A consumer receives the current scope
-- when applied, since its argument may itself contain consumers.
data Sem a where
  V :: Slot -> Sem (At s)
  U :: Sem I
  P :: Sem a -> Sem b -> Sem (T a b)
  L :: Sem a -> Sem (S a b)
  R :: Sem b -> Sem (S a b)
  K :: (Int -> Sem a -> [Call Slot]) -> Sem (D a)

-- A tensor threads the next free slot through each row separately.
-- A consumer is a single port until its own argument is supplied.
reflect :: forall a. (Known a) => Int -> Int -> NonEmpty (Sem a, Int)
reflect d i = case shape @a of
  Atom -> pure (V (d, i), i + 1)
  Trivial -> pure (U, i)
  Tensor -> do
    (x, j) <- reflect d i
    (y, k) <- reflect d j
    pure (P x y, k)
  Sum -> H.fmap (\(x, j) -> (L x, j)) (reflect d i) <> H.fmap (\(y, j) -> (R y, j)) (reflect d i)
  Consumer @b
    | unitBlock @b -> pure (K (\n x -> snd (quote n x)), i)
    | otherwise -> pure (K (invoke (Port (d, i))), i + 1)

invoke :: (Known a) => Head Slot -> Int -> Sem a -> [Call Slot]
invoke h d v = case quote d v of (xs, cs) -> Call h xs : cs

quote :: forall a. (Known a) => Int -> Sem a -> Result [Value Slot]
quote d v = case (shape @a, v) of
  (Atom, V x) -> ([Wire x], [])
  (Trivial, U) -> ([], [])
  (Tensor, P x y) -> case (quote d x, quote d y) of
    ((xs, p), (ys, q)) -> (xs ++ ys, p ++ q)
  (Sum, L x) -> case quote d x of (xs, p) -> (Tag False : xs, p)
  (Sum, R y) -> case quote d y of (ys, p) -> (Tag True : ys, p)
  (Consumer @b, K k)
    | unitBlock @b -> ([], k d (fst (NE.head (reflect d 0))))
    | otherwise -> abstract (d + 1) (H.fmap (k (d + 1) . fst) (reflect (d + 1) 0))

data Eval a b where
  E :: (Known a, Known b) => (Int -> Sem a -> Result (Sem b)) -> Eval a b

normal :: Eval a b -> NonEmpty (Result [Value Slot])
normal (E f) = do
  (x, _) <- reflect 0 0
  let (v, cs) = f 0 x
      (vs, extra) = quote 0 v
  pure (vs, canonical (cs ++ extra))

instance CategoryOf Ty where
  type (~>) = Eval
  type Ob a = Known a
instance Profunctor Eval where
  dimap = dimapDefault
  r \\ E{} = r
instance Promonad Eval where
  id = E (\_ x -> (x, []))
  E g . E f = E (\d x -> case f d x of (y, p) -> case g d y of (z, q) -> (z, p ++ q))
instance MonoidalProfunctor Eval where
  one = id
  E f ** E g = E (\d (P x y) -> case (f d x, g d y) of ((a, p), (b, q)) -> (P a b, p ++ q))
instance Monoidal Ty where
  type Unit = I
  type a ** b = T a b
  withOb2 r = r
  leftUnitor = E (\_ (P U x) -> (x, []))
  leftUnitorInv = E (\_ x -> (P U x, []))
  rightUnitor = E (\_ (P x U) -> (x, []))
  rightUnitorInv = E (\_ x -> (P x U, []))
  associator = E (\_ (P (P x y) z) -> (P x (P y z), []))
  associatorInv = E (\_ (P x (P y z)) -> (P (P x y) z, []))
instance SymMonoidal Ty where
  swap = E (\_ (P x y) -> (P y x, []))
instance Dialogue Ty where
  type Dual a = D a
  withObDual r = r
  applyDual = E (\d (P (K k) x) -> (K (\_ _ -> []), k d x))
  curryDual (E f) = E (\_ x -> (K (\d y -> case f d (P x y) of (K k, p) -> p ++ k d U), []))
instance IsoMix Ty where
  dualUnit = E (\d (K k) -> (U, k d U))
  dualUnitInv = E (\_ U -> (K (\_ _ -> []), []))
  dualityCounit @a = dualityCounitDefault @a

instance HasBinaryCoproducts Ty where
  type a || b = S a b
  withObCoprod r = r
  lft = E (\_ x -> (L x, []))
  rgt = E (\_ x -> (R x, []))
  E f ||| E g = E (\d -> \case L x -> f d x; R y -> g d y)

type Syntax = FREE IsoMixStructures NoArrows

data family Interpret :: Symbol +-> Ty
instance FunctorForRep Interpret where
  type Interpret @ s = At s
  fmap SymRefl = id

-- The multiplicative source has exactly one row.
direct :: Free (a :: Syntax) b -> Result [Value Slot]
direct f = NE.head (normal (fold @IsoMixStructures @(Rep Interpret) (\case {}) f))

-- An opaque operation consumes its entire input. Include the input type
-- in its name because different types can have the same flattened shape.
op :: forall a. (Known a) => String -> Eval a I
op s = E (\d x -> (U, invoke (Op (s ++ show (typeRep (Proxy @a)))) d x))

instance Testable Ty where
  showOb @a = show (typeRep (Proxy @a))
  genSome =
    genSomeDef
      @'[ I
        , D I
        , D (D I)
        , T I I
        , D A
        , D (D A)
        , D (T A A)
        , D (T (D A) A)
        , D (D (D A))
        , D (T (D (D I)) (D A))
        , B
        , D B
        , S (D A) I
        , D (S A I)
        , T B B
        ]
instance TestableProfunctor (Eval :: Ty +-> Ty)
instance TestingEqShow (Eval a b) where
  eqP f g = pure (normal f == normal g)
  showP = show . normal
instance (Known a, Known b) => TestableType (Eval a b) where
  gen = case samples @a @b of
    [] -> empty
    xs -> optGen xs

samples :: forall a b. (Known a, Known b) => [Eval a b]
samples = identical ++ concatMap other ["p", "q"]
  where
    identical = case eqT @a @b of Just Refl -> [id]; Nothing -> []
    other :: String -> [Eval a b]
    other s = case shape @b of
      Atom -> []
      Trivial -> [op s]
      Tensor @l @r -> [(f ** g) . rightUnitorInv | f <- take 2 (samples @a @l), g <- take 2 (samples @I @r)]
      Sum @l @r -> [lft @Ty @l @r . f | f <- samples @a @l] ++ [rgt @Ty @l @r . f | f <- samples @a @r]
      Consumer @x -> [curryDual @Ty @a @x (dualUnitInv . op s)]

type B = S I I

type X = EMB "a" :: Syntax

-- FREE supplies the operations for binary coproducts. The target also
-- distributes tensor over them. FREE's Distributive requires zero.
type Binary = HasBinaryCoproducts ': IsoMixStructures
type Source = FREE Binary NoArrows
type Bit = Unit || Unit :: Source
type Input = EMB "a" :: Source

binary :: Free (a :: Source) b -> NonEmpty (Result [Value Slot])
binary f = normal (fold @Binary @(Rep Interpret) (\case {}) f)

dist :: (Known a, Known b, Known c) => Eval (T a (S b c)) (S (T a b) (T a c))
dist = E (\_ -> \case P x (L y) -> (L (P x y), []); P x (R z) -> (R (P x z), []))

-- Each branch receives the same captures. Selection must recover the
-- original multiset, including repetitions, even after common calls
-- have moved out through a box passed to a higher-order consumer.
box :: Eval I I -> Eval I I -> Eval I (D B)
box p q = curryDual @Ty @I @B (dualUnitInv . (p ||| q) . leftUnitor)

selectBit :: Eval I B -> Eval (D B) I
selectBit i = dualityCounit @Ty @B . (id ** i) . rightUnitorInv

binaryTests :: TestTree
binaryTests =
  testGroup
    "Binary sums"
    [ testProperty "FREE distinguishes empty alternatives and their order" $ do
        let l = lft @Source @Unit @Unit
            r = rgt @Source @Unit @Unit
            h = dualityCounit @Source @Bit
            choose i = h . (id ** i) . rightUnitorInv
        check "unit tags" (binary (id :: Free Bit Bit) == (([Tag False], []) :| [([Tag True], [])]))
        check "one input port, two possible calls" (binary (choose l) /= binary (choose r))
        check "eta" (binary (curryDual @Source @(Dual Bit) @Bit (dualUnitInv . h)) == binary (id :: Free (Dual Bit) (Dual Bit)))
    , testProperty "FREE factors a structural call across both alternatives" $ do
        let p = dualityCounit @Source @Input
            entry = dualUnitInv . p . rightUnitor
            inside = curryDual @Source @(Dual Input ** Input) @Bit (caseDual @(Dual Input ** Input) @Unit @Unit @Unit entry entry)
            outside = curryDual @Source @Unit @Bit (dualUnitInv . (id ||| id) . leftUnitor) . p
        check
          "one outer call and empty entries"
          (binary inside == pure ([Lam ([] :| [[]])], [Call (Port (0, 0)) [Wire (0, 1)]]))
        check "common call" (binary inside == binary outside)
    , testProperty "each row numbers the following ports independently" $ do
        let f = id :: Eval (T (S A I) A) (T (S A I) A)
        check "offsets" (normal f == (([Tag False, Wire (0, 0), Wire (0, 1)], []) :| [([Tag True, Wire (0, 0)], [])]))
    , testProperty "identical bound slots in different alternatives cannot escape" $ do
        let e = applyDual @Ty @A
            f = curryDual @Ty @(D A) @(S A A) (caseDual @(D A) @A @A @I e e)
            entry = [Call (Port (Right (0, 0))) [Wire (Left 0)]]
        check "one call per entry" (normal f == pure ([Lam (entry :| [entry])], []))
    , testProperty "binary tensor distribution and its inverse" $ do
        let split = dist @B @(D B) @I
            join = (id @Eval @B ** lft @Ty @(D B) @I) ||| (id @Eval @B ** rgt @Ty @(D B) @I)
            splitR = ((lft . swap) ||| (rgt . swap)) . split . swap
            joinR = (lft @Ty @(D B) @I ** id @Eval @B) ||| (rgt @Ty @(D B) @I ** id @Eval @B)
        check "right tensor" (normal (joinR . splitR) == normal (id :: Eval (T (S (D B) I) B) (T (S (D B) I) B)))
        check "right sum" (normal (splitR . joinR) == normal (id :: Eval (S (T (D B) B) (T I B)) (S (T (D B) B) (T I B))))
        check "tensor" (normal (join . split) == normal (id :: Eval (T B (S (D B) I)) (T B (S (D B) I))))
        check "sum" (normal (split . join) == normal (id :: Eval (S (T B (D B)) (T B I)) (S (T B (D B)) (T B I))))
    , testProperty "all pairs of small multisets factor and select" $ do
        let p = op @I "p"
            q = op @I "q"
            bag i j = foldr (.) id (replicate i p ++ replicate j q)
            pairs = [(i, j) | i <- [0 .. 2], j <- [0 .. 2]]
            -- Independently select the quoted entries. The unit payload
            -- binds no slots, so only the operation names remain.
            names cs = sort [s | Call (Op s) [] <- cs]
            expected f = names (snd (NE.head (normal f)))
            agrees ((i, j), (k, l)) =
              let a = min i k
                  b = min j l
                  f = box (bag i j) (bag k l)
                  g = box (bag (i - a) (j - b)) (bag (k - a) (l - b)) . bag a b
                  h = dualityCounit @Ty @(D B)
              in normal f == normal g
                   && normal (h . (id ** f)) == normal (h . (id ** g))
                   && normal (selectBit lft . f) == normal (bag i j)
                   && normal (selectBit rgt . f) == normal (bag k l)
                   && case normal f of
                     ([Lam (x :| [y])], z) :| [] ->
                       length z == a + b
                         && names x == expected (bag (i - a) (j - b))
                         && names y == expected (bag (k - a) (l - b))
                         && names z == expected (bag a b)
                     _ -> False
        check "81 tables" (all agrees [(x, y) | x <- pairs, y <- pairs])
    , testProperty "substitution can expose a new common factor" $ do
        let p = op @I "p"
            q = op @I "q"
            -- Restrict a three-entry box to its first two entries.
            triple a b c = curryDual @Ty @I @(S B I) (dualUnitInv . ((a ||| b) ||| c) . leftUnitor)
            pre = dual @Ty @B @(S B I) lft
            f = triple p p q
        check "no factor before restriction" (null (snd (NE.head (normal f))))
        check "new common call" (normal (pre . f) == normal (box id id . p))
        check "different branches survive" (normal (pre . triple p q q) /= normal (pre . triple q p q))
    ]

test :: TestTree
test =
  testGroup
    "IsoMix with binary sums"
    [ binaryTests
    , testCategory @Ty
    , testMonoidal_ @Ty
    , testSymMonoidal_ @Ty
    , testDialogue_ @Ty
    , testIsoMix_ @Ty
    , testBinaryCoproducts_ @Ty
    , testProperty "FREE can tensor two counits in either order" $ do
        let e = dualityCounit @Syntax @X
            both = leftUnitor . (e ** e)
            (vs, cs) = direct both
        check "two surviving calls" (null vs && length cs == 2)
        check "interchange" (direct both == direct (both . swap))
        check "unit" (direct (dualUnit @Syntax . dualUnitInv) == ([], []))
    , testProperty "independent calls can leave a nested consumer" $ do
        let e = dualityCounit @Syntax @X
            w = curryDual @Syntax @(Dual X ** X) @(Dual X ** X) (dualUnitInv . leftUnitor . (e ** e))
            h = dualityCounit @Syntax @(Dual (Dual X ** X))
            g = h . (id ** w)
            separated = (h . (id ** curryDual @Syntax @Unit @(Dual X ** X) (dualUnitInv . e . leftUnitor))) . (id ** e)
        check "extrusion through an argument" (direct g == direct separated)
    , testProperty "independent calls commute and retain multiplicity" $ do
        let p = op @I "p"
            q = op @I "q"
        check "commute" (normal (p . q) == normal (q . p))
        check "twice" (normal (p . p) /= normal p)
    , testProperty "a call independent of a bound argument escapes" $ do
        let p = op @A "p"
            q = op @A "q"
            split = curryDual @Ty @A @A (dualUnitInv . leftUnitor . (p ** q))
            outside = curryDual @Ty @I @A (dualUnitInv . q . leftUnitor) . p
        check "scope" (normal split == normal outside)
    , testProperty "dependent calls retain both orders even without named operations" $ do
        -- h : DDD A and k : DD A. Compare h(k) with k(λx. h(λy. y(x))).
        let lam cs = Lam (pure cs)
            outerH = dualityCounit @Syntax @(Dual (Dual X))
            outerK = dualityCounit @Syntax @(Dual X) . (id ** tripleNeg @X) . swap
            sendToY = lam [Call (Port (Right (Left 0))) [Wire (Left 0)]]
            sendToX = lam [Call (Port (Left 0)) [Wire (Right (Left 0))]]
            etaK = lam [Call (Port (Right (0, 1))) [sendToY]]
            restrictedH = lam [Call (Port (Right (0, 0))) [sendToX]]
        check "h first" (direct outerH == ([], [Call (Port (0, 0)) [etaK]]))
        check "k first" (direct outerK == ([], [Call (Port (0, 1)) [restrictedH]]))
    , testProperty "unit-only negations have no ports" $ do
        check "iterated" (normal (id :: Eval (D (D I)) (D (D I))) == pure ([], []))
        let f = curryDual @Ty @A @I (dualUnitInv . op "p" . rightUnitor)
        check "effect" (normal f == normal (op @A "p"))
        let g = dualityCounit @Ty @(D I) . (id ** f)
        check "consumed" (normal g == normal f)
    ]
