{-# LANGUAGE AllowAmbiguousTypes #-}

module Examples.Duploid.RowLaws (test) where

import Control.Applicative (empty)
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (Refl))
import Data.Typeable (eqT)
import Examples.Duploid.Additives (caseDual)
import Examples.Duploid.Rows
import Examples.Duploid.Typed (Head (..), Match, Split (..))
import GHC.TypeLits (symbolVal)
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..), IsPN (..), SDuploidObj (..), (•), (◦))
import Proarrow.Category.Instance.Free (FREE (..), withTypeableFreeOb)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..))
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Promonad (..), UN, type (+->))
import Proarrow.Limit.BinaryProduct qualified as Product
import Proarrow.Limit.Terminal (HasTerminalObject (..))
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
  , testBinaryProducts_
  , testCategory
  , testDialogue_
  , testDistributive_
  , testInitialObject
  , testMonoidal_
  , testSymMonoidal_
  , testTerminalObject
  )
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (**), (.), (||))
import Prelude qualified as P

-- Two opaque commands on each block. Equality checks the argument
-- type as well as the name. Type reflection is confined to the fixture.
data Op (a :: Formula) where
  Op :: (Known a) => Bool -> Op a
sameType :: forall (x :: Formula) y. (Known x, Known y) => Maybe (x :~: y)
sameType = withTypeableFreeOb @x (withTypeableFreeOb @y eqT)

match :: Match Op
match (Op x) (Op y) | x == y = sameType
match _ _ = Nothing

type K = Forms Op
type D = DUPLOID (Pole @K)
type V = P (Fm A) :: D
type C = N (OP (Fm A)) :: D

sameCommand :: Duploid (a :: D) b -> Duploid a b -> Bool
sameCommand (Duploid (Pole f)) (Duploid (Pole g)) = equal match f g

type A = EMB "a" :: Formula
type I = Unit :: Formula
type B = I || I
type Z = InitialObject :: Formula
type Arr a b = NF (Fm a :: K) (Fm b)

name :: forall a. (Known a) => String
name = case shape @a of
  SUnit -> "I"
  SZero -> "0"
  SAtom @s -> symbolVal (Proxy @s)
  SDual @t -> name @t ++ "^"
  STensor @l @r -> "(" ++ name @l ++ " * " ++ name @r ++ ")"
  SSum @l @r -> "(" ++ name @l ++ " + " ++ name @r ++ ")"

-- Show the actual partition and the order of alternatives on failure.
route :: Split x l r -> String
route Zero = ""
route L = "L"
route R = "R"
route (Branch i j _ _) = route i ++ route j

render :: Val Op x a -> String
render (Star _) = "()"
render (Var _) = "x"
render (InL v) = "inl " ++ render v
render (InR v) = "inr " ++ render v
render (PairV p l r) = route p ++ "(" ++ render l ++ "," ++ render r ++ ")"
render (Box @_ @a _ k) = show [entry (k i) | Some i <- rows @a]
  where
    entry :: Call Op y -> String
    entry (Call hd p v) = case hd of
      Bound -> route p ++ " " ++ render v
      Named (Op e) -> show e ++ " " ++ render v

instance Testable K where
  showOb @(Fm x) = name @x
  genSome =
    genSomeDef
      @'[Fm I, Fm (Dual A), Fm (Dual B), Fm (Dual (A || Z)), Fm (Dual (A ** B)), Fm (Dual I || Dual A), Fm (Dual Z)]
instance TestableProfunctor (NF :: K +-> K)
instance TestingEqShow (NF (a :: K) b) where
  eqP l r = pure (equal match l r)
  showP (NF @x f) = show [render (f i) | Some i <- rows @x]

samples :: forall x y. (Known x, Known y) => [Arr x y]
samples = [id | Just Refl <- [sameType @x @y]] ++ initial ++ outputs
  where
    initial :: [Arr x y]
    initial = case shape @x of
      SZero -> [initiate]
      _ -> []
    outputs :: [Arr x y]
    outputs = case shape @y of
      SDual @b -> [curryDual @K @(Fm x) @(Fm b) (command (Op e)) | e <- [False, True]]
      SSum @l @r ->
        [lft @K @(Fm l) @(Fm r) . f | f <- samples @x @l]
          ++ [rgt @K @(Fm l) @(Fm r) . f | f <- samples @x @r]
      _ -> []

instance (Ob a, Ob b) => TestableType (NF (a :: K) b) where
  gen = case samples @(UN Fm a) @(UN Fm b) of
    [] -> empty
    xs -> optGen xs

instance Testable D where
  showOb @x = case pn @x of
    SP @(Fm a) -> "P " ++ name @a
    SN @(OP (Fm b)) -> "N " ++ name @b
  genSome = genSomeDef @'[P (Fm A), N (OP (Fm A)), P (Fm B), N (OP (Fm B)), P (Fm (Dual A)), N (OP (Fm (Dual B)))]
instance TestableProfunctor (Duploid :: D +-> D)
instance TestingEqShow (Duploid (a :: D) b) where
  eqP f g = pure (sameCommand f g)
  showP (Duploid (Pole f)) = showP f
instance (Ob a, Ob b) => TestableType (Duploid (a :: D) b) where
  gen =
    withPosOb @a $
      withNegOb @b $
        optGen [Duploid (Pole (command (Op e))) | e <- [False, True]]

-- T = D 0. At grade one of the graded-set model, exactly one
-- factor of T ** T holds the token. Read its destination from the split.
type T = Dual Z
type TT = T ** T
data Side = OnLeft | OnRight deriving (Eq, Show)

destination :: Split T l r -> Side
destination L = OnLeft
destination R = OnRight

gradeOne :: Arr TT TT -> Side -> Side
gradeOne (NF f) = case f (RP RD RD) of
  PairV (Branch i j _ _) _ _ -> \case
    OnLeft -> destination i
    OnRight -> destination j

-- On this flat arena, the only observable move after the input
-- is the chosen output tag. The two empty consumers have no replies.
opening :: Arr TT (TT || TT) -> Side
opening (NF f) = case select (f (RP RD RD)) of
  Selected RL{} _ -> OnLeft
  Selected RR{} _ -> OnRight

routings :: [(Arr TT TT, Side -> Side)]
routings =
  let collect = terminate @K @(Fm TT)
      emptyBox = terminate @K @(Fm I)
  in [ (id, P.id)
     , (swap, \case OnLeft -> OnRight; OnRight -> OnLeft)
     , ((collect ** emptyBox) . rightUnitorInv, const OnLeft)
     , ((emptyBox ** collect) . leftUnitorInv, const OnRight)
     ]

test :: TestTree
test =
  testGroup
    "Typed additive forms"
    [ testCategory @K
    , testMonoidal_ @K
    , testSymMonoidal_ @K
    , testDialogue_ @K
    , testInitialObject @K
    , testTerminalObject @K
    , testBinaryCoproducts_ @K
    , testDistributive_ @K
    , testGroup "Polarised" [testInitialObject @D, testTerminalObject @D, testBinaryCoproducts_ @D, testBinaryProducts_ @D]
    , testProperty "a consumer selects the tagged alternative" $ do
        let l = command (Op False) :: Arr I (Dual I)
            r = command (Op True) :: Arr I (Dual I)
            v = curryDual @K @(Fm I) @(Fm B) ((l ||| r) . leftUnitor)
            apply tag = applyDual @K @(Fm B) . (v ** tag) . rightUnitorInv
        check "different heads" (not (equal match l r))
        check "left" (equal match (apply (lft @K @(Fm I) @(Fm I))) l)
        check "right" (equal match (apply (rgt @K @(Fm I) @(Fm I))) r)
    , testProperty "branches may route the same spectator differently" $ do
        let l = command (Op True) :: Arr (A ** A) (Dual I)
            r = l . swap
            byCases = caseDual @(Fm A :: K) @(Fm A) @(Fm A) @(Fm I) l r
            byDistribution = (l ||| r) . distL @K @(Fm A) @(Fm A) @(Fm A)
        check "different ports" (not (equal match l r))
        check "agreement" (equal match byCases byDistribution)
    , testProperty "products and coproducts preserve the two mixed schedules" $ do
        let p = Duploid (Pole (command (Op False))) :: Duploid V V
            h = Duploid (Pole (command (Op False))) :: Duploid V C
            q = Duploid (Pole (command (Op True))) :: Duploid C C
            l = (q ◦ h) • p
            r = q ◦ (h • p)
            paired = l Product.&&& r
            cases = l ||| r
        check "different schedules" (not (sameCommand l r))
        check "fst" (sameCommand (Product.fst @D @C @C ◦ paired) l)
        check "snd" (sameCommand (Product.snd @D @C @C ◦ paired) r)
        check "left" (sameCommand (cases • lft @D @V @V) l)
        check "right" (sameCommand (cases • rgt @D @V @V) r)
    , testProperty "flat arenas forget how empty consumers divide the inputs" $ do
        let sides = [OnLeft, OnRight]
            l = lft @K @(Fm TT) @(Fm TT)
            r = rgt @K @(Fm TT) @(Fm TT)
        check "arena keeps exactly the tag" $
          and [opening (l . f) == OnLeft && opening (r . f) == OnRight | (f, _) <- routings]
        check "grade one sees all four functions" $
          and [gradeOne f x == u x | (f, u) <- routings, x <- sides]
        check "row equality agrees with grade one" $
          and [equal match f g == (map u sides == map v sides) | (f, u) <- routings, (g, v) <- routings]
        check "all sixteen composites" $
          and [gradeOne (g . f) x == v (u x) | (f, u) <- routings, (g, v) <- routings, x <- sides]
    , testProperty "empty alternatives retain distinct outer partitions" $ do
        let t = terminate @K @(Fm A)
            e = terminate @K @(Fm I)
        check "different captures" (not (equal match ((t ** e) . rightUnitorInv) ((e ** t) . leftUnitorInv)))
    ]
