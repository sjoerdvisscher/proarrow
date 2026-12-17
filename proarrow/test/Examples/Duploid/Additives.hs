{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Pairing and contextual case analysis for negative results. No operation
-- assumes that tensor preserves coproducts.
module Examples.Duploid.Additives (pairDual, caseDual, absurdDual, test) where

import Data.Vec.Lazy (Vec (..))
import Proarrow.Category.Instance.FinRel (FINREL, FinRel (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), transpose)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Promonad (..))
import Proarrow.Testing (check)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (**), (.), (||))

-- D (A + B) is the product of D A and D B, with projections
-- dual lft and dual rgt. Transposition turns pairing into copairing.
pairDual
  :: forall {k} (a :: k) b x
   . (Dialogue k, HasBinaryCoproducts k, Ob a, Ob b, Ob x)
  => (x ~> Dual a) -> (x ~> Dual b) -> x ~> Dual (a || b)
pairDual f g =
  withObCoprod @k @a @b $
    transpose @(a || b) @x (transpose @x @a f ||| transpose @x @b g)

-- Move the spectator X into the answer, copair, then move it back.
caseDual
  :: forall {k} (x :: k) a b c
   . (Dialogue k, HasBinaryCoproducts k, Ob x, Ob a, Ob b, Ob c)
  => (x ** a ~> Dual c) -> (x ** b ~> Dual c) -> x ** (a || b) ~> Dual c
caseDual l r =
  withObCoprod @k @a @b $
    linDistInv @k @(a || b) @x @c
      (linDist @k @a @x @c (l . swap @k @a @x) ||| linDist @k @b @x @c (r . swap @k @b @x))
      . swap @k @x @(a || b)

absurdDual
  :: forall {k} (x :: k) c
   . (Dialogue k, HasInitialObject k, Ob x, Ob c)
  => x ** InitialObject ~> Dual c
absurdDual =
  withOb2 @k @x @c $
    withObDual @k @(x ** c) $
      linDistInv @k @InitialObject @x @c initiate . swap @k @x @InitialObject

-- Two independent binary choices and a two-point answer. Each cell
-- can be any of the four relations from a singleton to the answer.
type I = Unit :: FINREL
type B = I || I
type Cell = FinRel (I ** I) (Dual B)

row :: Cell -> Cell -> FinRel (B ** I) (Dual B)
row f g = caseDual @I @I @I @B f g . swap @FINREL @B @I

table :: Cell -> Cell -> Cell -> Cell -> FinRel (B ** B) (Dual B)
table a b c d = caseDual @B @I @I @B (row a b) (row c d)

test :: TestTree
test =
  testGroup
    "Additive commands"
    [ testProperty "restriction recovers every cell and independent cases commute" $ do
        let cells = [FinRel (n ::: VNil) | n <- [minBound .. maxBound]] :: [Cell]
            l = lft @FINREL @I @I
            r = rgt @FINREL @I @I
            agrees a b c d =
              let t = table a b c d
              in t . (l ** l) == a
                   && t . (r ** l) == b
                   && t . (l ** r) == c
                   && t . (r ** r) == d
                   && t == table a c b d . swap @FINREL @B @B
        check "all 256 tables" (length cells == 4 && and [agrees a b c d | a <- cells, b <- cells, c <- cells, d <- cells])
    , testProperty "an empty choice has one command even with spectators" $
        check "empty domain" (absurdDual @B @B == FinRel VNil)
    ]
