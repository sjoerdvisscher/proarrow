-- | Small cut-free fragments from AdditiveIsoMix.md. Explore both
-- directions of the equations, independently of any normalisation order.
module Examples.Duploid.AdditiveIsoMix (test) where

import Data.List (intersect, sort, (\\))
import Data.Set qualified as Set
import Proarrow.Testing (check)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude

closure :: (Ord a) => (a -> [a]) -> a -> Set.Set a
closure step start = go Set.empty [start]
  where
    go seen [] = seen
    go seen (x : xs)
      | Set.member x seen = go seen xs
      | otherwise = go (Set.insert x seen) (step x ++ xs)

-- A call (i,j) consumes k_i : D A and x_j : A.
type Edge = (Int, Int)
type Calls = [Edge]

-- Outer calls and the visible calls in each of two alternatives.
-- A terminal argument in a row owns every unused port of that row.
data Table = Table Calls Calls Calls deriving (Eq, Ord, Show)

insert :: Edge -> Calls -> Calls
insert e es = sort (e : es)

-- Every reachable table is linear: a port is either in an outer
-- edge, in one edge per alternative, or captured by that row's T.
moves :: Int -> (Bool, Bool) -> Table -> [Table]
moves n (left, right) (Table p l r) =
  [Table (insert e p) (l \\ [e]) (r \\ [e]) | e <- intersect l r]
    ++ [Table (p \\ [e]) (insert e l) (insert e r) | e <- p]
    ++ [Table p l' r | left, l' <- change l]
    ++ [Table p l r' | right, r' <- change r]
  where
    change es =
      [es \\ [e] | e <- es]
        ++ [insert (i, j) es | i <- free fst, j <- free snd]
      where
        free project = [1 .. n] \\ map project (p ++ es)

factor :: Table -> Table
factor (Table p l r) = Table (sort (p ++ common)) (l \\ common) (r \\ common)
  where
    common = intersect l r

-- Two terminal outputs. Record only the ports captured on the left.
-- The other output owns the complement. Move one complete cut at a time.
data Port = K Int | X Int deriving (Eq, Ord, Show)

transfer :: [Port] -> [Port] -> [[Port]]
transfer universe left = give left ++ map (universe \\) (give (universe \\ left))
  where
    give side = [side \\ [k, x] | k@K{} <- side, x@X{} <- side]

test :: TestTree
test =
  testGroup
    "Additive IsoMix"
    [ testProperty "nonempty rows have one maximal common factor" $ do
        let straight = [(1, 1), (2, 2), (3, 3)]
            crossed = [(1, 1), (2, 3), (3, 2)]
            orbit = closure (moves 3 (False, False)) (Table [] straight crossed)
        check
          "one common cut"
          (Set.size orbit == 2 && Set.map factor orbit == Set.singleton (Table [(1, 1)] [(2, 2), (3, 3)] [(2, 3), (3, 2)]))
    , testProperty "a terminal can hide a common factor" $ do
        let cut = [(1, 1)]
            hidden = Table [] [] cut
            outside = Table cut [] []
            orbit = closure (moves 1 (True, False)) hidden
        check "three placements" (Set.size orbit == 3 && Set.member outside orbit)
        check "visible factoring misses the equation" (factor hidden /= factor outside)
    , testProperty "two empty tables can change a matching" $ do
        let start = Table [(1, 1), (2, 2)] [] []
            end = Table [(1, 2), (2, 1)] [] []
        check "rematch through the terminals" (Set.member end (closure (moves 2 (True, True)) start))
        check "one visible row fixes the matching" (Set.notMember end (closure (moves 2 (True, False)) start))
    , testProperty "moving cuts towards one terminal has two irreducible outcomes" $ do
        let ports = [K 1, X 1, X 2]
            orbit = closure (transfer ports) ports
        check "overlapping cuts" (orbit == Set.fromList [ports, [X 1], [X 2]])
    ]
