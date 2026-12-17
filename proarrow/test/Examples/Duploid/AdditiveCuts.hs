-- | Erased experiment for the substitution argument in Additives.md.
-- Row indices stand for complete choices of the exposed tags. As in
-- Hereditary, Left is local to the binder and Right is captured.
module Examples.Duploid.AdditiveCuts (test) where

import Data.List (sortBy)
import Data.Set (Set)
import Data.Set qualified as Set
import Proarrow.Testing (check)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude

-- Store the domain of a closure even when its table has no rows.
-- In the intrinsic syntax the surrounding partition gives this domain.
data Port v = Wire v | Named String | Box (Set v) [(Int, Call (Either Int v))]
  deriving (Eq, Show)
data Call v = Call (Port v) Int [Port v]
  deriving (Eq, Show)

domain :: Port v -> Set v
domain (Wire x) = Set.singleton x
domain (Named _) = Set.empty
domain (Box xs _) = xs

-- Check disjointness within a row and exact reuse across alternatives.
linear :: (Ord v) => Set v -> Call v -> Bool
linear xs (Call h _ vs) =
  Set.unions ds == xs && sum (map Set.size ds) == Set.size xs && all valid (h : vs)
  where
    ds = map domain (h : vs)
    valid (Box captured rows) =
      all
        ( \(n, c) ->
            linear (Set.map Right captured <> Set.fromList [Left i | i <- [0 .. n - 1]]) c
        )
        rows
    valid _ = True

rename :: (Ord w) => (v -> w) -> Port v -> Port w
rename f (Wire x) = Wire (f x)
rename _ (Named e) = Named e
rename f (Box xs rows) =
  Box
    (Set.map f xs)
    [(n, Call (rename lift h) i (map (rename lift) vs)) | (n, Call h i vs) <- rows]
  where
    lift = either Left (Right . f)

-- Delayed substitution leaves the exposed cuts in place for the
-- all-orders check. Hereditary substitution contracts them immediately.
data Mode = Delayed | Hereditary

subst :: (Ord v, Ord w) => Mode -> (v -> Maybe (Port w)) -> Call v -> Maybe (Call w)
subst mode env (Call h i vs) = do
  k <- supply h
  args <- traverse supply vs
  let c = Call k i args
  case (mode, k) of
    (Hereditary, Box{}) -> contract Hereditary c
    _ -> Just c
  where
    supply (Wire x) = env x
    supply (Named e) = Just (Named e)
    supply (Box xs rows) = do
      slots <- traverse env (Set.toList xs)
      let lift (Left j) = Just (Wire (Left j))
          lift (Right x) = rename Right <$> env x
      Box (Set.unions (map domain slots)) <$> traverse (traverse (subst mode lift)) rows

contract :: (Ord v) => Mode -> Call v -> Maybe (Call v)
contract mode (Call (Box _ rows) i vs) = do
  (arity, c) <- lookup i (zip [0 ..] rows)
  if length vs == arity
    then subst mode (either (\j -> lookup j (zip [0 ..] vs)) (Just . Wire)) c
    else Nothing
contract _ _ = Nothing

-- Replace exactly one element of a list by one of its reducts.
one :: (a -> [a]) -> [a] -> [[a]]
one _ [] = []
one step (x : xs) = [y : xs | y <- step x] ++ [x : ys | ys <- one step xs]

steps :: (Ord v) => Call v -> [Call v]
steps c@(Call h i vs) =
  [d | Just d <- [contract Delayed c]]
    ++ [Call k i vs | k <- inside h]
    ++ [Call h i ws | ws <- one inside vs]
  where
    inside (Box xs rows) = [Box xs rs | rs <- one (\(n, d) -> [(n, e) | e <- steps d]) rows]
    inside _ = []

-- Each subtree contributes its weight. A call adds, a box takes
-- the maximum, so a substitution pays for each input at most once.
weights :: Call v -> [Int]
weights (Call h _ vs) =
  let children = map port (h : vs)
  in (1 + sum (map fst children)) : concatMap snd children
  where
    port (Box _ rows) =
      let children = map (weights . snd) rows
          w = 1 + maximum (0 : [n | n : _ <- children])
      in (w, w : concat children)
    port _ = (1, [1])

-- Check the measure before descending, including steps in unselected
-- branches. Require every maximal path to end at the expected call.
agrees :: (Ord v) => Set v -> Call v -> Call v -> Bool
agrees xs expected start = subst Hereditary (Just . Wire) start == Just expected && go start
  where
    profile = sortBy (flip compare) . weights
    go c =
      linear xs c && case steps c of
        [] -> c == expected
        ds -> all (\d -> profile d < profile c && go d) ds

-- A thunk with a reducible body and one captured free consumer.
thunk :: Port String
thunk =
  Box
    (Set.singleton "k")
    [(0, Call (Box (Set.singleton (Right "k")) [(0, Call (Wire (Right (Right "k"))) 0 [])]) 0 [])]

-- Supply that thunk underneath a second binder. At zero rows only
-- its captured domain survives. At two rows the redex is duplicated.
under :: Int -> Call String
under n =
  Call
    ( Box
        Set.empty
        [
          ( 1
          , Call
              (Named "save")
              0
              [Box (Set.singleton (Left 0)) (replicate n (0, Call (Wire (Right (Left 0))) 0 []))]
          )
        ]
    )
    0
    [thunk]

test :: TestTree
test =
  testGroup
    "Additive substitution"
    [ testProperty "all reduction orders agree through erasure and duplication" $ do
        let xs = Set.singleton "k"
            expected n = Call (Named "save") 0 [Box xs (replicate n (0, Call (Wire (Right "k")) 0 []))]
        check "zero, one, two and three alternatives" (and [agrees xs (expected n) (under n) | n <- [0 .. 3]])
        check "ordinary size can grow" (any (\d -> length (weights d) > length (weights (under 3))) (steps (under 3)))
    , testProperty "selection can erase a reducible sibling with the same payload type" $ do
        let xs = Set.singleton "k"
            direct = Call (Wire (Right "k")) 0 []
            delayed = Call (rename Right thunk) 0 []
            alternatives = Box xs [(0, direct), (0, delayed)]
            select i = Call (Box Set.empty [(1, Call (Wire (Left 0)) i [])]) 0 [alternatives]
            expected = Call (Wire "k") 0 []
        check "erase or keep the inner cut" (all (agrees xs expected . select) [0, 1])
    , testProperty "empty alternatives retain the enclosing partition" $ do
        let xs = Set.fromList ["x", "y"]
            save x y = Call (Named "saveBoth") 0 [Box (Set.singleton x) [], Box (Set.singleton y) []]
            t = save "x" "y"
            s = save "y" "x"
        check "distinct routings" (linear xs t && linear xs s && t /= s)
        check "no duplication" (not (linear xs (save "x" "x")))
    , testProperty "Clairambault, Figure 9 requires incompatible captures" $ do
        -- D I -> D (I + D I) ** D 0. The first entry must call k,
        -- the second must call its local port. Neither can discard a port.
        let xs = Set.singleton "k"
            first = (0, Call (Wire (Right "k")) 0 [])
            second = (1, Call (Wire (Left 0)) 0 [])
            valid entries captured =
              linear xs (Call (Named "saveBoth") 0 [Box captured entries, Box (xs Set.\\ captured) []])
        check "first entry needs k" (valid [first] xs && not (valid [first] Set.empty))
        check "second entry leaves k to the empty box" (valid [second] Set.empty && not (valid [second] xs))
        check "no fixed split works" (not (any (valid [first, second]) [Set.empty, xs]))
    , testProperty "equal payload types still select distinct commands" $ do
        let branch e = Call (Named e) 0 []
            choose i = Call (Box Set.empty [(0, branch "left"), (0, branch "right")]) i [] :: Call Int
        check "tag zero" (agrees Set.empty (branch "left") (choose 0))
        check "tag one" (agrees Set.empty (branch "right") (choose 1))
    , testProperty "a tag chooses the payload arity and the routing of captured ports" $ do
        let xs = Set.fromList ["x", "y"]
            f =
              Box
                xs
                [ (0, Call (Named "pair") 0 [Wire (Right "x"), Wire (Right "y")])
                , (1, Call (Named "triple") 0 [Wire (Right "y"), Wire (Left 0), Wire (Right "x")])
                ]
        check "empty payload" (agrees xs (Call (Named "pair") 0 [Wire "x", Wire "y"]) (Call f 0 []))
        check
          "one input"
          (agrees (Set.insert "z" xs) (Call (Named "triple") 0 [Wire "y", Wire "z", Wire "x"]) (Call f 1 [Wire "z"]))
    ]
