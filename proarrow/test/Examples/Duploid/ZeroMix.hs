{-# LANGUAGE PatternSynonyms #-}

-- | A finite reference model for the structural fragment in AdditiveIsoMix.md.
-- Explore one component, with exhaustive enumeration as an oracle. Move
-- calls into boxes. A zero-entry box only remembers its captured ports.
module Examples.Duploid.ZeroMix (test, Ty (..), Row, Value (..), Call (..), Cell (..), equivalent, representative, compose) where

import Data.Foldable (toList)
import Data.List (sort, subsequences, (\\))
import Data.List.NonEmpty (NonEmpty (..))
import Data.Map.Strict (Map)
import Data.Map.Strict qualified as M
import Data.Set (Set)
import Data.Set qualified as S
import Proarrow.Testing (check)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude

-- Types are already expanded into ordered rows. D [] is terminal,
-- D [[]] is the consumer of the tensor unit. Keep both explicit.
data Ty = Atom String | D [Row] deriving (Eq, Ord, Show)
pattern A :: Ty
pattern A = Atom "a"
type Row = [Ty]
type Context v = [(v, Ty)]
data Value v = Wire v | Box (Set v) [Family (Either Int v)] deriving (Eq, Ord, Show)
data Call v = Call v Int [Value v] deriving (Eq, Ord, Show)
type Family v = [Call v]
data Cell v = Cell [Value v] (Family v) deriving (Eq, Ord, Show)

support :: Value v -> Set v
support (Wire v) = S.singleton v
support (Box xs _) = xs

used :: (Ord v) => Call v -> Set v
used (Call h _ vs) = S.insert h (S.unions (map support vs))

-- All renamings used here are order-preserving injections.
rename :: (Ord w) => (v -> w) -> Value v -> Value w
rename f (Wire x) = Wire (f x)
rename f (Box xs rs) = Box (S.map f xs) (map (map (renameCall (fmap f))) rs)

renameCall :: (Ord w) => (v -> w) -> Call v -> Call w
renameCall f (Call h i vs) = Call (f h) i (map (rename f) vs)

number :: [a] -> [(Int, a)]
number = zip [0 ..]

-- Enumerate partitions, preserving port order on each side.
splits :: (Eq v) => Context v -> [(Context v, Context v)]
splits xs = [(l, xs \\ l) | l <- subsequences xs]

values :: (Ord v) => Context v -> Row -> [[Value v]]
values xs [] = [[] | null xs]
values xs (t : ts) = [v : vs | (l, r) <- splits xs, v <- value l t, vs <- values r ts]

value :: (Ord v) => Context v -> Ty -> [Value v]
value [(x, Atom s)] (Atom t) = [Wire x | s == t]
value _ Atom{} = []
value captured (D rows) =
  let entry row = families ([(Left j, a) | (j, a) <- number row] ++ [(Right x, a) | (x, a) <- captured])
  in [Box (S.fromList (map fst captured)) rs | rs <- traverse entry rows]

families :: (Ord v) => Context v -> [Family v]
families [] = [[]]
families xs =
  [ c : cs
  | h@(x, D rows) <- xs
  , (i, row) <- number rows
  , (l, r) <- splits (xs \\ [h])
  , vs <- values l row
  , let c = Call x i vs
  , cs <- families r
  , all (c <) cs
  ]

cells :: Row -> Row -> [Cell Int]
cells a b = [Cell vs cs | (l, r) <- splits (number a), vs <- values l b, cs <- families r]

one :: (a -> [a]) -> [a] -> [[a]]
one _ [] = []
one f (x : xs) = [y : xs | y <- f x] ++ [x : ys | ys <- one f xs]

-- Every move either acts within one entry or chooses a sibling call
-- and a box at this scope. Remove the call before choosing its target.
moves :: (Ord v) => Cell v -> [Cell v]
moves (Cell vs cs) = change inner cs ++ concat [change (push c) (cs \\ [c]) | c <- cs]
  where
    change f rest = [Cell ws rest | ws <- one f vs] ++ [Cell vs (sort ds) | ds <- one (arg f) rest]
    arg f (Call h i ws) = [Call h i zs | zs <- one f ws]
    inner (Wire _) = []
    inner (Box xs rs) = [Box xs ss | ss <- one (\r -> [s | Cell _ s <- moves (Cell [] r)]) rs]
    push _ (Wire _) = []
    push c (Box xs rs) = [Box (xs <> used c) [sort (renameCall Right c : r) | r <- rs]]

-- Enumerate one call using any subset of an empty box's captures.
-- Choose atomic arguments directly. Only a higher-order argument needs
-- a partition and enumeration of the bodies on that captured block.
hidden :: (Ord v) => Context v -> [Call v]
hidden xs = [Call x i vs | h@(x, D rows) <- xs, (i, row) <- number rows, vs <- payload (xs \\ [h]) row]
  where
    payload _ [] = [[]]
    payload ports (Atom s : ts) = [Wire x : vs | w@(x, Atom t) <- ports, s == t, vs <- payload (ports \\ [w]) ts]
    payload ports (t : ts) = [v : vs | (l, r) <- splits ports, v <- value l t, vs <- payload r ts]

-- Invert a push at one box. Substitution here is just partial renaming:
-- it rejects local ports, including those hidden in a nested empty box.
unbind :: (Ord v) => Call (Either Int v) -> Maybe (Call v)
unbind c = case substitute (either (const Nothing) (Just . Wire)) [c] of
  Just [d] -> Just d
  _ -> Nothing

expose :: (Ord v) => Context v -> Value v -> [(Call v, Value v)]
expose _ (Wire _) = []
expose ctx (Box xs []) =
  [(c, Box (xs S.\\ used c) []) | c <- hidden (filter ((`S.member` xs) . fst) ctx)]
expose _ (Box xs rs@(first : rest)) =
  [ (c, Box (xs S.\\ used c) [r \\ [local] | r <- rs])
  | local <- first
  , all (elem local) rest
  , Just c <- [unbind local]
  ]

-- Focus one element and keep a way to put its replacement back.
focus :: [a] -> [(a, a -> [a])]
focus [] = []
focus (x : xs) = (x, (: xs)) : [(y, (x :) . replace) | (y, replace) <- focus xs]

-- Reverse edges at any depth. The port type of a head recovers the
-- selected payload types, including the argument contexts of its boxes.
pulls :: (Ord v) => Context v -> Row -> Cell v -> [Cell v]
pulls ctx out (Cell vs cs) =
  [Cell ws (sort (extra ++ cs)) | (ws, extra) <- change out vs]
    ++ [ Cell vs (sort (extra ++ replace (Call h i ws)))
       | (Call h i args, replace) <- focus cs
       , Just (D rows) <- [lookup h ctx]
       , Just row <- [lookup i (number rows)]
       , (ws, extra) <- change row args
       ]
  where
    change types args =
      [(replace w, extra) | (D rows, (v, replace)) <- zip types (focus args), (w, extra) <- atBox rows v]
    atBox _ (Wire _) = []
    atBox rows v@(Box xs rs) =
      [(w, [c]) | (c, w) <- expose ctx v]
        ++ [ (Box xs (replace s), [])
           | (row, (r, replace)) <- zip rows (focus rs)
           , let local = [(Left j, t) | (j, t) <- number row] ++ [(Right x, t) | (x, t) <- ctx, S.member x xs]
           , Cell _ s <- pulls local [] (Cell [] r)
           ]

-- Factor ordinary scopes bottom up. A call has a unique head in its
-- family, so finding it in every entry suffices to check multiplicity.
-- Leave empty boxes opaque, including their captured inputs.
factor :: (Ord v) => Cell v -> Cell v
factor (Cell vs cs) = Cell ws (sort (concat extras ++ factorCalls cs))
  where
    (ws, extras) = unzip (map factorValue vs)

factorCalls :: (Ord v) => Family v -> Family v
factorCalls cs =
  [ c
  | Call h i vs <- cs
  , let (ws, extras) = unzip (map factorValue vs)
  , c <- Call h i ws : concat extras
  ]

factorValue :: (Ord v) => Value v -> (Value v, Family v)
factorValue (Box xs (r : rs)) =
  let first = factorCalls r
      rest = map factorCalls rs
      common = [(c, d) | c <- first, all (elem c) rest, Just d <- [unbind c]]
      (local, outer) = unzip common
      captures = xs S.\\ S.unions (map used outer)
  in (Box captures [sort (s \\ local) | s <- first : rest], outer)
factorValue v = (v, [])

hasEmpty :: Cell v -> Bool
hasEmpty (Cell vs cs) = any emptyValue vs || any emptyCall cs
  where
    emptyCall :: Call w -> Bool
    emptyCall (Call _ _ ws) = any emptyValue ws
    emptyValue :: Value w -> Bool
    emptyValue (Wire _) = False
    emptyValue (Box _ rs) = null rs || any (any emptyCall) rs

-- Make exactly one empty-box move. On the way down, temporarily push
-- all available siblings into the chosen nonempty box. This restores
-- any previously factored calls needed in a particular alternative.
-- The surrounding call itself is never available to its own payload.
events :: (Ord v) => Context v -> Row -> Cell v -> [Cell v]
events _ _ cell | not (hasEmpty cell) = []
events ctx out (Cell vs cs) =
  [Cell ws rest | (ws, rest) <- change cs out vs]
    ++ [ Cell vs (sort (Call h i ws : rest))
       | c@(Call h i args) <- cs
       , Just (D rows) <- [lookup h ctx]
       , Just row <- [lookup i (number rows)]
       , (ws, rest) <- change (cs \\ [c]) row args
       ]
  where
    change siblings types args =
      [(replace w, rest) | (D rows, (v, replace)) <- zip types (focus args), (w, rest) <- enter siblings rows v]
    enter _ _ (Wire _) = []
    enter siblings _ v@(Box xs []) =
      [(Box (xs <> used c) [], siblings \\ [c]) | c <- siblings]
        ++ [(w, sort (c : siblings)) | (c, w) <- expose ctx v]
    enter siblings rows (Box xs rs) =
      let captures = xs <> S.unions (map used siblings)
          available = map (renameCall Right) siblings
          entries = [sort (r ++ available) | r <- rs]
      in [ (Box captures (replace s), [])
         | (row, (r, replace)) <- zip rows (focus entries)
         , let local = [(Left j, t) | (j, t) <- number row] ++ [(Right x, t) | (x, t) <- ctx, S.member x captures]
         , Cell _ s <- events local [] (Cell [] r)
         ]

-- Search only the quotient by ordinary factoring. The argument to
-- reduced is already factored. Without an empty box there are no edges.
reduced :: Row -> Row -> Cell Int -> NonEmpty (Cell Int)
reduced a b = explore neighbours
  where
    ctx = number a
    neighbours x = map factor (events ctx b x)

-- Input is a well-typed cut-free cell at the given endpoints. Neither
-- the full vertex set nor the reverse adjacency map needs to be built.
-- Stream first visits so equality can stop as soon as the target appears.
component :: Row -> Row -> Cell Int -> NonEmpty (Cell Int)
component a b = explore (\x -> moves x ++ pulls (number a) b x)

explore :: (Ord x) => (x -> [x]) -> x -> NonEmpty x
explore neighbours start = start :| visit (S.singleton start) (neighbours start)
  where
    visit _ [] = []
    visit seen (x : xs)
      | S.member x seen = visit seen xs
      | otherwise = x : visit (S.insert x seen) (neighbours x ++ xs)

representative :: Row -> Row -> Cell Int -> Cell Int
representative a b = minimum . reduced a b . factor

equivalent :: Row -> Row -> Cell Int -> Cell Int -> Bool
equivalent a b x y
  | x == y = True
  | not (hasEmpty u) = u == v
  | otherwise = hasEmpty v && v `elem` reduced a b u
  where
    u = factor x
    v = factor y

-- Independent exhaustive oracle for the small-boundary tests.
type Hom = Map (Cell Int) (Cell Int)
quotient :: Row -> Row -> Hom
quotient a b = visit vertices M.empty
  where
    vertices = S.fromList (cells a b)
    edges = [(x, y) | x <- S.toList vertices, y <- moves x]
    graph = M.fromListWith (++) ([(x, [y]) | (x, y) <- edges] ++ [(y, [x]) | (x, y) <- edges])
    visit todo acc = case S.minView todo of
      Nothing -> acc
      Just (x, _) ->
        let part = reach S.empty [x]
        in visit (todo S.\\ part) (M.union acc (M.fromSet (const x) part))
    reach seen [] = seen
    reach seen (x : xs)
      | S.member x seen = reach seen xs
      | otherwise = reach (S.insert x seen) (M.findWithDefault [] x graph ++ xs)

-- Hereditary substitution. A neutral head stays a call. A supplied
-- box selects its argument row, eliminating the cut immediately.
type Env v w = v -> Maybe (Value w)

supply :: (Ord w) => Env v w -> Value v -> Maybe (Value w)
supply env (Wire x) = env x
supply env (Box xs rs) = do
  captured <- traverse env (S.toList xs)
  let lift = either (Just . Wire . Left) (fmap (rename Right) . env)
  Box (S.unions (map support captured)) <$> traverse (substitute lift) rs

substitute :: (Ord w) => Env v w -> Family v -> Maybe (Family w)
substitute env cs = sort . concat <$> traverse apply cs
  where
    apply (Call h i vs) = do
      headValue <- env h
      args <- traverse (supply env) vs
      case headValue of
        Wire v -> pure [Call v i args]
        Box _ rs -> do
          row <- lookup i (number rs)
          substitute (either (\j -> lookup j (number args)) (Just . Wire)) row

compose :: Cell Int -> Cell Int -> Maybe (Cell Int)
compose (Cell vs ps) (Cell ws qs) = do
  let env j = lookup j (number vs)
  zs <- traverse (supply env) ws
  rs <- substitute env qs
  pure (Cell zs (sort (ps ++ rs)))

eta :: (Ord v) => v -> Ty -> Value v
eta x Atom{} = Wire x
eta x (D rows) = Box (S.singleton x) [[Call (Right x) i [eta (Left j) t | (j, t) <- number r]] | (i, r) <- number rows]

identity :: Row -> Cell Int
identity a = Cell [eta x t | (x, t) <- number a] []

-- Check all representatives, including those that erase or duplicate
-- a substituted box. Invalid intermediate cells must fail the test.
congruent :: Hom -> Hom -> Hom -> Bool
congruent ab bc ac =
  and
    [ case compose f g >>= (\h -> M.lookup h ac) of
        Nothing -> False
        Just h -> (compose f' g' >>= (\v -> M.lookup v ac)) == Just h
    | (f, f') <- M.toList ab
    , (g, g') <- M.toList bc
    ]

-- Uncurrying reads the entries of the box and adds every pending
-- call to each. Test that this induces a bijection on components.
currying :: Row -> [Row] -> Bool
currying x rows =
  let boxes = quotient x [D rows]
      commands = [quotient (x ++ r) [] | r <- rows]
      restore = Just . Wire . either (length x +) id
      entry p (cs, h) = do
        qs <- substitute restore cs
        M.lookup (Cell [] (sort (p ++ qs))) h
      image (Cell [Box _ rs] p, rep)
        | length rs == length rows =
            (\r -> (rep, r)) <$> traverse (entry p) (zip rs commands)
      image _ = Nothing
      classes = S.fromList . M.elems
      expected = S.fromList (traverse (S.toList . classes) commands)
  in case traverse image (M.toList boxes) of
       Nothing -> False
       Just pairs ->
         S.size (S.fromList pairs) == S.size (classes boxes)
           && S.size (classes boxes) == S.size expected
           && S.fromList (map snd pairs) == expected

associative :: Cell Int -> Cell Int -> Cell Int -> Bool
associative f g h = case (compose f g, compose g h) of
  (Just fg, Just gh) -> case compose fg h of
    Just result -> compose f gh == Just result
    Nothing -> False
  _ -> False

terminal, k, bit :: Ty
terminal = D []
k = D [[A]]
bit = D [[], []]

boundaries :: [Row]
boundaries =
  [ []
  , [A]
  , [k]
  , [k, A]
  , [terminal]
  , [terminal, terminal]
  , [D [[]]]
  , [bit]
  , [D [[terminal]]]
  , [D [[k, A], []]]
  , [D [[terminal], []]]
  , [D [[bit]]]
  , [D [[terminal], []], k, A]
  , [k, k, A, A]
  ]

-- Compare both the individual reverse edges and the complete components.
-- Test every starting cell, including representatives with no visible calls.
localCheck :: Row -> Row -> Bool
localCheck a b =
  let h = quotient a b
      incoming = M.fromListWith (<>) [(y, S.singleton x) | x <- M.keys h, y <- moves x]
      classes = M.fromListWith (<>) [(r, S.singleton x) | (x, r) <- M.toList h]
      factored = M.map (S.map factor) classes
  in and
       [ S.fromList (pulls (number a) b x) == M.findWithDefault S.empty x incoming
           && Just (S.fromList (toList (component a b x))) == M.lookup r classes
           && M.lookup (factor x) h == Just r
           && factor (factor x) == factor x
           && all (\y -> hasEmpty x || factor x == factor y) (moves x)
           && Just (S.fromList (toList (reduced a b (factor x)))) == M.lookup r factored
           && Just (representative a b x) == (M.lookup r factored >>= S.lookupMin)
       | (x, r) <- M.toList h
       ]

-- Tensoring with n untouched atomic wires grows the whole search
-- space factorially but leaves the three placements of k(x) intact.
spectators :: Int -> (Row, Row, Cell Int)
spectators n =
  ( k : A : replicate n A
  , terminal : terminal : replicate n A
  , Cell (Box (S.fromList [0, 1]) [] : Box S.empty [] : map Wire [2 .. n + 1]) []
  )

test :: TestTree
test =
  testGroup
    "IsoMix with zero"
    [ testProperty "on-demand neighbours and components agree with exhaustive enumeration" $ do
        let examples =
              [(a, b) | a <- boundaries, b <- boundaries]
                ++ [ ([D [[terminal]]], [D [[k, A]]])
                   , ([D [[terminal]]], [D [[A], [A]]])
                   , ([D [[bit]], k, A], [terminal])
                   , ([D [[terminal]], k, A], [terminal])
                   , ([k, k, A, A], [terminal, terminal])
                   , ([D [[terminal]], k, A], [bit, D [[]]])
                   , ([D [[terminal]], k, A], [bit, bit])
                   , ([D [[terminal]], D [[bit]], k, A], [terminal])
                   , ([D [[D [[terminal]]]], D [[terminal]], k, A], [bit])
                   , ([D [[terminal]], D [[terminal]], k, A], [bit])
                   ]
        check "reverse edges and classes" (all (uncurry localCheck) examples)
    , testProperty "ordinary placements collapse before search" $ do
        let box = Box S.empty [[]]
            calls n = [Call i 0 [Wire (n + i)] | i <- [0 .. n - 1]]
            source n = replicate n k ++ replicate n A
            target = [D [[]], D [[]]]
            start n = Cell [box, box] (calls n)
            inside n = Cell [Box (S.fromList [0 .. 2 * n - 1]) [map (renameCall Right) (calls n)], box] []
        check "243 ordinary states" (length (component (source 5) target (start 5)) == 243)
        check "one reduced state" (length (reduced (source 5) target (factor (inside 5))) == 1)
        check "twenty independent calls" (equivalent (source 20) target (start 20) (inside 20))
    , testProperty "a factored call can enter just one alternative" $ do
        -- h consumes T. The call h(!()) and k(x) can both be moved to
        -- the root, but the left entry can independently absorb k(x).
        let src = [D [[terminal]], k, A]
            dst = [D [[], []], D [[]]]
            h x captured = Call x 0 [Box (S.fromList captured) []]
            p = Call 1 0 [Wire 2]
            start = Cell [Box S.empty [[], []], Box S.empty [[]]] [h 0 [], p]
            allPorts = S.fromList [0, 1, 2]
            left = [h (Right 0) [Right 1, Right 2]]
            right = [h (Right 0) [], renameCall Right p]
            end = Cell [Box allPorts [left, right], Box S.empty [[]]] []
        check "different ordinary forms" (factor start /= factor end)
        check "reachable both ways" (equivalent src dst start end && equivalent src dst end start)
    , testProperty "an absorption under two binders can change just one of four leaves" $ do
        -- A single copy of h captures k and x, under the first row of
        -- the box supplied to j in the first row of the output box.
        let src = [D [[terminal]], k, A, D [[bit]]]
            h = Call 0 0 [Box S.empty []]
            p = Call 1 0 [Wire 2]
            j = Call 3 0 [Box S.empty [[], []]]
            start = Cell [Box S.empty [[], []]] [h, p, j]
            under x = renameCall Right x
            changed = Call (Right (Right 0)) 0 [Box (S.fromList [Right (Right 1), Right (Right 2)]) []]
            inner = Box (S.fromList (map Right [0, 1, 2])) [[changed], map (under . under) [h, p]]
            outer = Box (S.fromList [0 .. 3]) [[Call (Right 3) 0 [inner]], map under [h, p, j]]
            end = Cell [outer] []
        check "one reduced step" (end `elem` map factor (events (number src) [bit] start))
        check "return by exposure" (equivalent src [bit] end start)
    , testProperty "unrelated permutations stay outside the search" $ do
        let (a, b, f) = spectators 4
            (c, d, g) = spectators 10
        check "600 cells in the smaller hom-set" (M.size (quotient a b) == 600)
        check "three placements" (length (component a b f) == 3 && length (component c d g) == 3)
    , testProperty "a terminal permits rematching two calls" $ do
        let src = [k, k, A, A]
            match vs x y = Cell vs [Call 0 0 [Wire x], Call 1 0 [Wire y]]
            emptyBox = [Box S.empty []]
        check "rematch" (equivalent src [terminal] (match emptyBox 2 3) (match emptyBox 3 2))
        check "distinct" (not (equivalent src [] (match [] 2 3) (match [] 3 2)))
    , testProperty "two terminals absorb either matching but keep arbitrary wires separate" $ do
        let classes a b = S.size (S.fromList (M.elems (quotient a b)))
        check "one atom has two destinations" (classes [A] [terminal, terminal] == 2)
        check "matching observable" (classes [k, k, A, A] [] == 2)
        check "matching erased" (classes [k, k, A, A] [terminal] == 1)
        check "terminal tensor retains partitions" (classes [k, A, A] [terminal, terminal] == 4)
    , testProperty "factoring respects composition on small higher-order boundaries" $ do
        let homs = [[quotient a b | b <- boundaries] | a <- boundaries]
        check
          "all moves stay typed"
          (and [M.keysSet h == S.fromList (cells a b) | (a, row) <- zip boundaries homs, (b, h) <- zip boundaries row])
        check
          "identities"
          ( and
              [ compose (identity a) f == Just f && compose f (identity b) == Just f
              | (a, row) <- zip boundaries homs
              , (b, h) <- zip boundaries row
              , f <- M.keys h
              ]
          )
        let triples = [(ab, bc, ac) | row <- homs, (ab, next) <- zip row homs, (ac, bc) <- zip row next]
        check "coverage" (sum [M.size ab * M.size bc | (ab, bc, _) <- triples] == 7884)
        check
          "associativity"
          ( and
              [ associative f g h
              | row <- homs
              , (ab, next) <- zip row homs
              , f <- M.keys ab
              , (bc, lastRow) <- zip next homs
              , g <- M.keys bc
              , cd <- lastRow
              , h <- M.keys cd
              ]
          )
        check "both arguments" (and [congruent ab bc ac | (ab, bc, ac) <- triples])
    , testProperty "uncurrying is a bijection on components, including zero and repeated rows" $
        check
          "all component maps"
          ( and
              [ currying x rows
              | x <- boundaries
              , rows <- [[], [[]], [[], []], [[A], [k]], [[terminal], []], [[k, A], [terminal]], [[bit]]]
              ]
          )
    ]
