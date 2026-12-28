{-# LANGUAGE QualifiedDo #-}

-- | An independent, exhaustive oracle for small structural examples.
-- Acclavio, Heijltjes and Hughes, arXiv:2611.24235, Definitions 3.6,
-- 3.8 and 4.3. Keep the units in D a = a -o I explicit in the graph.
module Examples.Duploid.IsoMixNets (test) where

import Control.Monad (guard)
import Data.Either (isLeft)
import Data.List (permutations, sort)
import Data.Maybe (isJust)
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (Refl))
import Examples.Duploid.IsoMix (Call (..), Head (..), Result, Slot, Syntax, Value (..), direct)
import Examples.Duploid.Layout qualified as L
import Examples.Duploid.Typed (routing)
import GHC.TypeLits (sameSymbol)
import Proarrow.Category.Instance.Free (FREE (..), Free)
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), tripleNeg)
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Core (Ob, Promonad (..))
import Proarrow.Testing (check)
import Proarrow.Tools.Sequent (Receiver, SYN ((:**)), cont, cut, toPole, type F)
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples (combineDualT)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (**), (.))

-- One atom, with tensor units already pruned from the boundary.
data Formula = A | I | T Formula Formula | D Formula deriving (Show)
data Sign = Neg | Pos
type Path = [Bool]
type Node = (Path, Sign, Formula)
type Edge = (Path, Path)

root :: Path
root = [True]

nodes :: Node -> [Node]
nodes n@(p, s, f) =
  n : case f of
    T a b -> nodes (False : p, s, a) ++ nodes (True : p, s, b)
    D a -> nodes (False : p, opposite s, a) ++ [(True : p, s, I)]
    _ -> []
  where
    opposite Neg = Pos
    opposite Pos = Neg

-- An empty input means the empty antecedent. Keeping a negative
-- standalone I here would introduce a spurious extra jump to choose.
boundary :: Formula -> Formula -> [Node]
boundary I b = nodes (root, Pos, b)
boundary a b = nodes ([False], Neg, a) ++ nodes (root, Pos, b)

edges :: Node -> [Edge]
edges (p, Pos, T{}) = [(False : p, p), (True : p, p)]
edges (p, Neg, T{}) = [(p, False : p), (p, True : p)]
edges (p, Pos, D{}) = [(True : p, p)]
edges (p, Neg, D{}) = [(False : p, p), (p, True : p)]
edges _ = []

-- Every maximal path must reach the conclusion. For each positive
-- implication its domain must also reach its codomain on every path.
correct :: [Node] -> [Edge] -> Bool
correct ns es =
  all (allPaths root) [p | (p, _, _) <- ns]
    && and [allPaths (True : p) (False : p) | (p, Pos, D{}) <- ns]
  where
    allPaths target = go []
      where
        go seen v
          | v == target = True
          | v `elem` seen = False
          | otherwise = case [w | (u, w) <- es, u == v] of
              [] -> False
              ws -> all (go (v : seen)) ws

-- Try every jump target, even negative and internal nodes. The test
-- for maximality has no knowledge of the evaluator's scope convention.
candidates :: [Node] -> [Path] -> [([Edge], [Edge])]
candidates ns targets =
  [ (wires, jumps)
  | length inputs == length outputs
  , perm <- permutations outputs
  , let wires = zip inputs perm
  , jumps <- traverse (\p -> [(p, q) | q <- targets]) units
  ]
  where
    inputs = [p | (p, Neg, A) <- ns]
    outputs = [p | (p, Pos, A) <- ns]
    units = [p | (p, Neg, I) <- ns]

maximal :: [Node] -> [[Edge]]
maximal ns = maximalAt ns [p | (p, _, _) <- ns]

maximalAt :: [Node] -> [Path] -> [[Edge]]
maximalAt ns targets =
  [ wires ++ jumps
  | (wires, jumps) <- candidates ns targets
  , let graph = concatMap edges ns ++ wires ++ jumps
  , correct ns graph
  , null (extensions ns (wires ++ jumps))
  ]

extensions :: [Node] -> [Edge] -> [[Edge]]
extensions ns links =
  [ moved
  | (u, Neg, I) <- ns
  , Just v <- [lookup u links]
  , (x, w) <- graph
  , x == v
  , let moved = (u, w) : filter ((/= u) . fst) links
  , correct ns (tree ++ moved)
  ]
  where
    tree = concatMap edges ns
    graph = tree ++ links

-- The root owns the outer calls. Each positive implication owns those
-- jumping to its result unit. A negative implication supplies the head.
-- The two children of a tensor keep their order, sibling calls do not.
ports :: Path -> Formula -> [Path]
ports p (T a b) = ports (False : p) a ++ ports (True : p) b
ports _ I = []
ports p _ = [p]

readNet :: Formula -> Formula -> [Node] -> [Edge] -> Maybe (Result [Value Slot])
readNet a b ns links = do
  vs <- values env root b
  cs <- calls env root
  -- With one owner per call, a cycle is unreachable from the root.
  -- Reject such missing calls independently of the graph criterion.
  if sum (map count vs) + sum (map countCall cs) == length [() | (_, Neg, D{}) <- ns]
    then Just (vs, cs)
    else Nothing
  where
    count :: Value v -> Int
    count Wire{} = 0
    count Tag{} = 0
    count (Lam rows) = sum (fmap (sum . map countCall) rows)
    countCall :: Call v -> Int
    countCall (Call _ vs) = 1 + sum (map count vs)
    env = zip (ports [False] a) [(0, i) | i <- [0 ..]]
    values :: (Ord v) => [(Path, v)] -> Path -> Formula -> Maybe [Value v]
    values ctx p A = do
      -- An atomic conclusion may also be the target of an outer jump.
      x <- lookup p [(to, from) | (from, Neg, A) <- ns, Just to <- [lookup from links]]
      v <- lookup x ctx
      pure [Wire v]
    values _ _ I = pure []
    values ctx p (T l r) = (++) <$> values ctx (False : p) l <*> values ctx (True : p) r
    values ctx p (D t) =
      let bound = zip (ports (False : p) t) (map Left [0 ..])
          free = [(x, Right v) | (x, v) <- ctx]
      in do
           cs <- calls (bound ++ free) (True : p)
           if all (any isLeft) cs then Just [Lam (pure cs)] else Nothing

    calls :: (Ord v) => [(Path, v)] -> Path -> Maybe [Call v]
    calls ctx scope =
      sort
        <$> sequence
          [ Call . Port <$> lookup p ctx <*> values ctx (False : p) arg
          | (p, Neg, D arg) <- ns
          , lookup (True : p) links == Just scope
          ]

forms :: Formula -> Formula -> Maybe [Result [Value Slot]]
forms a b =
  let ns = boundary a b
  in sort <$> traverse (readNet a b ns) (maximal ns)

-- Generate reduced tensor forests with n atom and negation nodes.
-- The empty forest is allowed only at the boundary.
forests :: Int -> [Formula]
forests 0 = [I]
forests n =
  [ if i == n then p else T p rest
  | i <- [1 .. n]
  , p <- if i == 1 then [A] else map D (forests (i - 1))
  , rest <- forests (n - i)
  ]

-- Compare the two predicates on linkings, before forgetting jump addresses.
agrees :: Formula -> Formula -> Bool
agrees a b =
  let ns = boundary a b
      scopes = root : [True : p | (p, Pos, D{}) <- ns]
      scoped = [ws ++ js | (ws, js) <- candidates ns scopes, isJust (readNet a b ns (ws ++ js))]
  in sort (maximal ns) == sort scoped

-- Eliminate a cut by splitting it all the way to leaves. Mark each
-- address by its operand. The argument cut of D reverses direction.
data Side = Before | After deriving (Eq)
type Address = (Side, Path)

cuts :: Formula -> Address -> Address -> [(Address, Address)]
cuts (T l r) u v = cuts l (child False u) (child False v) ++ cuts r (child True u) (child True v)
cuts (D a) u v = cuts a (child False v) (child False u) ++ cuts I (child True u) (child True v)
cuts _ u v = [(u, v)]

child :: Bool -> Address -> Address
child i (s, p) = (s, i : p)

-- Follow alternating axiom links and atomic cuts, or jumps and unit
-- cuts. Outer calls of the first operand have no dependency on the
-- second, even if the intermediate formula itself is a single atom.
splice :: [Node] -> Formula -> [Edge] -> [Edge] -> Maybe [Edge]
splice ns b f g = traverse link [(p, t) | (p, Neg, t) <- ns, leaf t]
  where
    leaf A = True
    leaf I = True
    leaf _ = False
    seam = cuts b (Before, root) (After, [False])
    link (p, t) = do
      side <- case reverse p of
        True : _ -> Just After
        False : _ -> Just Before
        [] -> Nothing
      q <- follow t [] (side, p)
      pure (p, q)
    follow t seen u@(s, p)
      | u `elem` seen = Nothing
      | otherwise = do
          q <- lookup p (case s of Before -> f; After -> g)
          case (t, s, q) of
            (I, Before, [True]) -> pure root
            _ -> case lookup (s, q) seam of
              Nothing -> pure q
              Just v -> follow t (u : seen) v

-- Reconstruct actual FREE arrows, separately from reading erased forms.
-- Storing a layout builder lets the shared object take different
-- occurrence names on the two sides without a type cast.
type Shape (a :: Syntax) = L.Layout Path a
data Some where
  Some :: (Ob a) => (Path -> Shape a) -> Some

shape :: Formula -> Some
shape I = Some (const L.Empty)
shape A = Some (\p -> L.Label p (Proxy @"a"))
shape (D t) = case shape t of Some f -> Some (\p -> L.Neg p (f (False : p)))
shape (T s t) = case (shape s, shape t) of
  (Some f, Some g) -> Some (\p -> L.Pair (f (False : p)) (g (True : p)))

compile :: (Ob x, Ob y) => [Node] -> [Edge] -> Shape x -> Shape y -> Maybe (Free x y)
compile ns links = scope root
  where
    graph = concatMap edges ns ++ links
    reaches target p = p == target || or [reaches target q | (v, q) <- graph, v == p]
    -- Only correct, acyclic nets enter this function. At each scope,
    -- split off the inputs reaching each head and evaluate its argument.
    scope :: (Ob a, Ob b) => Path -> Shape a -> Shape b -> Maybe (Free a b)
    scope p = emit [h | (h, Neg, D{}) <- ns, lookup (True : h) links == Just p] p
    emit :: (Ob a, Ob b) => [Path] -> Path -> Shape a -> Shape b -> Maybe (Free a b)
    emit [] p x y = value p x y
    emit (h : hs) p x y = case L.partitionInputs (reaches h) x of
      L.Partition forCall rest split -> case L.partitionInputs (== h) forCall of
        L.Partition (L.Neg _ args) argCtx pickHead -> do
          arg <- value (False : h) argCtx args
          next <- emit hs p rest y
          let first = dualityCounit @Syntax . (id ** arg) . routing pickHead
          pure (leftUnitor . (first ** next) . routing split)
        _ -> Nothing
    value :: forall a b. (Ob a, Ob b) => Path -> Shape a -> Shape b -> Maybe (Free a b)
    value _ L.Empty L.Empty = Just id
    value p (L.Label q x) (L.Label _ y) | lookup q links == Just p = do
      Refl <- sameSymbol x y
      pure id
    value p x (L.Pair l r) = case L.partitionInputs (reaches (False : p)) x of
      L.Partition u v split -> do
        f <- value (False : p) u l
        g <- value (True : p) v r
        pure ((f ** g) . routing split)
    value p x (L.Neg _ t) = do
      body <- scope (True : p) (L.Pair x t) L.Empty
      pure (curryDual @Syntax @a (dualUnitInv . body))
    value _ _ _ = Nothing

-- Test the graph on its own first. In particular a bad raw splice must
-- not be silently repaired by a later jump extension.
composition :: Formula -> Formula -> Formula -> [Edge] -> [Edge] -> Bool
composition a b c f g = case (shape a, shape b, shape c) of
  (Some x, Some y, Some z) ->
    Just True == do
      u <- compile ab f (x [False]) (y root)
      v <- compile bc g (y [False]) (z root)
      raw <- splice ac b f g
      guard (correct ac (concatMap edges ac ++ raw))
      let finals = normalJumps ac raw
      pure
        ( readNet a b ab f == Just (direct u)
            && readNet b c bc g == Just (direct v)
            && all (\links -> readNet a c ac links == Just (direct (v . u))) finals
        )
  where
    ab = boundary a b
    bc = boundary b c
    ac = boundary a c

-- Try every order of legal extensions, retaining a normal form even
-- when the cut-free splice was already maximal.
normalJumps :: [Node] -> [Edge] -> [[Edge]]
normalJumps ns links = case extensions ns links of
  [] -> [links]
  xs -> concatMap (normalJumps ns) xs

-- Enumerate operands using the only possible maximal targets. Still
-- test the full graph for correctness and for any legal extension.
operands :: Formula -> Formula -> [[Edge]]
operands a b =
  let ns = boundary a b
  in maximalAt ns (root : [True : p | (p, Pos, D{}) <- ns])

type X = EMB "a" :: Syntax
type Block = Dual X ** X

test :: TestTree
test =
  testGroup
    "Canonical IsoMix nets"
    [ testProperty "maximal jumps are exactly well-scoped calls through seven nodes" $
        case [(a, b) | n <- [0 .. 7], i <- [0 .. n], a <- forests i, b <- forests (n - i), not (agrees a b)] of
          [] -> pure ()
          pair : _ -> check (show pair) False
    , testProperty "composition agrees with cut elimination and every maximal extension" $
        let pairs =
              [ (a, b, c, f, g)
              | n <- [0 .. 8]
              , i <- [0 .. n]
              , j <- [0 .. n - i]
              , b <- forests j
              , a <- forests i
              , f <- operands a b
              , c <- forests (n - i - j)
              , g <- operands b c
              ]
        in do
             check "coverage through eight nodes" (length pairs == 655)
             case [bad | bad@(a, b, c, f, g) <- pairs, not (composition a b c f g)] of
               [] -> pure ()
               bad : _ -> check (show bad) False
    , testProperty "a cut at a unit-only negation retains the incoming command" $ do
        let e = dualityCounit @Syntax @X
            f = curryDual @Syntax @Block @Unit (dualUnitInv . e . rightUnitor)
            g = dualityCounit @Syntax @(Dual Unit) . (unitConsumer ** id) . leftUnitorInv
            unitConsumer = curryDual @Syntax @Unit @(Dual Unit) (leftUnitor @Syntax @(Dual Unit))
        check "same as a unit cut" (direct (g . f) == direct e)
    , testProperty "a cut can release one of two calls from a surviving binder" $ do
        -- (k,h,z) -> (λ(x,y). k(x) ∥ h(y), z) -> λu. k(z) ∥ h(u).
        -- Include all alternative ways of wiring the same boundaries.
        let a = T (T (D A) (D A)) A
            b = T (D (T A A)) A
            c = D A
            pairs = [(f, g) | f <- operands a b, g <- operands b c]
            ac = boundary a c
        check "a genuine extension" (or [not (null (extensions ac raw)) | (f, g) <- pairs, Just raw <- [splice ac b f g]])
        check "all routings" (all (uncurry (composition a b c)) pairs)
    , testProperty "cut both endomorphisms of a triple negation in every combination" $ do
        let b = D (D (D A))
            mids = maximal (boundary b b)
        check "both endomorphisms" (length mids == 2)
        check "nested cut" (and [composition b b b f g | f <- mids, g <- mids])
    , testProperty "one atom link supports exactly two orders" $ do
        let h = dualityCounit @Syntax @(Dual (Dual X))
            k = dualityCounit @Syntax @(Dual X) . (id ** tripleNeg @X) . swap
        check "same wiring" (forms (T (D (D (D A))) (D (D A))) I == Just (sort [direct h, direct k]))
    , testProperty "one binder owns both independent calls" $ do
        let f = combineDualT @X @X
        check "two routings" (forms (T (D A) (D A)) (D (T A A)) == Just (sort [direct f, direct (f . swap)]))
    , testProperty "after hiding, only the dependent call remains under the binder" $ do
        let e = dualityCounit @Syntax @X
            both = leftUnitor . (e ** e)
            w = curryDual @Syntax @Unit @(Block ** Block) (dualUnitInv . both . leftUnitor)
            invoke =
              curryDual @Syntax @(Dual (Block ** Block) ** Block) @Block
                (applyDual @Syntax @(Block ** Block) . associator)
            hidden = invoke . (w ** id) . leftUnitorInv
            separated = curryDual @Syntax @Unit @Block (dualUnitInv . e . leftUnitor) . e
            crossed = toPole @(Receiver (F X) :** F X) @(Receiver (Receiver (F X) :** F X)) \(k, x) ->
              Sqt.thunk
                ( cont \(h, y) -> Sqt.do
                    cut (Sqt.force h) x
                    cut (Sqt.force k) y
                )
            block = T (D A) A
        check "extrusion" (direct hidden == direct separated)
        check "one crossed and one independent" (forms block (D block) == Just (sort [direct hidden, direct crossed]))
    ]
