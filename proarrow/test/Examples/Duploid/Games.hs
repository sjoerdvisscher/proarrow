{-# LANGUAGE AllowAmbiguousTypes #-}

module Examples.Duploid.Games (test, syntax, typed, terms, inputs, KnownShape, name, inhabitants, arrows) where

import Data.List (delete, permutations, sort)
import Data.List qualified as List
import Data.Map.Strict qualified as Map
import Data.Proxy (Proxy (..))
import Data.Set qualified as Set
import Data.Type.Equality ((:~:) (Refl))
import Examples.Duploid.CutEquations qualified as Cuts
import Examples.Duploid.Dialogue (H (Pairing))
import Examples.Duploid.Focused (Syntax, direct)
import Examples.Duploid.Hereditary qualified as H
import Examples.Duploid.Multiplicative qualified as Multi
import Examples.Duploid.Normal (Form)
import Examples.Duploid.Substitution qualified as Sub
import Examples.Duploid.Typed
  ( Command
  , Head (..)
  , Joined (..)
  , Merge (..)
  , Ports (..)
  , Regroup (..)
  , Size (..)
  , Split (..)
  , Term (..)
  , Value
  , abstract
  , denote
  , dropRight
  , erase
  , expose
  , interchange
  , joinBlocks
  , number
  , regroup
  , routing
  )
import GHC.TypeLits (KnownSymbol, SomeSymbol (..), Symbol, sameSymbol, someSymbolVal, symbolVal)
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..), down, up, (•), (◦))
import Proarrow.Category.Instance.Free (FREE (..), Free, Lower, fold)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , SymMonoidal (..)
  , UnitF
  , swapInner
  , type (**!)
  )
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DialogueStructures, DualF, Pole (..), tripleNeg, uncurryDual)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), dimapDefault, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Profunctor.Representable (Rep, Representable (..))
import Proarrow.Testing (check)
import Proarrow.Tools.Diagrams.Dot (SymRefl (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (fmap, id, (**), (.))

type data Game = I | Atom Symbol | Tensor Game Game | D Game
data Tree = Leaf String | Root [Tree]
class Arena (a :: Game) where
  forest :: [Tree]
instance Arena I where forest = []
instance (KnownSymbol s) => Arena (Atom s) where forest = [Leaf (symbolVal (Proxy @s))]
instance (Arena a, Arena b) => Arena (Tensor a b) where forest = forest @a ++ forest @b
instance (Arena a) => Arena (D a) where forest = [Root (forest @a)]

-- Addresses are zero-based root indices followed by child indices.
data Move = S Int [Int] | T Int [Int] deriving (Eq, Ord, Show)

-- For the structural generators the response only needs the last move.
-- Tensor, hiding and currying below preserve this stronger form of innocence.
-- Only call the response on enabled Opponent moves in a reachable position.
data Strategy (a :: Game) (b :: Game) where
  Play :: (Arena a, Arena b) => (Move -> Move) -> Strategy a b

copy :: (Arena a, Arena b) => Strategy a b
copy = Play \case
  S i p -> T i p
  T i p -> S i p

instance CategoryOf Game where
  type (~>) = Strategy
  type Ob a = Arena a
instance Profunctor Strategy where
  dimap = dimapDefault
  r \\ Play _ = r
instance Promonad Strategy where
  id = copy
  Play g . Play f = Play \case
    m@S{} -> left (f m)
    m@T{} -> right (g m)
    where
      left m@S{} = m
      left (T i p) = right (g (S i p))
      right m@T{} = m
      right (S i p) = left (f (T i p))
instance Representable Strategy where
  type Strategy % a = a
  index f = f
  repUniv = id

instance MonoidalProfunctor Strategy where
  one = copy
  (Play f :: Strategy a b) ** Play g = Play \case
    S i p | i >= n -> shift (g (S (i - n) p))
    T i p | i >= m -> shift (g (T (i - m) p))
    x -> f x
    where
      n = length (forest @a)
      m = length (forest @b)
      shift (S i p) = S (i + n) p
      shift (T i p) = T (i + m) p
instance Monoidal Game where
  type Unit = I
  type a ** b = Tensor a b
  withOb2 r = r
  leftUnitor = copy
  leftUnitorInv = copy
  rightUnitor = copy
  rightUnitorInv = copy
  associator = copy
  associatorInv = copy
instance SymMonoidal Game where
  swap @a @b = Play \case
    S i p -> T (rotate n m i) p
    T i p -> S (rotate m n i) p
    where
      n = length (forest @a)
      m = length (forest @b)
      rotate x y i = if i < x then i + y else i - x

instance Dialogue Game where
  withObDual r = r
  type Dual a = D a
  curryDual @a (Play f) = Play (close . f . open)
    where
      n = length (forest @a)
      open (T 0 (i : p)) = S (i + n) p
      open x = x
      close (S i p) | i >= n = T 0 ((i - n) : p)
      close x = x
  applyDual = Play \case
    T 0 [] -> S 0 []
    S 0 (i : p) -> S (i + 1) p
    S i p -> S 0 ((i - 1) : p)
    _ -> error "invalid evaluation move"

-- Both interpretations start from the discrete category of symbols.
data family AsGame :: Symbol +-> Game
instance FunctorForRep AsGame where
  type AsGame @ s = Atom s
  fmap SymRefl = id

interpret :: Free (a :: Syntax) b -> Strategy (Lower (Rep AsGame) a) (Lower (Rep AsGame) b)
interpret = fold @DialogueStructures @(Rep AsGame) (\case {})

-- Enumerate maximal plays. Even prefixes are implicit. Fail on a stuck
-- play, a reused or disabled move, or a mismatch of colours.
data Node = Node Move Bool (Maybe String) (Maybe Move)

nodes :: (Int -> [Int] -> Move) -> Bool -> [Tree] -> [Node]
nodes side opponent = concat . zipWith (\i -> visit (side i) [] opponent Nothing) [0 ..]
  where
    visit addr path op parent tree =
      let here = addr path
      in case tree of
           Leaf s -> [Node here op (Just s) parent]
           Root ts ->
             Node here op Nothing parent
               : concat (zipWith (\i -> visit addr (path ++ [i]) (not op) (Just here)) [0 ..] ts)

arenaFor :: forall a b. (Arena a, Arena b) => [Node]
arenaFor = nodes S False (forest @a) ++ nodes T True (forest @b)

-- At fixed endpoints the Opponent addresses have a canonical traversal
-- order. Only the Player addresses have to be stored.
newtype Wiring (a :: Game) (b :: Game) = Wiring [Move] deriving (Eq, Show)

wiring :: forall a b. Strategy a b -> Wiring a b
wiring (Play respond) = Wiring [respond m | Node m True _ _ <- arenaFor @a @b]

normalForm :: Free (a :: Syntax) b -> Wiring (Lower (Rep AsGame) a) (Lower (Rep AsGame) b)
normalForm = wiring . interpret

-- Check a proposed table without exploring interleavings. A round starts
-- either at a root or just after its enabling Player move has been played.
-- A response can depend only on this round or its mandatory ancestors.
valid :: [Node] -> [Move] -> Bool
valid arena answers =
  length answers == length questions
    && sort (zip answers colours) == sort players
    && sum (map (visit Set.empty) roots) == length questions
  where
    questions = [(m, c, parent) | Node m True c parent <- arena]
    colours = [c | (_, c, _) <- questions]
    players = [(m, c) | Node m False c _ <- arena]
    roots = [m | (m, _, Nothing) <- questions]
    children = Map.fromListWith (++) [(p, [m]) | (m, _, Just p) <- questions]
    parentOf = Map.fromList [(m, p) | Node m False _ p <- arena]
    table = Map.fromList (zip [m | (m, _, _) <- questions] answers)
    -- Bijection ensures at most one predecessor, so cycles can only
    -- occur in components unreachable from roots. Count to detect them.
    visit before m
      | maybe True (\p -> Set.member p seen) (parentOf Map.! n) =
          1 + sum (map (visit seen) (Map.findWithDefault [] n children))
      | otherwise = 0
      where
        n = table Map.! m
        seen = Set.insert m before

plays :: forall a b. Strategy a b -> [[Move]]
plays (Play respond) = case explore (arenaFor @a @b) respond of
  Nothing -> error "invalid strategy"
  Just ps -> ps

explore :: [Node] -> (Move -> Move) -> Maybe [[Move]]
explore arena respond = go []
  where
    enabled op seen =
      [ (m, c)
      | Node m turn c parent <- arena
      , turn == op
      , m `notElem` seen
      , maybe True (`elem` seen) parent
      ]
    go seen
      | length seen == length arena = Just [reverse seen]
      | otherwise = case enabled True seen of
          [] -> Nothing
          options -> concat <$> traverse (reply seen) options
    reply seen (m, c)
      | (n, c) `elem` enabled False (m : seen) = go (n : m : seen)
      | otherwise = Nothing
      where
        n = respond m

-- Compare against the independent play semantics on every matching
-- between ordered regular forests of bounded combined size.
forests :: Int -> [[Tree]]
forests 0 = [[]]
forests n = [Root ts : rest | i <- [0 .. n - 1], ts <- forests i, rest <- forests (n - 1 - i)]

agrees :: [Node] -> Bool
agrees arena = all verify (permutations ps)
  where
    os = [m | Node m True _ _ <- arena]
    ps = [m | Node m False _ _ <- arena]
    verify answers =
      let table = Map.fromList (zip os answers)
      in case explore arena (table Map.!) of
           Nothing -> not (valid arena answers)
           Just paths -> valid arena answers && all ((== table) . Map.fromList . rounds) paths
    rounds (o : p : xs) = (o, p) : rounds xs
    rounds [] = []
    rounds _ = error "odd play"

-- Keep the original occurrence names when an input changes context.
data Shape (a :: Syntax) where
  Empty :: Shape Unit
  Label :: (KnownSymbol s) => Move -> Proxy s -> Shape (EMB s)
  Neg :: (Ob a) => Move -> Shape a -> Shape (Dual a)
  Pair :: (Ob a, Ob b) => Shape a -> Shape b -> Shape (a ** b)

class (Form a, Arena (Lower (Rep AsGame) a)) => KnownShape (a :: Syntax) where
  shape :: (Int -> [Int] -> Move) -> Shape a

instance KnownShape UnitF where
  shape _ = Empty
instance (KnownSymbol s) => KnownShape (EMB s) where
  shape addr = Label (addr 0 []) (Proxy @s)
instance (KnownShape a) => KnownShape (DualF a) where
  shape addr = Neg (addr 0 []) (shape @a (\i path -> addr 0 (i : path)))
instance (KnownShape a, KnownShape b) => KnownShape (a **! b) where
  shape addr = Pair (shape @a addr) (shape @b (\i -> addr (i + width)))
    where
      width = length (forest @(Lower (Rep AsGame) a))

data SomeShape where
  SomeShape :: (KnownShape a) => Proxy a -> SomeShape

-- Choose a right-associated representative for each runtime forest.
reify :: [Tree] -> SomeShape
reify [] = SomeShape (Proxy @(Unit :: Syntax))
reify [Leaf s] = case someSymbolVal s of
  SomeSymbol (_ :: Proxy s) -> SomeShape (Proxy @(EMB s :: Syntax))
reify [Root ts] = case reify ts of
  SomeShape @a _ -> SomeShape (Proxy @(Dual a))
reify (t : ts) = case (reify [t], reify ts) of
  (SomeShape @a _, SomeShape @b _) -> SomeShape (Proxy @(a ** b))

rootsOf :: Shape a -> [Move]
rootsOf Empty = []
rootsOf (Pair a b) = rootsOf a ++ rootsOf b
rootsOf (Label m _) = [m]
rootsOf (Neg m _) = [m]

-- Each input occurrence contributes one choice. Packing results only
-- records whether either child has become empty.
data Partition a where
  Partition :: (Ob x, Ob y) => Shape x -> Shape y -> Split a x y -> Partition a

data Packed a b where
  Packed :: (Ob x) => Shape x -> Merge a b x -> Packed a b

size :: (Ob x) => Shape x -> Size x
size Empty = EmptyBlock
size Label{} = Nonempty
size Neg{} = Nonempty
size Pair{} = Nonempty

pack :: (Ob a, Ob b) => Shape a -> Shape b -> Packed a b
pack a b = case joinBlocks (size a) (size b) of
  Joined _ SkipL -> Packed b SkipL
  Joined _ SkipR -> Packed a SkipR
  Joined _ Keep -> Packed (Pair a b) Keep

partitionInputs :: forall a. (Ob a) => (Move -> Bool) -> Shape a -> Partition a
partitionInputs choose (Pair a b) =
  case (partitionInputs choose a, partitionInputs choose b) of
    (Partition x y f, Partition z w g) -> case (pack x z, pack y w) of
      (Packed l h, Packed r k) -> Partition l r (Branch f g h k)
partitionInputs _ Empty = Partition Empty Empty Zero
partitionInputs choose a@(Label m _) = if choose m then Partition a Empty L else Partition Empty a R
partitionInputs choose a@(Neg m _) = if choose m then Partition a Empty L else Partition Empty a R

-- Forget game addresses at readback. The routing proofs determine every
-- free and bound occurrence, including repeated ports of the same type.
layout :: Shape x -> Ports x ()
layout Empty = None
layout Label{} = Port ()
layout Neg{} = Port ()
layout (Pair l r) = Fork (layout l) (layout r)

name :: forall x. (KnownShape x) => String
name = go (shape @x S)
  where
    go :: Shape a -> String
    go Empty = "I"
    go (Label _ s) = symbolVal s
    go (Neg _ a) = go a ++ "^"
    go (Pair a b) = "(" ++ go a ++ " * " ++ go b ++ ")"

inputs :: forall x. (KnownShape x) => Ports x Int
inputs = fst (number (layout (shape @x S)) 0)

terms :: forall x a. (KnownShape x) => Value x a -> [H.Term Int]
terms = erase (inputs @x)

typed :: forall x a. (KnownShape x, KnownShape a) => Free x a -> Maybe (Value x a)
typed f = focus @x @a (normalForm f)

syntax :: forall x a. (KnownShape x, KnownShape a) => Free x a -> Maybe [H.Term Int]
syntax f = terms <$> typed f

sameForms :: (KnownShape x, KnownShape a) => Free x a -> Bool
sameForms f = syntax f == Just (direct f)

-- Rebuild a command from a bare head and cuts. In one-sided syntax
-- turning the entire sequent around gives a second derivation.
data Side = Forward | Turned

assemble :: Side -> Command x -> Free x F
assemble side (MuTilde @_ @_ @a @r Bound shuffle v) =
  plug @r @a @(Dual a) side v (applyDual @Syntax @a . swap) . swap . routing (dropRight shuffle)

-- Fill the left block of a command, keeping the right block as spectators.
plug :: forall x a b. (Ob x, Ob a, Ob b) => Side -> Value x a -> Free (a ** b) F -> Free (x ** b) F
plug _ v@Variable{} k = k . (denote v ** id)
plug _ v@Trivial{} k = k . (denote v ** id)
plug side (Together @l @r @p @q route u v) k =
  let left = plug @l @p @(q ** b) side u (k . associatorInv)
      right = plug @r @q @(b ** l) side v (left . swap . associatorInv)
  in right . associator . swap . associator . (routing route ** id)
plug side v@(MuTilde @_ @t _ _ _) k =
  let opposite Forward = Turned
      opposite Turned = Forward
      h = assemble (opposite side) (expose v)
  in case side of
       Forward ->
         let f = Pairing (curryDual @Syntax @x @(t ** Unit) (h . (id ** rightUnitor)))
             g = Pairing k
         in uncurryDual @(Unit ** Unit) (index (Multi.negative @t @x @Unit @b @Unit f g)) . (id ** rightUnitorInv) . rightUnitorInv
       Turned ->
         let f = Pairing (curryDual @Syntax @Unit @(Dual t ** b) (k . leftUnitor))
             g = Pairing (h . swap)
         in uncurryDual @(Unit ** b) (index (Multi.positive @t @Unit @b @x @Unit f g)) . (leftUnitorInv ** leftUnitorInv)

-- A positive output a is a continuation input D a in the one-sided
-- context. The same command body admits two readings at this boundary.
type Polar = DUPLOID (Pole Syntax)
type Pos (a :: Syntax) = P a :: Polar
type NegPort (b :: Syntax) = N (OP b) :: Polar

mu :: forall x a. (Ob x, Ob a) => Command (x ** Dual a) -> Duploid (Pos x) (Pos a)
mu body = Duploid (Pole (denote body))

context :: forall a b. (Ob a, Ob b) => Command (a ** b) -> Duploid (Pos a) (NegPort b)
context body = Duploid (Pole (denote body))

-- The two substitutions for a cut. Each keeps the other command's
-- spectator port and substitutes only at the bound occurrence.
positiveCut
  :: forall x a b
   . (Ob x, Ob a, Ob b)
  => Command (x ** Dual a) -> Command (a ** b) -> Free (x ** b) (Dual Unit)
positiveCut f g = denote f . (id ** curryDual @Syntax @b @a (denote g . swap @Syntax @b @a))

negativeCut
  :: forall x a b
   . (Ob x, Ob a, Ob b)
  => Command (x ** a) -> Command (Dual a ** b) -> Free (x ** b) (Dual Unit)
negativeCut f g = denote g . (curryDual @Syntax @x @a (denote f) ** id)

focus
  :: forall a b
   . (KnownShape a, KnownShape b)
  => Wiring (Lower (Rep AsGame) a) (Lower (Rep AsGame) b) -> Maybe (Value a b)
focus (Wiring answers)
  | valid arena answers = build (shape @a S) (shape @b T)
  | otherwise = Nothing
  where
    arena = arenaFor @(Lower (Rep AsGame) a) @(Lower (Rep AsGame) b)
    table = Map.fromList (zip [m | Node m True _ _ <- arena] answers)
    children = Map.fromListWith (++) [(p, [m]) | Node m True _ (Just p) <- arena]
    -- Collect all responses used below a set of questions.
    used m = let n = table Map.! m in n : concatMap used (Map.findWithDefault [] n children)
    build :: forall x y. (Ob x, Ob y) => Shape x -> Shape y -> Maybe (Value x y)
    build x (Pair l r) =
      let wanted = Set.fromList (concatMap used (rootsOf l))
      in case partitionInputs (\m -> Set.member m wanted) x of
           Partition u v shuffle -> do
             f <- build u l
             g <- build v r
             pure (Together shuffle f g)
    build x (Neg m bound) = do
      n <- Map.lookup m table
      case partitionInputs (== n) (Pair x bound) of
        Partition (Neg _ args) rest shuffle -> do
          f <- build rest args
          pure (MuTilde Bound shuffle f)
        _ -> Nothing
    -- All remaining ports must supply the requested atom or unit.
    build x y = case (partitionInputs (const True) x, y) of
      (Partition Empty Empty shuffle, Empty) -> Just (Trivial shuffle)
      (Partition (Label n p) Empty shuffle, Label m q) | Map.lookup m table == Just n -> do
        Refl <- sameSymbol p q
        pure (Variable shuffle)
      _ -> Nothing

readback
  :: forall a b
   . (KnownShape a, KnownShape b)
  => Wiring (Lower (Rep AsGame) a) (Lower (Rep AsGame) b) -> Maybe (Free a b)
readback w = denote <$> focus @a @b w

-- Test both rejection and reconstruction against the play enumerator.
roundTrips :: [Tree] -> [Tree] -> Bool
roundTrips a b = case (reify a, reify b) of
  (SomeShape @x _, SomeShape @y _) ->
    let arena = nodes S False a ++ nodes T True b
        os = [m | Node m True _ _ <- arena]
        ps = [m | Node m False _ _ <- arena]
        verify answers =
          let table = Map.fromList (zip os answers)
          in case (explore arena (table Map.!), readback @x @y (Wiring answers)) of
               (Nothing, Nothing) -> True
               (Just paths, Just f) -> normalForm f == Wiring answers && plays (interpret f) == paths && sameForms f
               _ -> False
    in length os == length ps && all verify (permutations ps)

type R = D I
type A = Atom "a"
type B = Atom "b"
type X = Tensor A B
type F = Dual Unit :: Syntax
type FA = EMB "a" :: Syntax

-- Read a pairing back with its last port exposed as a binder.
bodyOf
  :: forall x a
   . (KnownShape x, KnownShape a)
  => Free x (Dual a) -> Maybe (Command (x ** a))
bodyOf f = expose <$> focus @x @(Dual a) (normalForm f)

type Two = FA ** FA

-- A single PN reassociation exposes the head of any computation.
-- The other polarity uses the same pairing with its blocks exchanged.
probe :: forall x a. (KnownShape x, KnownShape a) => Free x (Dual (Dual a)) -> (Bool, Bool)
probe term =
  let f = Duploid (Pole (uncurryDual @(Dual a) term)) :: Duploid (Pos x) (Pos a)
      g = up @(Pos a)
      h = down @(NegPort (Dual a))
      returns = case direct term of
        [H.Bind 1 (H.Call (Left 0) _)] -> True
        _ -> False
  in case ((h ◦ g) • f, h ◦ (g • f)) of
       (Duploid (Pole l), Duploid (Pole r)) -> (returns, direct l == direct r)

probes :: [(Bool, Bool)]
probes =
  [ probe @x @a f
  | n <- [0, 2, 4, 6]
  , i <- [0 .. n]
  , xs <- forests i
  , as <- forests (n - i)
  , SomeShape @x _ <- [reify xs]
  , SomeShape @a _ <- [reify as]
  , f <- arrows @x @(Dual (Dual a))
  ]

cutChecks :: Bool
cutChecks = case (bodyOf @Two @(Dual Two) sendSwap, bodyOf @(Dual Two) @Two receiveSwap) of
  (Just f, Just g) ->
    let pos = mu @Two @Two f
        neg = Duploid (Pole (denote g)) :: Duploid (NegPort Two) (NegPort Two)
        positive = positiveCut @Two @Two @(Dual Two) f f
        negative = negativeCut @(Dual Two) @Two @Two g g
    in case (context @Two @(Dual Two) f • pos, neg ◦ context @(Dual Two) @Two g) of
         (Duploid (Pole p), Duploid (Pole q)) ->
           sameForms p
             && sameForms q
             && normalForm positive == normalForm p
             && normalForm negative == normalForm q
             && normalForm p == normalForm (applyDual @Syntax @Two . swap @Syntax @Two @(Dual Two))
             && normalForm q == normalForm (applyDual @Syntax @Two)
  _ -> False
  where
    exchange = swap @Syntax @FA @FA
    sendSwap = doubleNegInv @Syntax @Two . exchange
    receiveSwap = dual exchange

-- The producer is μ α. ⟨m | α⟩ with m : D (D Two). Passing the
-- exchange context must transport m by D (D exchange).
type Pending = Dual (Dual Two)

pendingCut :: Bool
pendingCut = case (bodyOf @Pending @(Dual Two) id, bodyOf @Two @(Dual Two) (doubleNegInv @Syntax @Two . exchange)) of
  (Just f, Just g) -> case context @Two @(Dual Two) g • mu @Pending @Two f of
    Duploid (Pole p) ->
      sameForms p
        && normalForm p == normalForm (positiveCut @Pending @Two @(Dual Two) f g)
        && normalForm (curryDual @Syntax @Pending @(Dual Two) p) == normalForm (dual (dual exchange))
        && normalForm p /= normalForm (denote f)
  _ -> False
  where
    exchange = swap @Syntax @FA @FA

-- Enumerate premises, never the expected composite. Compare syntax
-- after substitution with readback of interaction and hiding.
inhabitants :: forall x y. (KnownShape x, KnownShape y) => [Value x y]
inhabitants =
  [ v
  | length os == length ps
  , answers <- matching os ps
  , Just v <- [focus @x @y (Wiring answers)]
  ]
  where
    arena = arenaFor @(Lower (Rep AsGame) x) @(Lower (Rep AsGame) y)
    os = [c | Node _ True c _ <- arena]
    ps = [(m, c) | Node m False c _ <- arena]
    -- Only a matching colour can answer a question. The separate
    -- validity tests above still try all permutations, including invalid ones.
    matching [] _ = [[]]
    matching (c : cs) available =
      [m : ms | p@(m, d) <- available, c == d, ms <- matching cs (delete p available)]

-- Generate targets independently of any path in the polarised calculus.
arrows :: forall x y. (KnownShape x, KnownShape y) => [Free x y]
arrows = map denote (inhabitants @x @y)

composites :: [Tree] -> [Tree] -> [[Tree]] -> [Bool]
composites a b targets = case (reify a, reify b) of
  (SomeShape @x _, SomeShape @y _) ->
    [ case (terms f, terms g, terms <$> focus @x @z (wiring (interpret (denote g) . interpret (denote f)))) of
        (u, v, Just expected) ->
          terms (Sub.compose f g) == expected
            && H.compose u v == Just expected
            && direct (denote g . denote f) == expected
            && Cuts.agrees u v expected
        _ -> False
    | f <- inhabitants @x @y
    , SomeShape @z _ <- map reify targets
    , g <- inhabitants @y @z
    ]

positiveChecks :: forall x a b. (KnownShape x, KnownShape a, KnownShape b) => [Bool]
positiveChecks =
  [ case (terms f, terms g, syntax (curryDual @Syntax @x @b (positiveCut @x @a @b (expose f) (expose g)))) of
      (u, v, Just expected) -> case typed @b @(Dual a) (curryDual @Syntax @b @a (denote (expose g) . swap)) of
        Just k ->
          H.positive arity u v == Just expected
            && terms (abstract (Sub.send f k)) == expected
        Nothing -> False
      _ -> False
  | f <- inhabitants @x @(Dual (Dual a))
  , g <- inhabitants @a @(Dual b)
  ]
  where
    arity = length (rootsOf (shape @a S))

type Four = (FA ** FA) ** (FA ** FA)
type Eight = Four ** Four

-- In the one-sided presentation both positive tensor and negative
-- par flatten to blocks. Only shifting a block introduces a binder.
type FB = EMB "b" :: Syntax
type FC = EMB "c" :: Syntax
type FE = EMB "e" :: Syntax
type FY = EMB "y" :: Syntax
type Step a = Dual (a ** Dual a) :: Syntax
type JoinPorts = Step FA ** Step FB ** FA ** FB ** Dual (FA ** FB)
type ForkPorts = Dual (Dual FC ** Dual FE ** FY) ** Dual (FA ** FC) ** Dual (FB ** FE) ** FA ** FB ** FY

type JoinThree = Step FA ** Step FB ** Step FC ** FA ** FB ** FC ** Dual (FA ** FB ** FC)

-- Slots [0,n) are steps, [n,2n) inputs, 2n the consumer. Use fresh
-- names above 2n for the results, then abstract each at its own step.
schedules :: Int -> [H.Call Int]
schedules n = [foldr step finish order | order <- permutations indices]
  where
    indices = [0 .. n - 1]
    result i = 2 * n + 1 + i
    finish = H.Call (2 * n) [H.Use (result i) | i <- indices]
    step i body = H.Call i [H.Use (n + i), H.Bind 1 (bind <$> body)]
      where
        bind x = if x == result i then Left 0 else Right x

-- Alternate the polarity at each binder, trying both starting choices.
-- Compare the resulting FREE arrows with the game and the scoped syntax.
cutRoundTrip :: forall x. (KnownShape x) => Value x F -> Bool
cutRoundTrip v = all agreesWith [Forward, Turned]
  where
    agreesWith side =
      let rebuilt = assemble side v
      in direct rebuilt == terms v && normalForm rebuilt == normalForm (denote v)

cutCases :: [Bool]
cutCases =
  [ cutRoundTrip v
  | n <- [1, 3, 5, 7]
  , ts <- forests n
  , SomeShape @x _ <- [reify ts]
  , v <- inhabitants @x @F
  ]

-- A signed block has one base atom of each polarity. Shifting a
-- sub-block reverses its sign. Size counts both atoms and shifts.
blocks :: String -> String -> Int -> [[Tree]]
blocks _ _ 0 = [[]]
blocks a b n =
  [Leaf a : rest | rest <- blocks a b (n - 1)]
    ++ [Root ts : rest | i <- [0 .. n - 1], ts <- blocks b a i, rest <- blocks a b (n - 1 - i)]

-- Could any negative block stand for the missing negation of a?
-- A moved identity would be a command on N and the consumer ↑a.
movedIdentities :: [Int]
movedIdentities =
  [ length (inhabitants @x @F)
  | n <- [0 .. 5]
  , ns <- blocks "b" "a" n
  , SomeShape @x _ <- [reify (ns ++ [Root [Leaf "a"]])]
  ]

-- Compare whole scoped trees, including the partition of the context.
commands :: forall (a :: Syntax). (KnownShape a) => [H.Call Int] -> Bool
commands expected =
  let vs = inhabitants @a @F
      actual = map (direct . denote) vs
      wanted = [[H.Bind 0 (Right <$> body)] | body <- expected]
      identities = case (typed @a @a id, typed @F @F id) of
        (Just l, Just r) -> all (\v -> terms (Sub.compose l v) == terms v && terms (Sub.compose v r) == terms v) vs
        _ -> False
  in identities && all cutRoundTrip vs && length actual == length wanted && null (actual List.\\ wanted)

-- Independently select a row and a column for each occurrence.
-- The two ways of reading the four cells must agree as FREE arrows.
grid :: (Ob x) => Shape x -> [Move] -> [Move] -> Bool
grid input rows cols =
  case partitionInputs (`elem` rows) input of
    Partition l r outer -> case (partitionInputs (`elem` cols) l, partitionInputs (`elem` cols) r) of
      (Partition _ _ first, Partition _ _ second) ->
        case regroup outer first second of
          Regroup whole left right ->
            direct (routing whole) == [H.Use i | S i [] <- ordered]
              && direct ((routing left ** routing right) . routing whole)
                == direct (swapInner . (routing first ** routing second) . routing outer)
  where
    (yes, no) = List.partition (`elem` cols) (rootsOf input)
    ordered = yes ++ no

test :: TestTree
test =
  testGroup
    "Games"
    [ testProperty "stable splits preserve order on both sides" $ do
        let input = shape @((Unit ** Two) ** (Two ** Unit)) S
            stable selected = case partitionInputs (\m -> m `elem` selected) input of
              Partition l r witness ->
                let (xs, ys) = List.partition (`elem` selected) (rootsOf input)
                in rootsOf l == xs
                     && rootsOf r == ys
                     && direct (routing witness) == [H.Use i | S i [] <- xs ++ ys]
        check "all 16 partitions of repeated atoms with units" (all stable (List.subsequences (rootsOf input)))
        let subsets = List.subsequences (rootsOf input)
        check "all 256 regroupings" (and [grid input rows cols | rows <- subsets, cols <- subsets])
        let v = id :: Free ((Dual FA ** Unit) ** (FA ** Dual FA)) ((Dual FA ** Unit) ** (FA ** Dual FA))
        check
          "exchange with a binder and empty component"
          ( case typed v of
              Just pairs -> terms (interchange pairs) == direct (swapInner . v)
              Nothing -> False
          )
        let relay = MuTilde Bound (Branch L R SkipR SkipL) (Variable L) :: Value (Dual FA) (Dual FA)
            empty = MuTilde Bound (Branch L Zero SkipR SkipL) (Trivial Zero) :: Value F F
        check "pick a consumer and keep its bound argument" (terms relay == direct (id :: Free (Dual FA) (Dual FA)))
        check "no choice at an empty binder" (terms empty == direct (id :: Free F F))
    , testProperty "the shift probe detects returned values" $ do
        check "both outcomes" ((True, True) `elem` probes && (False, False) `elem` probes)
        check "head criterion" (all (uncurry (==)) probes)
        check "exchange returns" (probe @Two @Two (doubleNegInv . swap) == (True, True))
        check "pending computation" (probe @Pending @Two id == (False, False))
    , testProperty "moving an atom needs its opposite-side occurrence" $ do
        check "no signed negative block" (movedIdentities == replicate 515 0)
        let pairing = doubleNegInv @Syntax @FA . leftUnitor @Syntax @FA
            moved = linDist @Syntax @Unit @FA @(Dual FA) pairing
            restored = linDistInv @Syntax @Unit @FA @(Dual FA) moved
        check "move the identity" (direct moved == [H.Bind 2 (H.Call (Left 1) [H.Use (Left 0)])])
        check "inverse" (normalForm restored == normalForm pairing)
        check "one command with the dual atom" (commands @(FA ** Dual FA) [H.Call 1 [H.Use 0]])
    , testProperty "turning ports adds a crossed wiring only at matching colours" $ do
        let straight = H.Call 0 [H.Use 1, H.Use 2]
            crossed = H.Call 0 [H.Use 2, H.Use 1]
        check "unrelated atoms" (commands @(Dual (FA ** FB) ** FA ** FB) [straight])
        check "dual occurrences of one atom" (commands @(Dual Two ** Two) [straight, crossed])
    , testProperty "reconstruct commands by alternating multiport cuts" $ do
        check "1 + 3 + 26 + 367 regular commands" (length cutCases == 397 && and cutCases)
    , testProperty "independent steps can reach a common consumer in any order" $ do
        check "two schedules" (commands @JoinPorts (schedules 2))
        check "six schedules" (commands @JoinThree (schedules 3))
        let shortened = [Cuts.short (H.Bind 0 (Right <$> c)) | c <- schedules 3]
        check "eta preserves the six schedules" (length (List.nub shortened) == 6)
    , testProperty "eta contracts only ordered forwarding blocks" $ do
        let relay is = H.Bind (length is) (H.Call (Right "h") (map (H.Use . Left) is))
        check "empty" (Cuts.short (relay []) == H.Use "h")
        check "pair" (Cuts.short (relay [0, 1]) == H.Use "h")
        check "exchange survives" (Cuts.short (relay [1, 0]) == relay [1, 0])
    , testProperty "a tensor of thunks splits the context into sibling commands" $ do
        let branch f x = H.Bind 1 (H.Call (Right f) [H.Use (Right x), H.Use (Left 0)])
        check "unique split" (commands @ForkPorts [H.Call 0 [branch 1 3, branch 2 4, H.Use 5]])
    , testProperty "shifting a block binds all its ports at once" $ do
        let forward n = H.Bind n (H.Call (Right 1) [H.Use (Left i) | i <- [0 .. n - 1]])
        check "binary" (commands @(Dual (Dual (FA ** FB)) ** Dual (FA ** FB)) [H.Call 0 [forward 2]])
        check "nullary" (commands @(Dual F ** F) [H.Call 0 [forward 0]])
    , testProperty "wiring criterion agrees with exhaustive play" $ do
        let arenas =
              [ (a, b, ns)
              | n <- [0, 2, 4, 6]
              , i <- [0 .. n]
              , a <- forests i
              , b <- forests (n - i)
              , let ns = nodes S False a ++ nodes T True b
              , length [m | Node m True _ _ <- ns] == n `div` 2
              ]
        check "all regular matchings through six moves" (all (\(_, _, ns) -> agrees ns) arenas)
        check "readback through six moves" (all (\(a, b, _) -> roundTrips a b) arenas)
        check "bind and exchange" (roundTrips [] [Root [Root [Leaf "a", Leaf "b"], Leaf "b", Leaf "a"]])
        check "repeated atoms" (roundTrips [Leaf "a", Leaf "a"] [Leaf "a", Leaf "a"])
        check "different atoms" (roundTrips [Leaf "a"] [Leaf "b"])
        check "atomic colours" (agrees (arenaFor @X @X))
        check "mixed leaves" (agrees (arenaFor @(D A) @(D A)))
        check "duplicate response" (not (valid (arenaFor @(Tensor A A) @(Tensor A A)) [S 0 [], S 0 []]))
    , testProperty "direct fold expands consumers and binds the final input block" $ do
        let atom = H.Use
            intro = doubleNegInv @Syntax @FA
            consumer = id :: Free (Dual FA) (Dual FA)
            evaluation = applyDual @Syntax @FA
        check
          "identity at a consumer"
          (direct consumer == [H.Bind 1 (H.Call (Right 0) [atom (Left 0)])])
        check
          "evaluation under an empty binder"
          (direct evaluation == [H.Bind 0 (H.Call (Right 0) [atom (Right 1)])])
        check
          "currying evaluation"
          (direct (curryDual @Syntax @(Dual FA) @FA evaluation) == direct consumer)
        check
          "double negation introduction"
          (direct intro == [H.Bind 1 (H.Call (Left 0) [atom (Right 0)])])
        check
          "tensor shifts just the free slots"
          ( direct (intro ** consumer)
              == [ H.Bind 1 (H.Call (Left 0) [atom (Right 0)])
                 , H.Bind 1 (H.Call (Right 1) [atom (Left 0)])
                 ]
          )
        check
          "nested consumer expansion"
          ( direct (id :: Free (Dual (Dual FA)) (Dual (Dual FA)))
              == [H.Bind 1 (H.Call (Right 0) [H.Bind 1 (H.Call (Right (Left 0)) [atom (Left 0)])])]
          )
    , testProperty "substituting a head exposes the next cut" $ do
        -- (μ̃ k. k x) (μ̃ y. h y) reduces twice to h x.
        let producer = H.Bind 1 (H.Call (Left 0) [H.Use (Right "x")])
            consumer = H.Bind 1 (H.Call (Right "h") [H.Use (Left 0)])
            relay = H.Bind 1 (H.Call (Right 0) [H.Use (Left 0)])
        let produce = MuTilde Bound (Branch R L SkipL SkipR) (Variable L) :: Value FA (Dual (Dual FA))
            consume = MuTilde Bound (Branch L R SkipR SkipL) (Variable L) :: Value (Dual FA) (Dual FA)
        check
          "typed cascade"
          ( case Sub.send produce consume of
              MuTilde Bound (Branch (Branch R L SkipL SkipR) Zero SkipR SkipR) (Variable L) -> True
          )
        check "cascade" (H.send producer [consumer] == Just (H.Call "h" [H.Use "x"]))
        check "free head stays free under a binder" (H.compose [consumer] [relay] == Just [consumer])
        check "missing argument" (H.send producer [] == Nothing)
    , testProperty "typed and erased substitution and cut equations agree with interaction and hiding" $ do
        let small = [ts | n <- [0 .. 4], ts <- forests n]
            cases = [ok | a <- small, b <- small, ok <- composites a b small]
        check "regular forests" (length cases == 6774 && and cases)
        let pair = [Leaf "a", Leaf "a"]
            consumer = [Root pair]
            pending = [Root consumer]
            labelled = composites consumer consumer [consumer] ++ composites pair pending [pending]
        check "repeated atoms under binders" (labelled == replicate 8 True)
        check "positive cut" (positiveChecks @Two @Two @(Dual Two) == replicate 4 True)
        check "pending computation" (positiveChecks @Pending @Two @(Dual Two) == replicate 4 True)
        check "empty argument" (positiveChecks @Unit @Unit @F == [True])
    , testProperty "focused commands agree with both Duploid cuts" $ do
        check "exchange twice" cutChecks
        check "pass a continuation to a pending computation" pendingCut
    , testProperty "readback preserves the original tensor types" $ do
        let remove = leftUnitor @Syntax @FA . rightUnitor @Syntax @(Unit ** FA)
            replay :: forall a b. (KnownShape a, KnownShape b) => Free a b -> Bool
            replay f = sameForms f && (normalForm <$> readback @a @b (normalForm f)) == Just (normalForm f)
        check "explicit units" (replay remove)
        check "reassociate" (replay (associator @Syntax @FA @F @FA))
        check "nested consumer" (replay (applyDual @Syntax @(FA ** F)))
    , testProperty "sixteen independent roots without enumerating 16! plays" $ do
        let exchange = swap @Syntax @Eight @Eight
            straight = id :: Free (Eight ** Eight) (Eight ** Eight)
        check "both folds" (sameForms exchange && sameForms (exchange . exchange))
        check "block swap" (normalForm exchange == Wiring [S i [] | i <- [8 .. 15] ++ [0 .. 7]])
        check
          "read back block swap"
          ((normalForm <$> readback @(Eight ** Eight) @(Eight ** Eight) (normalForm exchange)) == Just (normalForm exchange))
        check "cancel" (normalForm (exchange . exchange) == normalForm straight)
    , testProperty "the pole is a proper retract" $ do
        let intro = doubleNegInv @Syntax @F
            elim = tripleNeg @(Unit :: Syntax)
            s = S 0
            t = T 0
        check
          "copycat"
          ( plays (interpret (id :: Free (Dual (Dual F)) (Dual (Dual F))))
              == [[t [], s [], s [0], t [0], t [0, 0], s [0, 0]]]
          )
        check
          "other endomorphism"
          ( plays (interpret (intro . elim))
              == [[t [], t [0], t [0, 0], s [], s [0], s [0, 0]]]
          )
        check "both folds preserve the retract" (sameForms (intro . elim) && sameForms (elim . intro))
        check "distinct focused terms" (direct (intro . elim) /= direct (id :: Free (Dual (Dual F)) (Dual (Dual F))))
        check "focused retraction" (direct (elim . intro) == direct (id :: Free F F))
        check "distinct wirings" (normalForm (intro . elim) /= normalForm (id :: Free (Dual (Dual F)) (Dual (Dual F))))
        check "same wiring" (normalForm (elim . intro) == normalForm (id :: Free F F))
        check "retraction" (plays (interpret (elim . intro)) == [[t [], s []]])
    , testProperty "atomic occurrences and interleaving" $ do
        let exchange = interpret (swap @Syntax @FA @FA)
            straight = plays (id :: Strategy (Tensor A A) (Tensor A A))
        check "exchange wiring" (wiring exchange == Wiring [S 1 [], S 0 []])
        check "both orders" (length straight == 2)
        check "distinct responses" (plays exchange /= straight)
        check "symmetry" (plays (exchange . exchange) == straight)
        check "unit" (plays (one :: Strategy I I) == [[]])
    , testProperty "distribution across two different atoms" $ do
        let f = applyDual @Game @X . associator @Game @(D X) @A @B
            split = curryDual @Game @(Tensor (D X) A) @B f
            merged = linDist @Game @(D X) @A @B split
        check "merge" (plays merged == plays (id :: Strategy (D X) (D X)))
        check "split" (plays (linDistInv @Game @(D X) @A @B merged) == plays split)
    , testProperty "representation at the pole" $ do
        let pairing = applyDual @Game @X . swap @Game @X @(D X)
            q = dual (swap @Game @A @B)
        check "unit evaluation" (plays (applyDual @Game @I) == plays (rightUnitor @Game @R))
        check "uncurry after curry" (plays (uncurryDual @(D X) (curryDual @Game @X @(D X) pairing)) == plays pairing)
        check "curry after uncurry" (plays (curryDual @Game @(D (Tensor B A)) @X (uncurryDual @X q)) == plays q)
        check
          "dual composition"
          ( plays (dual (dual (swap @Game @B @A)) . dual q)
              == plays (id :: Strategy (D (D X)) (D (D X)))
          )
    ]
