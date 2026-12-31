{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | String diagrams rendered to Graphviz: 'Dot' is a monoidal category of diagram fragments
-- ('node', 'line', the adjunction unit and counit 'unitAdj'\/'counitAdj', ...) indexed by their typed input and
-- output wires, and 'run' emits the composed diagram as dot source.
module Proarrow.Tools.Diagrams.Dot where

import Data.Bifunctor (first)
import Data.Char (digitToInt, isDigit)
import Data.List qualified as List
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:) (..))
import GHC.TypeLits (KnownSymbol, Symbol, sameSymbol, symbolVal)
import Prelude hiding (Monoid (..), curry, id, (.))

import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , Strictly (..)
  , SymMonoidal (..)
  , Tensor
  )
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..), applyLViaSwap, curryLViaSwap)
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..))
import Proarrow.Category.Monoidal.CopyDiscard (CopyDiscard)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Category.Monoidal.Hypergraph
  ( ExpHG
  , Frobenius
  , Hypergraph
  , Sized (..)
  , applyHG
  , cap
  , cup
  , curryHG
  , dualHG
  , linDistHG
  , linDistInvHG
  )
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Category.Monoidal.Rev qualified as Rev
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Category.Monoidal.Strength (Costrong (..), TracedMonoidal, trace)
import Proarrow.Category.Monoidal.Strictified (IsList (..), type (++))
import Proarrow.Core (CAT, CategoryOf (..), Is, Kind, Profunctor (..), Promonad (..), UN, dimapDefault)
import Proarrow.Monoid (CocommutativeComonoid, CommutativeMonoid, Comonoid (..), Monoid (..))
import Proarrow.Object (eqListOf, lengthListOf, mapListOf)
import Proarrow.Optic.Iso (DecidableIso (..), isoFromEquality)

type Port = String -- Basically a shown int, but may contain an additional direction (:n, :e, :s, :w)

newtype Vec as x = Vec {unVec :: [x]}
  deriving newtype (Show, Eq, Foldable, Functor)
instance Traversable (Vec as) where
  traverse f (Vec xs) = fmap Vec (traverse f xs)
newtype Fin as = Fin {unFin :: Int}
  deriving newtype (Show, Eq, Num)
(!) :: Vec as x -> Fin as -> x
Vec xs ! Fin i = xs !! i

(+++) :: Vec as x -> Vec bs x -> Vec (as ++ bs) x
Vec xs +++ Vec ys = Vec (xs ++ ys)

split :: (IsList as) => Vec (as ++ bs) x -> (Vec as x, Vec bs x)
split @as (Vec xs) = case splitAt (len @as) xs of (as, bs) -> (Vec as, Vec bs)

len :: (IsList as) => Int
len @as = lengthListOf (sList @as)

ixs :: (IsList as) => Vec as (Fin as)
ixs @as = Vec (map Fin [0 .. len @as - 1])

ixed :: (IsList as) => Vec as x -> Vec as (Fin as, x)
ixed (Vec []) = Vec []
ixed (Vec (x : xs)) = Vec $ (0, x) : fmap (\(i, y) -> (i + 1, y)) (unVec (ixed (Vec xs)))

zipV3 :: Vec as x -> Vec as y -> Vec as z -> Vec as (x, y, z)
zipV3 (Vec xs) (Vec ys) (Vec zs) = Vec (zip3 xs ys zs)

relax :: forall bs as. Fin as -> Fin (as ++ bs)
relax (Fin i) = Fin i

shift :: forall as bs. (IsList as) => Fin bs -> Fin (as ++ bs)
shift (Fin i) = Fin (len @as + i)

eitherF :: forall as bs r. (IsList as) => (Fin as -> r) -> (Fin bs -> r) -> Fin (as ++ bs) -> r
eitherF f g (Fin i)
  | i < len @as = f (Fin i)
  | otherwise = g (Fin (i - len @as))

names :: (IsList (as :: [Symbol])) => Vec as String
names @as = Vec (mapListOf (\ @s -> symbolVal (Proxy @s)) (sList @as))

type SymRefl :: CAT Symbol
data SymRefl a b where
  SymRefl :: (KnownSymbol s) => SymRefl s s
instance Eq (SymRefl a b) where
  SymRefl == SymRefl = True
instance Show (SymRefl a b) where
  show SymRefl = "SymRefl"
instance Profunctor SymRefl where
  dimap = dimapDefault
  r \\ SymRefl = r
instance Promonad SymRefl where
  id = SymRefl
  SymRefl . SymRefl = SymRefl

-- | The discrete category on type-level 'Symbol's, labelling the wires of a string diagram.
instance CategoryOf Symbol where
  type (~>) = SymRefl
  type Ob s = KnownSymbol s

type DOT :: Kind
type data DOT = D [Symbol]

data DotData as bs = DotData
  { inputs :: Vec as (Either (Fin bs) Port)
  , outputs :: Vec bs (Either (Fin as) Port)
  , edges :: [(Port, String, Port)]
  , nodes :: [(NodeKind, String)]
  -- ^ what each node means, and its Graphviz options
  }
  deriving (Show, Eq)

-- | What a node means, as opposed to how it is drawn.
data NodeKind
  = -- | all its wires carry the same value: a (co)monoid point, a cup or a cap
    Spider
  | -- | 'swapNode'
    Crossing
  | -- | a generator, 'node'
    Box
  deriving (Show, Eq, Ord)

type Dot :: CAT DOT
data Dot a b where
  Dot :: (IsList as, IsList bs) => (Int -> (Int, DotData as bs)) -> Dot (D as) (D bs)

instance Show (Dot a b) where
  show (Dot f) = show (getData (Dot f))

instance Profunctor Dot where
  dimap = dimapDefault
  r \\ Dot{} = r
instance Promonad Dot where
  id @(D as) =
    Dot
      (,DotData
          { inputs = fmap Left (ixs @as)
          , outputs = fmap Left (ixs @as)
          , edges = []
          , nodes = []
          })
  Dot @bs l . Dot r = Dot \i ->
    let (k, DotData li lo le ln) = l j; (j, DotData ri ro re rn) = r i
    in ( k
       , DotData
           { inputs = fmap (either (li !) Right) ri
           , outputs = fmap (either (ro !) Right) lo
           , edges = re ++ foldMap (\case (Right n1, n, Right n2) -> [(n1, n, n2)]; _ -> []) (zipV3 ro (names @bs) li) ++ le
           , nodes = rn ++ ln
           }
       )

-- | The category string diagrams are built in: an object @'D' ws@ is the list of wire labels
-- along a boundary, and an arrow accumulates the Graphviz data connecting its input wires to its
-- output wires.
instance CategoryOf DOT where
  type (~>) = Dot
  type Ob a = (Is D a, IsList (UN D a))

instance MonoidalProfunctor Dot where
  one = Dot (,DotData (Vec []) (Vec []) [] [])
  Dot @lis @los l ** Dot @ris @ros r = withIsList2 @lis @ris $ withIsList2 @los @ros $ Dot \i ->
    let (j, DotData li lo le ln) = l i; (k, DotData ri ro re rn) = r j
    in ( k
       , DotData
           { inputs = fmap (first (relax @ros)) li +++ fmap (first (shift @los)) ri
           , outputs = fmap (first (relax @ris)) lo +++ fmap (first (shift @lis)) ro
           , edges = le ++ re
           , nodes = ln ++ rn
           }
       )
instance Monoidal DOT

instance Premonoidal DOT where
  type Unit = D '[]
  type ls ** rs = D (UN D ls ++ UN D rs)
  withOb2 @(D ls) @(D rs) r = withIsList2 @ls @rs r
  associator @as @bs @cs = associatorDefault @as @bs @cs
  associatorInv @as @bs @cs = associatorDefault @as @bs @cs
instance SymMonoidal DOT where
  swap @(D as) @(D bs) =
    withIsList2 @as @bs $
      withIsList2 @bs @as $
        Dot \n ->
          let as = ixs @as; bs = ixs @bs
          in ( n
             , DotData
                 { inputs = fmap Left (fmap (shift @bs) as +++ fmap (relax @as) bs)
                 , outputs = fmap Left (fmap (shift @as) bs +++ fmap (relax @bs) as)
                 , edges = []
                 , nodes = []
                 }
             )

-- | One point node for each wire of @as@. @inAt@ and @outAt@ say which wire's node each input and
-- output is attached to, and at which port. Drawing the (co)monoid on several wires as a single
-- point would not say which output continues which input.
pointsPerWire
  :: forall (as :: [Symbol]) xs ys
   . (IsList as, IsList xs, IsList ys)
  => (Fin xs -> (Int, String))
  -> (Fin ys -> (Int, String))
  -> String
  -> Dot (D xs) (D ys)
pointsPerWire inAt outAt opts = Dot \n ->
  let at :: forall zs ws. (Fin zs -> (Int, String)) -> Fin zs -> Either (Fin ws) Port
      at f i = let (w, port) = f i in Right (show (n + w) ++ port)
  in ( n + len @as
     , DotData
         { inputs = fmap (at inAt) (ixs @xs)
         , outputs = fmap (at outAt) (ixs @ys)
         , edges = []
         , nodes = replicate (len @as) (Spider, opts)
         }
     )

-- | Attaches at the given port of wire @i@'s point.
wireAt :: String -> Fin as -> (Int, String)
wireAt port (Fin i) = (i, port)

-- | Attaches wire @i@ of either copy in @as ++ as@ to wire @i@'s point, the first copy at the
-- first port and the second at the second.
eitherCopy :: forall (as :: [Symbol]). (IsList as) => String -> String -> Fin (as ++ as) -> (Int, String)
eitherCopy l r = eitherF @as @as (wireAt l) (wireAt r)

instance (Ob as) => Monoid (D as) where
  mempty = pointsPerWire @as (wireAt "") (wireAt ":s") "shape=point; width=0.07; fillcolor=white"
  mappend =
    withIsList2 @as @as $
      pointsPerWire @as (eitherCopy @as ":nw" ":ne") (wireAt ":s") "shape=point; width=0.07; fillcolor=white"
instance (Ob as) => Comonoid (D as) where
  counit = pointsPerWire @as (wireAt ":n") (wireAt "") "shape=point; width=0.07"
  comult =
    withIsList2 @as @as $
      pointsPerWire @as (wireAt ":n") (eitherCopy @as ":sw" ":se") "shape=point; width=0.07"
instance (Ob as) => CocommutativeComonoid (D as)
instance (Ob as) => CommutativeMonoid (D as)

-- | The points are spiders: on each wire, merging and copying are the special commutative
-- Frobenius structure.
instance (Ob as) => Frobenius (D as)

instance CopyDiscard DOT

-- | The points make every object a special commutative Frobenius object, so a diagram's wires can
-- be bent: each object is its own dual, with cups and caps drawn as a copy or merge point next to
-- a unit or counit point.
instance Hypergraph DOT

instance Sized DOT where
  sizeOf = 2

-- | Two objects are isomorphic when they have the same wires.
instance DecidableIso DOT where
  isoOf @_ @(D as) @(D bs) = isoFromEquality ((\Refl -> Refl) <$> eqListOf eqSymbol (sList @as) (sList @bs))

-- | Whether two symbols are the same.
eqSymbol :: forall x y. (KnownSymbol x, KnownSymbol y) => Maybe (x :~: y)
eqSymbol = sameSymbol (Proxy @x) (Proxy @y)

instance LeftClosed DOT where
  withObExpL @a @b r = withObExp @DOT @a @b r
  curryL @a @b = curryLViaSwap @DOT @a @b
  applyL @a @b = applyLViaSwap @DOT @a @b

instance RightClosed DOT where
  type a ~~> b = ExpHG a b
  withObExp @a @b r = withOb2 @DOT @a @b r
  curry @a @b = curryHG @a @b
  apply @b @c = applyHG @b @c

instance Dialogue DOT where
  type Dual a = a
  applyDual @x = cap @x
  withObDual r = r
  dual = dualHG
  linDist @a @b @c = linDistHG @a @b @c
  linDistInv @a @b @c = linDistInvHG @a @b @c
  doubleNegInv = id

instance StarAutonomous DOT where
  dualInv = dualHG
  doubleNeg = id

instance IsoMix DOT where
  dualUnit = id
  dualUnitInv = id
  dualityCounit @a = cap @a

instance CompactClosed DOT where
  distribDual @a @b = withOb2 @DOT @a @b id
  dualityUnit @a = cup @a
instance Costrong Tensor Dot where
  coact @(D as) @(D xs) @(D ys) (Dot f) = Dot \n ->
    case f n of
      (n', DotData is os es ns) ->
        let
          inps = fmap fromI is
          outs = fmap fromO os
          (ais, xs) = split @as @xs inps
          (aos, ys) = split @as @ys outs
          fromI = either (eitherF @as @ys (ais !) Left) Right
          fromO = either (eitherF @as @xs (aos !) Left) Right
        in
          ( n'
          , DotData
              { inputs = xs
              , outputs = ys
              , edges =
                  es
                    ++ foldMap (\case (Right n1, nm, Right n2) -> [feedback n1 nm n2]; _ -> []) (zipV3 aos (names @as) ais)
              , nodes = ns
              }
          )

instance Costrong Rev.RightTensor Dot where
  coact @(Rev.R u) = trace @Dot @u

instance TracedMonoidal DOT

-- | A fed-back wire. One that returns to the node it leaves is attached at corners of its ports, so
-- that Graphviz draws the loop beside the node and not across it; one between two nodes attaches
-- as any other wire does.
feedback :: Port -> String -> Port -> (Port, String, Port)
feedback from nm to
  | nodeOf from == nodeOf to = (bend ":sw" from, nm, bend ":nw" to)
  | otherwise = (from, nm, to)

-- | A port with the side it is drawn at replaced by the given corner.
bend :: String -> Port -> Port
bend corner p = case break (== ':') (reverse p) of
  (side, ':' : rest) | reverse side `elem` (["n", "ne", "e", "se", "s", "sw", "w", "nw", "c"] :: [String]) -> reverse rest ++ corner
  _ -> p ++ corner

swap2 :: (Ob a, Ob b) => Dot (D [a, b]) (D [b, a])
swap2 @a @b = swap @_ @(D '[a]) @(D '[b])

-- | A crossing drawn through an invisible node, which pins the crossing point. A plain 'swap'
-- also renders as a crossing, since 'run' fixes the order of the boundary wires and 'node' the
-- order of its ports, but Graphviz is then free to place it.
swapNode :: (Ob a, Ob b) => Dot (D [a, b]) (D [b, a])
swapNode @a @b =
  node' @[a, b] @[b, a]
    Crossing
    (Vec [":nw", ":ne"])
    (Vec [":sw", ":se"])
    "shape=point; style=invis; height=0; width=0"

node' :: (IsList as, IsList bs) => NodeKind -> Vec as String -> Vec bs String -> String -> Dot (D as) (D bs)
node' @as @bs k as bs s = Dot \n ->
  ( n + 1
  , DotData
      { inputs = fmap (\i -> Right (show n ++ (as ! i))) (ixs @as)
      , outputs = fmap (\i -> Right (show n ++ (bs ! i))) (ixs @bs)
      , edges = []
      , nodes = [(k, s)]
      }
  )

-- | A node with the given name, with a port for each input along the top and each output along
-- the bottom, in order, so that Graphviz draws the wires into it in order.
node :: forall as bs. (IsList as, IsList bs) => String -> Dot (D as) (D bs)
node s =
  node'
    Box
    (fmap (\(Fin i) -> ":i" ++ show i ++ ":n") (ixs @as))
    (fmap (\(Fin j) -> ":o" ++ show j ++ ":s") (ixs @bs))
    (portedLabel (len @as) (len @bs) s)

-- | An HTML-like label drawing the node as a rounded box: the name in the middle, with a row of
-- empty cells along the top edge for the inputs and along the bottom edge for the outputs, named
-- by the ports 'node' attaches the wires to. The wires end at the box's edge.
portedLabel :: Int -> Int -> String -> String
portedLabel ins outs s =
  "shape=plain; label=<<table border=\"1\" style=\"rounded\" cellborder=\"0\" cellspacing=\"0\" cellpadding=\"0\">"
    ++ "<tr><td>"
    ++ ports "i" ins
    ++ "</td></tr><tr><td cellpadding=\"2\">"
    ++ htmlEscape s
    ++ "</td></tr><tr><td>"
    ++ ports "o" outs
    ++ "</td></tr></table>>"
  where
    ports :: String -> Int -> String
    ports port n =
      "<table border=\"0\" cellborder=\"0\" cellspacing=\"0\" cellpadding=\"0\"><tr>"
        ++ "<td width=\"6\" height=\"6\"></td>"
        ++ List.intercalate
          "<td width=\"4\"></td>"
          ["<td port=\"" ++ port ++ show i ++ "\" width=\"10\"></td>" | i <- [0 .. n - 1 :: Int]]
        ++ "<td width=\"6\"></td></tr></table>"

-- | The nodes in the order they are reached from the inputs, going along the wires, followed by
-- any that no input reaches.
nodeOrder :: [Either x Port] -> [(Port, String, Port)] -> Int -> [Int]
nodeOrder ins es count = reached ++ [n | n <- [0 .. count - 1], n `notElem` reached]
  where
    reached = go [] [nodeOf p | Right p <- ins]
    go seen [] = reverse seen
    go seen (n : queue)
      | n `elem` seen = go seen queue
      | otherwise = go (n : seen) (queue ++ [nodeOf q | (p, _, q) <- es, nodeOf p == n])

-- | The node a port belongs to.
nodeOf :: Port -> Int
nodeOf = List.foldl' (\n c -> n * 10 + digitToInt c) 0 . takeWhile isDigit

-- | A port without its node and without the side it is drawn at (@3:o0:s@ is @:o0@); a port that
-- is only a side keeps it (@3:nw@ is @:nw@).
portOf :: Port -> String
portOf p = case break (== ':') (drop 1 (dropWhile isDigit p)) of
  (name, ':' : _) -> ':' : name
  _ -> dropWhile isDigit p

htmlEscape :: String -> String
htmlEscape = foldMap (\case '<' -> "&lt;"; '>' -> "&gt;"; '&' -> "&amp;"; c -> [c])

line :: (Ob a) => Dot (D '[a]) (D '[a])
line = id

getData :: Dot (D as) (D bs) -> DotData as bs
getData (Dot f) = snd (f 0)

run :: Dot (D as) (D bs) -> String
run @as @bs d@Dot{} =
  header
    ++ statements d
    -- the inputs at the top and the outputs at the bottom
    ++ onRank "source" "i" (len @as)
    ++ onRank "sink" "o" (len @bs)
    ++ "\n}\n"

-- | A boundary node on the given rank, when its boundary has any wires.
onRank :: String -> String -> Int -> String
onRank rank n wires = if wires == 0 then "" else "\n  { rank=" ++ rank ++ "; " ++ n ++ "; }"

-- | The start of a Graphviz graph, with the fonts and wire style of every diagram.
header :: String
header =
  "digraph G { ranksep=0.3; node [fontname=\"Times-Italic\"; shape=circle; margin=0]; edge [fontname=\"Times-Italic\"; dir=none];"

-- | The statements drawing a diagram. Each boundary is one node, @i@ or @o@, with a port per
-- wire, so that Graphviz keeps the wires in order, and is left out when it has no wires.
statements :: Dot (D as) (D bs) -> String
statements @as @bs (Dot f) =
  let (_, DotData is os es ns) = f 0
      ins = unVec (names @as)
      outs = unVec (names @bs)
  in boundary "i" ins
       ++ boundary "o" outs
       -- node configuration, in the order the nodes are reached from the inputs: Graphviz breaks
       -- the cycles of a trace by searching in the order nodes are listed, so this makes the wires
       -- run forward from the first input
       ++ foldMap (\i -> "\n  " ++ show i ++ " [" ++ snd (ns !! i) ++ "];") (nodeOrder (unVec is) es (length ns))
       -- edges from inputs
       ++ foldMap
         (\(i, n) -> "\n  i:p" ++ show i ++ ":s -> " ++ either (\j -> "o:p" ++ show j ++ ":n") id n ++ ";")
         (ixed is)
       -- edges from outputs
       ++ foldMap (\(i, n) -> either (const "") (\n' -> "\n  " ++ n' ++ " -> o:p" ++ show i ++ ":n;") n) (ixed os)
       -- internal edges
       ++ foldMap (\(i, s, j) -> "\n  " ++ i ++ " -> " ++ j ++ " [label=\"" ++ s ++ "\"];") es
  where
    boundary name ws
      | null ws = ""
      | otherwise =
          "\n  "
            ++ name
            ++ " [shape=plain; label=<<table border=\"0\" cellborder=\"0\" cellspacing=\"8\" cellpadding=\"0\"><tr>"
            ++ foldMap (\(i, n) -> "<td port=\"p" ++ show i ++ "\" width=\"24\">" ++ htmlEscape n ++ "</td>") (zip [0 :: Int ..] ws)
            ++ "</tr></table>>];"

unitAdj :: (Ob l, Ob r) => Dot (D '[]) (D '[l, r])
unitAdj = node' Box (Vec []) (Vec [":sw", ":se"]) "label=η"

counitAdj :: (Ob l, Ob r) => Dot (D '[r, l]) (D '[])
counitAdj = node' Box (Vec [":nw", ":ne"]) (Vec []) "label=ϵ"
