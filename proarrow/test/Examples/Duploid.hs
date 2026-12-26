-- | Experiments for the free pre-duploid. The 'Duploid' examples
-- use the existing adjunction model, independently of the tree rewrite.
module Examples.Duploid (test) where

import Data.Proxy (Proxy (..))
import Data.Set qualified as Set
import Examples.Duploid.AdditiveCuts qualified as AdditiveCuts
import Examples.Duploid.AdditiveIsoMix qualified as AdditiveIsoMix
import Examples.Duploid.Additives qualified as Additives
import Examples.Duploid.Adjunction
import Examples.Duploid.Binding qualified as L
import Examples.Duploid.Chirality qualified as Chirality
import Examples.Duploid.Comparison qualified as Comparison
import Examples.Duploid.Contexts qualified as Contexts
import Examples.Duploid.Dialogue qualified as Dialogue
import Examples.Duploid.Direct qualified as Direct
import Examples.Duploid.DuoidalCuts qualified as DuoidalCuts
import Examples.Duploid.Fin qualified as Fin
import Examples.Duploid.Games qualified as Games
import Examples.Duploid.Generated qualified as Generated
import Examples.Duploid.IsoMix qualified as IsoMix
import Examples.Duploid.IsoMixNets qualified as IsoMixNets
import Examples.Duploid.Jermaine qualified as Jermaine
import Examples.Duploid.Mixed qualified as Mixed
import Examples.Duploid.Multiplicative qualified as Multi
import Examples.Duploid.Negation qualified as Neg
import Examples.Duploid.Norm qualified as Norm
import Examples.Duploid.Polarised qualified as Polar
import Examples.Duploid.PolarisedNorm qualified as PolarisedNorm
import Examples.Duploid.Pole qualified as Pole
import Examples.Duploid.RowLaws qualified as RowLaws
import Examples.Duploid.Transform qualified as Transform
import Examples.Duploid.TypedMix qualified as TypedMix
import Examples.Duploid.ZeroMix qualified as ZeroMix
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude

import Proarrow.Category.Instance.Duploid
  ( DUPLOID (..)
  , Dn
  , Duploid (..)
  , SDuploidObj (..)
  , Up
  , down
  , undown
  , unup
  , up
  , (•)
  , (◦)
  )
import Proarrow.Core (Profunctor (lmap, rmap))
import Proarrow.Core qualified as C
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Testing (check, expect)

-- The adjunction (Bool, -) ⊣ (Bool -> -). A positive cut passes the
-- updated bit along. A negative cut hands a function to the consumer.
type D = DUPLOID (Costar ((,) Bool))
type V = P () :: D
type C = N Bool :: D

flipBit :: Duploid V V
flipBit = Duploid (Costar \(s, ()) -> (not s, ()))

readBit :: Duploid V C
readBit = Duploid (Costar fst)

atFalse :: Duploid C C
atFalse = Duploid (Costar \(_, k) -> k False)

run :: Duploid V C -> [Bool]
run (Duploid (Costar f)) = [f (s, ()) | s <- [False, True]]

-- Fix a composable word of generators. A leaf stands for the generator
-- at that position. Rotations preserve the word, so the labels and outer
-- endpoints are immaterial to this check. Write paths in execution order.
data Polarity = Positive | Negative deriving (Eq, Ord, Show)
data Tree = Leaf | Cut Polarity Tree Tree deriving (Eq, Ord, Show)

allowed :: Polarity -> Polarity -> Bool
allowed Positive Negative = False
allowed _ _ = True

-- Join two normal forms, pushing the right argument down the right spine
-- while the exposed cut can be reassociated.
join :: Polarity -> Tree -> Tree -> Tree
join q (Cut p a b) c | allowed p q = Cut p a (join q b c)
join q left right = Cut q left right

normal :: Tree -> Tree
normal Leaf = Leaf
normal (Cut p l r) = join p (normal l) (normal r)

-- All individual forward steps, including steps in either subtree.
steps :: Tree -> [Tree]
steps Leaf = []
steps (Cut q l r) =
  [Cut p a (Cut q b r) | Cut p a b <- [l], allowed p q]
    ++ [Cut q l' r | l' <- steps l]
    ++ [Cut q l r' | r' <- steps r]

trees :: Int -> [Tree]
trees 1 = [Leaf]
trees n = [Cut p l r | i <- [1 .. n - 1], l <- trees i, r <- trees (n - i), p <- [Negative, Positive]]

-- One generator for each pair of atomic polarities. The labels determine their
-- endpoints, so the first-order observation loses no type information.
data Bits
type B = BaseP () :: POS Bits
type R = BaseN Bool :: NEG Bits
type Syntax = DUPLOID (Command Bits)
type BV = P B :: Syntax
type BC = N R :: Syntax
type Suspended = Up BV
type Thunked = Dn BC

data instance Edge Bits a b where
  Flip :: Edge Bits BV BV
  ReadBit :: Edge Bits BV BC
  AtFalse :: Edge Bits BC BC
  Save :: Edge Bits BC BV
  -- Same command type as Flip, but a different target in the graph.
  Pause :: Edge Bits BV Suspended

type instance Polar.Letter BV = "positive"
type instance Polar.Letter BC = "negative"

edgeTarget :: Edge Bits x y -> Polar.Object y
edgeTarget Flip = Polar.AtomP
edgeTarget ReadBit = Polar.AtomN
edgeTarget AtFalse = Polar.AtomN
edgeTarget Save = Polar.AtomP
edgeTarget Pause = Polar.Returned Polar.AtomP

data Label = F | Read | Reset | Store | PauseLabel deriving (Eq, Ord, Show)

name :: Op Bits a b -> Label
name (FromEdge Flip) = F
name (FromEdge ReadBit) = Read
name (FromEdge AtFalse) = Reset
name (FromEdge Save) = Store
name (FromEdge Pause) = PauseLabel

type Bit = Costar ((,) Bool)

meaning :: Op Bits x y -> Bit (InterpretP Bit x) (InterpretN Bit y)
meaning (FromEdge Flip) = case flipBit of Duploid f -> f
meaning (FromEdge ReadBit) = case readBit of Duploid f -> f
meaning (FromEdge AtFalse) = case atFalse of Duploid f -> f
meaning (FromEdge Pause) = Costar id
meaning (FromEdge Save) = Costar \(s, k) -> (k s, ())

view :: Duploid (a :: Syntax) b -> Shape Label
view (Duploid c) = observe name c

-- Evaluate each tree directly in the bit model and via the candidate
-- adjunction. The indices keep the two interpretations in lockstep.
data End (x :: Syntax) (y :: D) where
  Val :: End BV V
  Comp :: End BC C

data Both (a :: Syntax) (b :: Syntax) (x :: D) (y :: D)
  = Both (Duploid a b) (Duploid x y)

evaluate :: End a x -> End b y -> Tree -> Both a b x y
evaluate Val Val Leaf = Both (Duploid (generator Flip)) flipBit
evaluate Val Comp Leaf = Both (Duploid (generator ReadBit)) readBit
evaluate Comp Comp Leaf = Both (Duploid (generator AtFalse)) atFalse
evaluate Comp Val Leaf = Both (Duploid (generator Save)) (Duploid (meaning (FromEdge Save)))
evaluate a b (Cut Positive l r) = case (evaluate a Val l, evaluate Val b r) of
  (Both f x, Both g y) -> Both (g • f) (y • x)
evaluate a b (Cut Negative l r) = case (evaluate a Comp l, evaluate Comp b r) of
  (Both f x, Both g y) -> Both (g ◦ f) (y ◦ x)

-- Without shifts the command tree has only generator heads. The left
-- subtree enters through a negative cut and the right through a positive
-- cut. Either association gives the same answer when both are present.
readTree :: Shape Label -> Maybe Tree
readTree (Node l _ r) = do
  before <- traverse readTree l
  after <- traverse readTree r
  let here = maybe Leaf (\t -> Cut Negative t Leaf) before
  pure (maybe here (Cut Positive here) after)
readTree _ = Nothing

-- Compare equivalence classes in both directions. Equal cardinalities
-- of the relation and each projection rule out both splits and mergers.
sameClasses :: End a x -> End b y -> [Tree] -> Bool
sameClasses a b ts =
  let pairs = Set.fromList [(normal t, view f) | t <- ts, Both f _ <- [evaluate a b t]]
      count = Set.size pairs
  in count == Set.size (Set.map fst pairs)
       && count == Set.size (Set.map snd pairs)
       && all (\(n, c) -> fmap normal (readTree c) == Just n) pairs

commutes :: Tree -> Bool
commutes t = case evaluate Val Comp t of
  Both (Duploid f) g -> run (Duploid (interpret @Bit meaning f)) == run g

shiftLaws :: Tree -> Bool
shiftLaws t = case (evaluate Val Val t, evaluate Comp Comp t) of
  (Both f _, Both g _) ->
    let boxed = down @Suspended ◦ (up @BV • f)
        stacked = (g ◦ undown @BC) • unup @Thunked
    in view (unup @BV ◦ (up @BV • f)) == view f
         && view ((g ◦ undown @BC) • down @BC) == view g
         && view ((up @BV • unup @BV) ◦ (up @BV • f)) == view (up @BV • f)
         && view ((g ◦ undown @BC) • (down @BC ◦ undown @BC)) == view (g ◦ undown @BC)
         && view (unup @(Dn (Up BV)) ◦ (up @(Dn (Up BV)) • boxed)) == view boxed
         && view ((stacked ◦ undown @(Up (Dn BC))) • down @(Up (Dn BC))) == view stacked

-- Exercise both universal heads with nonidentity actions, including
-- arrows whose endpoints are already shifted.
actionLaws :: Tree -> Bool
actionLaws t = case (evaluate Val Comp t, evaluate Comp Val t) of
  (Both (Duploid c) _, Both (Duploid d) _) ->
    let v = index c
        k = coindex c
        a = lmap v (corepUniv @(Command Bits) @(Thunk R))
        b = rmap k (repUniv @(Command Bits) @(Return B))
        same :: Command Bits i j -> Command Bits i j -> Bool
        same x y = observe name x == observe name y
    in same (rmap (coindex d) a) (lmap v d)
         && same (lmap (index d) b) (rmap k d)
         && same (lmap v (rmap k d)) (rmap k (lmap v d))
         && same (tabulate (index a)) a
         && same (cotabulate (coindex b)) b

-- Generate raw cuts independently of the command constructors. The
-- six vertices include one and two shifts on each atomic object.
data Vertex (a :: Syntax) where
  V0 :: Vertex BV
  N0 :: Vertex BC
  V1 :: Vertex Suspended
  N1 :: Vertex Thunked
  V2 :: Vertex (Dn Suspended)
  N2 :: Vertex (Up Thunked)

object :: Vertex a -> Polar.Object a
object V0 = Polar.AtomP
object N0 = Polar.AtomN
object V1 = Polar.Returned (object V0)
object N1 = Polar.Thunked (object N0)
object V2 = Polar.Thunked (object V1)
object N2 = Polar.Returned (object N1)

data Path (a :: Syntax) where
  To :: Vertex b -> Term Bits a b -> Path a

paths :: Vertex a -> Int -> [Path a]
paths V0 1 = [To V0 Identity, To V0 (Generator Flip), To N0 (Generator ReadBit), To V1 Delay, To V1 (Generator Pause)]
paths N0 1 = [To N0 Identity, To N0 (Generator AtFalse), To V0 (Generator Save), To N1 Wrap]
paths V1 1 = [To V1 Identity, To V0 Force, To V2 Wrap]
paths N1 1 = [To N1 Identity, To N0 Unwrap, To N2 Delay]
paths V2 1 = [To V2 Identity, To V1 Unwrap]
paths N2 1 = [To N2 Identity, To N1 Force]
paths start n =
  [ To end (cut mid f g)
  | i <- [1 .. n - 1]
  , To mid f <- paths start i
  , To end g <- paths mid (n - i)
  ]
  where
    cut :: Vertex b -> Term Bits x b -> Term Bits b y -> Term Bits x y
    cut V0 = ThenP
    cut N0 = ThenN
    cut V1 = ThenN
    cut N1 = ThenP
    cut V2 = ThenP
    cut N2 = ThenN

roundTrips :: Vertex a -> Bool
roundTrips start = all agrees (concatMap (paths start) [1 .. 5])
  where
    agrees (To _ term) = case L.bindTerm term of
      L.Single g -> let f = compile term in view (compile (reify f)) == view f && view g == view f
      _ -> False

focusedAgrees :: Vertex a -> Bool
focusedAgrees start = all agrees (concatMap (paths start) [1 .. 5])
  where
    agrees (To _ term) = (Polar.translate name term >>= Polar.readCommand) == Just (view (compile term))

openAgrees :: Vertex a -> Term Bits a b -> Bool
openAgrees start term =
  Polar.observeOpen (Polar.compileOpen edgeTarget name (object start) term) == Just (view (compile term))

-- In GHCi, openThrough 5 checks all 47,440 paths in the longer run.
openThrough :: Int -> Bool
openThrough limit = from V0 && from N0 && from V1 && from N1 && from V2 && from N2
  where
    from :: Vertex a -> Bool
    from start = and [openAgrees start term | n <- [1 .. limit], To _ term <- paths start n]

-- Enumerate the target hom-sets, including lists of slots which do
-- not form a composable path in their displayed order.
data Endpoint where
  Endpoint :: Vertex a -> Endpoint

imageCases :: [Maybe [Int]]
imageCases =
  [ result
  | Endpoint a <- endpoints
  , Endpoint b <- endpoints
  , es <- [] : [[e] | e <- edges] ++ [[e, f] | e <- edges, f <- edges]
  , result <- Polar.imageChecks edgeTarget name (object a) (object b) es
  ]
  where
    endpoints = [Endpoint V0, Endpoint N0, Endpoint V1, Endpoint N1, Endpoint V2, Endpoint N2]
    edges =
      [ Polar.SomeEdge (object V0) Flip (object V0)
      , Polar.SomeEdge (object V0) ReadBit (object N0)
      , Polar.SomeEdge (object N0) AtFalse (object N0)
      , Polar.SomeEdge (object N0) Save (object V0)
      , Polar.SomeEdge (object V0) Pause (object V1)
      ]

data instance L.Ports Bits xs ys where
  Send :: L.Ports Bits '[BV] '[BV, BC]
  Receive :: L.Ports Bits '[BC, BV] '[BC]

negativeLink :: L.Open Bits '[BV, BV] '[BV, BC]
negativeLink = L.cut (L.Mu (L.There L.Here) (L.Primitive Send)) (L.MuTilde L.Here (L.Primitive Receive))

positiveLink :: L.Open Bits '[BV, BC] '[BC, BC]
positiveLink = L.cut (L.Mu L.Here (L.Primitive Send)) (L.MuTilde (L.There L.Here) (L.Primitive Receive))

link :: L.Open Bits xs ys -> Maybe (Polarity, Int, Int)
link (L.Residual side (L.Mu i _) (L.MuTilde j _)) = Just (polarity side, position i, position j)
  where
    polarity :: SDuploidObj a -> Polarity
    polarity SP = Positive
    polarity SN = Negative
    position :: L.Pick a ts rest -> Int
    position L.Here = 0
    position (L.There k) = 1 + position k
link _ = Nothing

test :: TestTree
test =
  testGroup
    "Duploid"
    [ Additives.test
    , AdditiveCuts.test
    , AdditiveIsoMix.test
    , ZeroMix.test
    , TypedMix.test
    , Norm.test
    , PolarisedNorm.test
    , Jermaine.test
    , Contexts.test
    , Direct.test
    , DuoidalCuts.test
    , Fin.test
    , Transform.test
    , RowLaws.test
    , IsoMix.test
    , IsoMixNets.test
    , Generated.test
    , Games.test
    , testProperty "double negation comparisons" $ do
        let both f = all f [Neg.Expression, Neg.Pattern]
        check "positive β" (both (Neg.identity . Neg.section @Neg.Positive))
        check "negative β" (both (Neg.identity . Neg.section @Neg.Negative))
        check
          "expression first"
          (Neg.nested (Neg.retraction @Neg.Positive Neg.Expression) && Neg.nested (Neg.retraction @Neg.Negative Neg.Expression))
        check "two η contractions" (Neg.etaProof (Neg.expanded @Neg.Positive) && Neg.etaProof (Neg.expanded @Neg.Negative))
        check
          "pattern first"
          (Neg.suspended (Neg.retraction @Neg.Positive Neg.Pattern) && Neg.suspended (Neg.retraction @Neg.Negative Neg.Pattern))
        let projected = Neg.Intro (Neg.Intro (Neg.project (Neg.project Neg.Var)))
        check "expression η" (Neg.etaEProof @Neg.Positive projected && Neg.etaEProof @Neg.Negative projected)
    , testProperty "negation on pure substitutions" $ do
        check "positive" (Neg.laws (Proxy @Neg.Positive))
        check "negative" (Neg.laws (Proxy @Neg.Negative))
    , testProperty "evaluation at the tensor unit" $ do
        check "twisted representation is invertible" Comparison.representation
        check "the unit law rejects the twist" Comparison.rejectsTwist
        check "the rejected twist is observable on commands" Comparison.distinct
        check "ordinary monoid preserves both arrows" Comparison.canonical
    , testProperty "turn is derived from dialogue chirality" $ do
        check "both strengths agree with moving ports" Chirality.poleStrengths
        check "transpose on Boolean pairings" Chirality.pairings
        check "moving a single port agrees with linDist" Chirality.ports
        check "converse on finite relations" Chirality.relations
        check "port movement without either shift" Chirality.unshifted
        check "turn and application preserve the two readers" Chirality.readers
        check "duploid negation and negative abstraction" Chirality.duploid
        check "duploid tensor sequences the left computation first" Chirality.tensorOrder
        check "bind and supply par covalues and bottom" Chirality.outputs
        check "eta for effectful computations" Chirality.muEta
    , testProperty "duploid negation and closed structure" $ check "effectful currying and duality" Chirality.star
    , testProperty "tensorial pole agrees with CPS Bool" $ do
        check "representations and transpose" Pole.representations
        check "dual and double negation" Pole.negations
        check "both directions of linear distribution" Pole.distribution
        check "recover the pole at Dual Unit" Pole.canonical
    , testProperty "tensor and par" $ do
        check "command currification determines both effectful actions" Multi.effectfulActions
        check "moving the factors forces the tensor comparison" Multi.tensorComparison
        check "shift pairings force the duality comparison in all 576 coordinates" Multi.shiftComparisons
        check "both polarities with four spectator ports" Multi.cuts
        check "moving a tensor agrees with moving its factors" Multi.coherent
        check "moving the unit agrees with the unitors" Multi.unit
        check "a natural bijection can fail coherence" Multi.counterexample
    , testProperty "negation reverses mixed cuts" $ do
        check "open substitution with both spectator ports" Mixed.checks
        check "all eight polarity triples" Dialogue.reverseCuts
        check "negation exchanges both shift maps" Dialogue.reverseShift
    , testProperty "Boolean thunkability and linearity" $ do
        check "invertibility alone is insufficient" Dialogue.counterexample
        check "exactly the pure maps reassociate" Dialogue.classification
    , testProperty "dialogue pairing" $ do
        check "all four System L binders preserve a bit" Dialogue.relayChecks
        check "indexed and polarised binds preserve the captured input" Dialogue.indexedBind
        check "indexing the pole preserves external effects" Dialogue.loggedIndex
        check "both transposes" Dialogue.roundTrips
        check "double shift admits extra computations" Dialogue.separate
        check "mixed cuts retain evaluation order" Dialogue.order
    , testProperty "linear binders select one port on each side" $ do
        check "second output" (link negativeLink == Just (Negative, 1, 0))
        check "second input" (link positiveLink == Just (Positive, 0, 1))
    , testProperty "positive then negative preserves a choice" $ do
        let f = Generator Flip
            g = Generator ReadBit
            k = Generator AtFalse
        case (Polar.translate name (ThenP f (ThenN g k)), Polar.translate name (ThenN (ThenP f g) k)) of
          (Just lhs, Just rhs) -> check "both open FREE interpretations preserve the two orders" (Polar.mixed F Read Reset lhs rhs)
          _ -> check "translate mixed cuts" False
        check "read after resetting" (run ((atFalse ◦ readBit) • flipBit) == [False, False])
        check "flip after resetting" (run (atFalse ◦ (readBit • flipBit)) == [True, True])
    , testProperty "negative then positive reassociates" $ do
        let save = Duploid (Costar \(s, k) -> (k s, ())) :: Duploid C V
        check "mixed associativity" (run ((readBit • save) ◦ readBit) == run (readBit • (save ◦ readBit)))
    , testProperty "shifts cancel across the positive-negative boundary" $ do
        let delayed = unup @V ◦ (up @V • flipBit)
            wrapped = (atFalse ◦ undown @C) • down @C
        check "force after delay" (run (readBit • delayed) == [True, False])
        check "unwrap after wrap" (run (wrapped ◦ readBit) == [False, False])
    , testProperty "every rotation through seven generators preserves normal form" $ do
        let agrees t = null (steps (normal t)) && all (\u -> normal t == normal u) (steps t)
        check "normal and invariant" (all agrees (concatMap trees [1 .. 7]))
    , testProperty "adjunction and cut trees give the same partition through seven generators" $ do
        let agrees n =
              let ts = trees n
              in sameClasses Val Val ts
                   && sameClasses Val Comp ts
                   && sameClasses Comp Val ts
                   && sameClasses Comp Comp ts
        check "same classes at every endpoint" (all agrees [1 .. 7])
    , testProperty "interpretation commutes with cuts through seven generators" $
        check "both initial bits" (all commutes (concatMap trees [1 .. 7]))
    , testProperty "both actions commute and consume transposes" $
        check "universal heads and generator heads" (all actionLaws (concatMap trees [1 .. 6]))
    , testProperty "reassociation can separate inverse shifts" $ do
        let f = Duploid (generator Flip) :: Duploid BV BV
            g = Duploid (generator AtFalse) :: Duploid BC BC
        check "force inside the continuation" (view ((f • unup @BV) ◦ up @BV) == view f)
        check "wrap inside the producer" (view (undown @BC • (down @BC ◦ g)) == view g)
    , testProperty "binding and readback preserve commands with arbitrary cuts through five leaves" $ do
        check "positive atom" (roundTrips V0)
        check "negative atom" (roundTrips N0)
        check "single shifts" (roundTrips V1 && roundTrips N1)
        check "double shifts" (roundTrips V2 && roundTrips N2)
        check
          "distinct edges with the same command type"
          (view (compile (ThenP (Generator Flip) Delay)) /= view (compile (Generator Pause)))
    , testProperty "focused substitution and the free adjunction agree through five leaves" $ do
        check "positive and negative atoms" (focusedAgrees V0 && focusedAgrees N0)
        check "single shifts" (focusedAgrees V1 && focusedAgrees N1)
        check "double shifts" (focusedAgrees V2 && focusedAgrees N2)
    , testProperty "open FREE and the free adjunction agree through four leaves" $
        check "all six starting vertices" (openThrough 4)
    , testProperty "every open command reads back after ordering its slots" $ do
        let counts = [(perm, length (filter (== Just perm) imageCases)) | perm <- [[], [0], [0, 1], [1, 0]]]
        expect "number of target terms" 592 (length imageCases)
        expect "recompiled with the original occurrence numbers" [22, 72, 249, 249] (map snd counts)
        let backwards = [Polar.SomeEdge (object V0) ReadBit (object N0), Polar.SomeEdge (object V0) Flip (object V0)]
        expect "Flip must precede ReadBit" [Just [1, 0]] (Polar.imageChecks edgeTarget name (object V0) (object N0) backwards)
    , testProperty "exchanging occurrence slots respects their labels" $ do
        check "same and distinct edges at the same command type" (Polar.repeated F PauseLabel)
        let flips = ThenP (Generator Flip) (Generator Flip)
            resets = ThenN (Generator AtFalse) (Generator AtFalse)
        check "repeated operations at both polarities" (openAgrees V0 (ThenP flips (ThenN (Generator ReadBit) resets)))
        check "opposite bracketing" (openAgrees V0 (ThenN (ThenP flips (Generator ReadBit)) resets))
    , testProperty "shifts cancel in generated contexts" $ do
        check "delay after force" (view (up @BV • unup @BV) == view (C.id :: Duploid Suspended Suspended))
        check "wrap after unwrap" (view (down @BC ◦ undown @BC) == view (C.id :: Duploid Thunked Thunked))
        check "both shifts" (all shiftLaws (concatMap trees [1 .. 6]))
    ]
