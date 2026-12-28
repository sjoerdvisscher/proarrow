{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Compile Sequent terms to Lafont's interaction nets through the Int construction.
module Examples.InteractionCombinators (test) where

import Data.Containers.ListUtils (nubOrd)
import Data.List (partition)
import Data.Map.Strict qualified as Map
import Test.Falsify (testFailed)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding ((**), (.))

import Proarrow.Category.Instance.FinHask (unionFind)
import Proarrow.Category.Instance.IntConstruction (INT, IntConstruction (Int), IntMinus, IntPlus)
import Proarrow.Category.Instance.IntConstruction qualified as Int (INT (I))
import Proarrow.Category.Instance.OpenHypergraph qualified as HG
import Proarrow.Category.Monoidal (MonoidalProfunctor ((**)), Unit, swap, type (**))
import Proarrow.Category.Monoidal.Closed (type (~~>))
import Proarrow.Category.Monoidal.Hypergraph (cap)
import Proarrow.Core (CategoryOf (..), Promonad ((.)), obj)
import Proarrow.Monoid (CocommutativeComonoid, Comonoid (..))
import Proarrow.Profunctor.Instance.Identity (Id)
import Proarrow.Testing (check, expect)
import Proarrow.Tools.HypergraphRewrite qualified as R
import Proarrow.Tools.Sequent
  ( KnownObj
  , Next
  , POS
  , SYN (I, (:**), (:->))
  , ToExpr
  , V
  , dup
  , lam
  , runSqt
  , unit
  , (!)
  , (-$)
  , type F
  )
import Proarrow.Tools.Sequent qualified as Sqt (Root, Scoped, liftExpr, (>>), (>>=))

data Agent = Gamma | Delta | Epsilon
  deriving (Eq, Ord, Show)

type Net = HG.OPENHG () Agent

-- Write every agent as a state with the principal port first.
agent :: Agent -> Char -> [Char] -> HG.Box Agent Char
agent label principal auxiliary = HG.Box label [] (principal : auxiliary)

sorts :: Int -> [HG.SomeSort ()]
sorts n = concat (replicate n (HG.sortList @() @HG.W1))

quotient :: [Char] -> [(Char, Char)] -> (Int, Char -> Int)
quotient nodes joins = (length roots, \n -> indices Map.! root n)
  where
    root = unionFind joins
    roots = nubOrd (map root nodes)
    indices = Map.fromList (zip roots [0 ..])

-- Pair off auxiliary ports already linked by a wire. Those wires become
-- internal to the match. The same identifications are made in the replacement.
internalWirings :: [Char] -> [[(Char, Char)]]
internalWirings [] = [[]]
internalWirings (p : rest) =
  internalWirings rest
    ++ [(p, q) : links | q <- rest, links <- internalWirings (filter (/= q) rest)]

interactionRules :: Either String (R.CompiledRules (Int, (Agent, Agent)) () Agent)
interactionRules = do
  rules <-
    sequence
      [ Gamma `meets` Gamma ==> wires [('a', 'd'), ('b', 'c')]
      , Delta `meets` Delta ==> wires [('a', 'c'), ('b', 'd')]
      , Gamma
          `meets` Delta
          ==> agents
            [ agent Delta 'a' ['e', 'f']
            , agent Delta 'b' ['g', 'h']
            , agent Gamma 'c' ['e', 'g']
            , agent Gamma 'd' ['f', 'h']
            ]
      , Gamma `meets` Epsilon ==> erase "ab"
      , Delta `meets` Epsilon ==> erase "ab"
      , Epsilon `meets` Epsilon ==> agents []
      ]
  R.compileRules [((i, pair), rule) | (i, (pair, rule)) <- zip [0 ..] [(p, r) | (p, variants) <- rules, r <- variants]]
  where
    meets left right = ((left, right), [active left "ab", active right "cd"])
    active label aux = agent label 'p' (if label == Epsilon then [] else aux)
    wires joins = (joins, [])
    agents boxes = ([], boxes)
    erase = agents . map (\p -> agent Epsilon p [])

infix 1 ==>

-- Compile the equation for each possible wiring of the auxiliary ports.
(==>)
  :: ((Agent, Agent), [HG.Box Agent Char])
  -> ([(Char, Char)], [HG.Box Agent Char])
  -> Either String ((Agent, Agent), [R.Rule () Agent])
(pair, lhs) ==> (joins, rhs) = (pair,) <$> traverse build (internalWirings auxiliary)
  where
    auxiliary = concatMap (drop 1 . HG.outputs) lhs
    build links =
      let boundary = filter (\p -> all (\(a, b) -> p /= a && p /= b) links) auxiliary
      in HG.reifySorts (sorts (length boundary)) \ @bs -> do
           left <- diagram @bs boundary links lhs
           right <- diagram @bs boundary (links ++ joins) rhs
           left R.==> right
    diagram
      :: forall bs
       . (HG.SortList bs)
      => [Char]
      -> [(Char, Char)]
      -> [HG.Box Agent Char]
      -> Either String ((Unit :: Net) ~> HG.Wires bs)
    diagram boundary links boxes =
      let used = boundary ++ concatMap (\(a, b) -> [a, b]) links ++ concatMap HG.outputs boxes
          (count, renumber) = quotient used links
      in HG.openHypergraph (sorts count) [] (map renumber boundary) (map (fmap renumber) boxes)

type Wire = HG.Wires HG.W1 :: Net

-- Keep the empty wire list explicit here for the instance heads below.
type Value = Int.I Wire (HG.Wires '[]) :: INT Net
type Function = Value ~~> Value
type FunctionSyntax = F Value :-> F Value
type Routing = (HG.Wires HG.W2 :: Net) ~> HG.Wires HG.W2

wire :: Wire ~> Wire
wire = obj

joinWires :: (HG.Wires HG.W2 :: Net) ~> Unit
joinWires = cap @Wire

gamma :: (Unit :: Net) ~> HG.Wires HG.W3
gamma = HG.box Gamma

-- A closed, delta-free function can be packaged behind a single principal
-- wire. Packing redirects the two halves of Int's function onto Gamma's
-- auxiliary ports. Int's composition with the identity lambda joins them.
identityPackage :: Unit ~> Value
identityPackage = pack . runSqt @I @FunctionSyntax (\() -> lam id)
  where
    pack :: Function ~> Value
    pack = Int ((swap @Net @Wire @Wire ** joinWires) . (gamma ** wire))

-- Packaging puts a closed function behind one principal wire, so Sequent can
-- duplicate or erase the whole package with Delta or Epsilon. Each application
-- needs the function's argument and result wires. Opening a copy exposes
-- those wires through a Gamma whose principal port meets the package.
--
-- For the identity package, the two Gamma agents connect like this.
--
--        identityPackage                 openPackage
--
--                                         argument
--                                            │
--         ┌──────────── aux             aux ─┘
--         │               \             /
--         │                γ─────p─────γ
--         │               /             \
--         └──────────── aux             aux ─┐
--                                            │
--                                          result
--
-- The Gamma–Gamma rule removes both agents. The loop joins the remaining wires.
--
--                  argument ─────────── result
openPackage :: Value ~> Function
openPackage = Int $
  runSqt @(F Wire :** F Wire) @(F Wire) \(package, argument) -> Sqt.do
    ((principal, result), input) <- Sqt.liftExpr @(F Wire :** F Wire :** F Wire) @I gamma ()
    joinWires -$ (package, principal)
    joinWires -$ (argument, input)
    result

-- Sequent requests concrete agents on package wires. The example checks their
-- behaviour after interaction with a closed package. Raw graphs distinguish
-- different fan-out trees and the order of a Delta's auxiliary ports.
instance Comonoid Value where
  comult = Int ((joinWires ** wire ** wire) . (wire ** HG.box @Agent @'[] @HG.W3 Delta))
  counit = Int (joinWires . (wire ** HG.box @Agent @'[] @HG.W1 Epsilon))

instance CocommutativeComonoid Value

-- Compile a term in Int and expose its positive and negative wires as graph ports.
toNet
  :: forall (a :: POS (INT Net)) (b :: POS (INT Net)) t cont h
   . (KnownObj a, Sqt.Root a t h cont, ToExpr cont () (Next 0 t) h b)
  => (forall sc. Sqt.Scoped sc t -> Sqt.Scoped sc cont)
  -> (IntPlus (V a) ** IntMinus (V b)) ~> (IntMinus (V a) ** IntPlus (V b))
toNet term = case runSqt @a @b @t @h @cont (\ @sc -> term @sc) of
  Int graph -> graph

duplicateNet :: Routing
duplicateNet = toNet @(F Value :** F Value) @(F Value :** F Value) \(x, y) -> Sqt.do
  f <- identityPackage -$ unit
  ((openPackage -$ f) ! x, (openPackage -$ f) ! y)

tripleNet :: (HG.Wires HG.W3 :: Net) ~> HG.Wires HG.W3
tripleNet = toNet @((F Value :** F Value) :** F Value) @((F Value :** F Value) :** F Value) \((x, y), z) -> Sqt.do
  f <- identityPackage -$ unit
  ((openPackage -$ f) ! x, (openPackage -$ f) ! y, (openPackage -$ f) ! z)

copyDiscardNet :: Wire ~> Wire
copyDiscardNet = toNet @(F Value) @(F Value) \x -> Sqt.do
  f <- identityPackage -$ unit
  (keep, _) <- dup f
  (openPackage -$ keep) ! x

discardNet :: (Unit :: Net) ~> Unit
discardNet = toNet @I @I \() -> Sqt.do
  identityPackage -$ unit
  ()

captureRouting :: Routing
captureRouting = toNet @(F Value :** F Function) @(F Value) \(x, g) ->
  lam (! x) ! g

composeRouting :: (HG.Wires HG.W3 :: Net) ~> HG.Wires HG.W3
composeRouting = toNet @(FunctionSyntax :** FunctionSyntax) @FunctionSyntax \(f, g) ->
  lam (\x -> f ! (g ! x))

type ClosureSyntax = FunctionSyntax :-> F Value
type Closure = V @Id ClosureSyntax

-- The root principal is the package wire. The three leaves carry the
-- callback's argument, the closure's result, and the callback's reply.
-- Reversing each Gamma's auxiliaries in the opener pairs corresponding leaves.
packageTree :: ((Unit :: Net) ~> HG.Wires HG.W3) -> (Unit :: Net) ~> HG.Wires HG.W4
packageTree constructor = (wire ** wire ** joinWires ** wire ** wire) . (constructor ** constructor)

capturePackage :: Value ~> Value
capturePackage = packCapture . runSqt @(F Value) @ClosureSyntax (\x -> lam (! x))

packCapture :: Closure ~> Value
packCapture = Int $
  runSqt @(F Wire :** F Wire) @(F Wire :** F Wire) \(argument, result) -> Sqt.do
    (principal, argumentPort, resultPort, reply) <-
      Sqt.liftExpr @(F Wire :** F Wire :** F Wire :** F Wire) @I (packageTree gamma) ()
    joinWires -$ (argument, argumentPort)
    joinWires -$ (result, resultPort)
    (reply, principal)

openCapture :: Value ~> Closure
openCapture = Int $
  runSqt @(F Wire :** F Wire) @(F Wire :** F Wire) \(package, reply) -> Sqt.do
    (principal, argument, result, replyPort) <-
      Sqt.liftExpr @(F Wire :** F Wire :** F Wire :** F Wire) @I (packageTree ((wire ** swap @Net @Wire @Wire) . gamma)) ()
    joinWires -$ (package, principal)
    joinWires -$ (reply, replyPort)
    (argument, result)

-- With the same inputs x, g, and h, the unpackaged version would be:
--
--   k <- lam (\f -> f ! x)
--   (k ! g, k ! h)
--
-- Using k twice requires a CocommutativeComonoid instance for Closure.
-- Packing it as Value gives Sequent the copy operation that emits a Delta.
duplicateCapture :: (HG.Wires HG.W3 :: Net) ~> HG.Wires HG.W4
duplicateCapture = useCaptureTwice capturePackage

-- k = \f -> f (identity x). Opening the identity package leaves a Gamma
-- pair in the body. The inner application depends only on the capture.
sharedApplication :: (HG.Wires HG.W3 :: Net) ~> HG.Wires HG.W4
sharedApplication =
  useCaptureTwice $
    packCapture
      . runSqt @(F Value) @ClosureSyntax (\x -> lam (\f -> f ! (identityFunction ! x)))
  where
    identityFunction = Sqt.liftExpr @(F Function :: POS (INT Net)) openPackage identityPackage

useCaptureTwice :: (Value ~> Value) -> (HG.Wires HG.W3 :: Net) ~> HG.Wires HG.W4
useCaptureTwice package = toNet @((F Value :** FunctionSyntax) :** FunctionSyntax) @(F Value :** F Value) \((x, g), h) -> Sqt.do
  f <- package -$ x
  ((openCapture -$ f) ! g, (openCapture -$ f) ! h)

test :: TestTree
test =
  testGroup
    "Interaction combinators"
    [ testProperty "copy an identity function and apply its two copies" $ do
        rules <- either testFailed pure interactionRules
        let (_, _, _, boxes) = HG.hypergraphParts duplicateNet
        expect "one copy agent and three constructors" ([Delta], replicate 3 Gamma) (partition (== Delta) (map HG.label boxes))
        let result = R.normalise (R.RewriteLimits (Just 8) Nothing) rules duplicateNet
        expect "normal form reached" R.NormalForm (R.normalisationStatus result)
        expect "copy, remove the internal fans, then apply twice" 4 (R.normalisationRewrites result)
        let expected = wire ** wire
        check "the output ports are wired back to their respective inputs" (HG.isomorphic expected (R.normalisedGraph result))
    , testProperty "three uses build a fan-out tree for one package" $ do
        rules <- either testFailed pure interactionRules
        let (_, _, _, boxes) = HG.hypergraphParts tripleNet
        expect
          "two fans and four constructors"
          (replicate 2 Delta, replicate 4 Gamma)
          (partition (== Delta) (map HG.label boxes))
        let result = R.normalise (R.RewriteLimits (Just 7) Nothing) rules tripleNet
        expect "normal form reached" R.NormalForm (R.normalisationStatus result)
        expect "two copies, two fan annihilations and three applications" 7 (R.normalisationRewrites result)
        check "the three outputs keep their input order" (HG.isomorphic (wire ** wire ** wire) (R.normalisedGraph result))
    , testProperty "copy a package, erase one copy and apply the other" $ do
        rules <- either testFailed pure interactionRules
        let result = R.normalise (R.RewriteLimits (Just 8) Nothing) rules copyDiscardNet
        expect "normal form reached" R.NormalForm (R.normalisationStatus result)
        expect "one copy, one fan annihilation, two erasures and one application" 5 (R.normalisationRewrites result)
        check "the surviving application is the identity wire" (HG.isomorphic wire (R.normalisedGraph result))
    , testProperty "Sequent erases an unused identity package" $ do
        rules <- either testFailed pure interactionRules
        let result = R.normalise (R.RewriteLimits (Just 2) Nothing) rules discardNet
            (nodes, _, _, boxes) = HG.hypergraphParts (R.normalisedGraph result)
        expect "the eraser interacts with the constructor, then the two erasers annihilate" 2 (R.normalisationRewrites result)
        expect "normal form reached" R.NormalForm (R.normalisationStatus result)
        check "no wires or agents remain" (null nodes && null boxes)
    , testProperty "a captured ground wire becomes the function's negative input" $
        check "Int routes the capture to the negative port and the positive port to the result" $
          HG.isomorphic (wire ** wire) captureRouting
    , testProperty "composing two open functions routes arguments and results" $
        let cross = swap @Net @Wire @Wire
            -- Inputs are f+, g+, argument. Outputs are f-, g-, result.
            expected = (wire ** cross) . (cross ** wire)
        in check "g+ feeds f-, the argument feeds g-, and f+ supplies the result" $
             HG.isomorphic expected composeRouting
    , testProperty "duplicating a closure copies the captured value" $ do
        rules <- either testFailed pure interactionRules
        let result = R.normalise (R.RewriteLimits (Just 16) Nothing) rules duplicateCapture
        expect "normal form reached" R.NormalForm (R.normalisationStatus result)
        -- Inputs are x, g+, h+. Outputs are g-, h-, and the two results.
        case comult @Value of
          Int fan ->
            check "only the fan on x remains, and the two results keep their order" $
              HG.isomorphic (fan ** wire ** wire) (R.normalisedGraph result)
    , testProperty "copying a closure before evaluating its body shares the pending application" $ do
        rules <- either testFailed pure interactionRules
        let copy graph = case [next | ((_, (Gamma, Delta)), next) <- R.rewritesCompiled rules graph] of
              [next] -> pure next
              _ -> testFailed "expected exactly one Gamma to meet a Delta"
        reference <- copy duplicateCapture >>= copy
        copied <- copy sharedApplication >>= copy
        check "a single beta interaction gives the copied graph without the pending application" $
          any
            (\((_, pair), next) -> pair == (Gamma, Gamma) && HG.isomorphic reference next)
            (R.rewritesCompiled rules copied)
        let normalise = R.normalise (R.RewriteLimits (Just 16) Nothing) rules
            result = normalise copied
            expected = normalise reference
        expect "one extra interaction after copying" (1 + R.normalisationRewrites expected) (R.normalisationRewrites result)
        expect "normal form reached" R.NormalForm (R.normalisationStatus result)
        check "both callers get the same wiring as the original closure" $
          HG.isomorphic (R.normalisedGraph expected) (R.normalisedGraph result)
    ]
