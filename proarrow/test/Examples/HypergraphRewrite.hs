{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Compile categorical laws to hypergraph rules, discover overlaps, and
-- normalise diagrams built from the same free syntax.
module Examples.HypergraphRewrite (test) where

import Data.Functor.Identity (Identity (..))
import Data.IntMap.Strict qualified as IM
import Data.Kind (Constraint, Type)
import Data.List (isPrefixOf)
import Data.Map.Strict qualified as M
import Data.Maybe (isJust)
import Data.Proxy (Proxy (..))
import Data.Type.Equality ((:~:))
import Data.Typeable (Typeable)
import GHC.TypeLits (SomeSymbol (..), someSymbolVal)
import Test.Falsify (Property, testFailed)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (fst, id, snd, (**), (.))

import Examples.HypergraphRewrite.Absorption (canonicalAbsorptionRulesWith)
import Proarrow.Category.Instance.Free (FREE (..), emb)
import Proarrow.Category.Instance.OpenHypergraph
  ( Box (..)
  , OPENHG
  , Wires
  , box
  , hypergraphParts
  , isomorphic
  )
import Proarrow.Category.Instance.Sub (SUBCAT (..))
import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor ((**))
  , Premonoidal (..)
  , SymMonoidal (..)
  , SymMonoidalStructures
  )
import Proarrow.Category.Monoidal.Closed (ClosedStructures, RightClosed)
import Proarrow.Category.Monoidal.Closed qualified as C
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..), CompactClosedStructures)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Category.Monoidal.Distributive
  ( Distributive (absorbL, absorbR, distL)
  , DistributiveStructures
  , distLInv
  )
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (Any, CAT, CategoryOf (..), Kind, Promonad (..), obj)
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..), Struct (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Object (pattern Objs)
import Proarrow.Profunctor.Instance.Initial (InitialProfunctor)
import Proarrow.Testing (check, expect)
import Proarrow.Tools.CCC qualified as CCC
import Proarrow.Tools.HypergraphRewrite
  ( CompiledRules
  , NormalisationResult (..)
  , NormalisationStatus (..)
  , Parameter (..)
  , Rule
  , compileReducingRules
  , compileRules
  , normalise
  , rewrites
  , rewritesCompiled
  , subgraphRule
  , unlimitedRewrites
  )
import Proarrow.Tools.HypergraphRewrite.Completion
  ( CriticalOverlap (..)
  , SubgraphCompletion (..)
  , SubgraphCompletionOptions (..)
  , SubgraphCompletionStop (..)
  , checkOverlapJoin
  , completeSubgraphs
  , orientSubgraphOverlap
  , subgraphBoundaryOverlaps
  , subgraphLiteralBoundaryOverlaps
  , subgraphNestedCaptureOverlaps
  , subgraphRepeatedCaptureOverlaps
  )
import Proarrow.Tools.HypergraphRewrite.Completion qualified as Completion
  ( compareCaptureToIdentity
  , compareSubgraphSize
  )
import Proarrow.Tools.HypergraphRewrite.Free
  ( FREE_OB
  , FreeWire
  , NamedArrows (..)
  , ObjectVariable
  , StructureBox
  , freeLawRule
  , freeLawRuleWithDirection
  , freeLawRules
  , freeObjectSort
  , freeObjectVariable
  , fromFreeWith
  , specialiseFreeObjectSorts
  , withFreeObjectParameters
  )
import Proarrow.Tools.HypergraphRewrite.Laws (Direction (..), parameterRulesWith, rewritesWithDirection, ruleWith)
import Proarrow.Tools.Laws
  ( Equation
  , Labelled (..)
  , Law (..)
  , LawBody
  , Laws (..)
  , ProEquation (..)
  , withSides
  , (===)
  )
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples (snakeDualT)

-- A discrete base, restricted to the objects with runtime type evidence.
type data TYPES = TY Type
instance CategoryOf TYPES where
  type (~>) = (:~:)
  type Ob a = Any a

type SORT = SUBCAT (Typeable :: TYPES -> Constraint)
type T :: Type -> SORT
type T a = SUB (TY a)

-- All structures and both sides of rewriting use the same source category.
type Structures =
  '[ NamedArrows
   , HasBinaryProducts
   , HasTerminalObject
   , HasBinaryCoproducts
   , HasInitialObject
   , Monoidal
   , SymMonoidal
   , RightClosed
   , Distributive
   , Dialogue
   , StarAutonomous
   , IsoMix
   , CompactClosed
   ]
type Syntax = FREE Structures (InitialProfunctor :: CAT SORT)
instance Labelled Syntax where
  label _ f = f

type Diagram :: Type -> Type
type Diagram p = OPENHG FREE_OB (Either (StructureBox Structures) p)
type BoolWire = EMB (T Bool) :: Syntax
type IntWire = EMB (T Int) :: Syntax
type CharWire = EMB (T Char) :: Syntax
type PairWire = IntWire && CharWire
type SumWire = IntWire || CharWire
type TerminalWire = TerminalObject :: Syntax
type InitialWire = InitialObject :: Syntax

graph :: (a :: Syntax) ~> b -> (FreeWire a :: Diagram String) ~> FreeWire b
graph = graphWith id

graphWith :: (String -> l) -> (a :: Syntax) ~> b -> (FreeWire a :: Diagram l) ~> FreeWire b
graphWith = fromFreeWith (\case {})

productRules, coproductRules :: Either String [(String, Rule FREE_OB (Either (StructureBox Structures) String))]
productRules =
  (++)
    <$> freeLawRules @'[HasBinaryProducts] @Structures
    <*> freeLawRules @'[HasTerminalObject] @Structures
coproductRules =
  (++)
    <$> freeLawRules @'[HasBinaryCoproducts] @Structures
    <*> freeLawRules @'[HasInitialObject] @Structures
compiledProductRules
  , compiledCoproductRules
    :: Either String (CompiledRules String FREE_OB (Either (StructureBox Structures) String))
compiledProductRules = productRules >>= compileRules
compiledCoproductRules = coproductRules >>= compileRules

compareSubgraphSize :: (a :: Diagram String) ~> b -> a ~> b -> Ordering
compareSubgraphSize = Completion.compareSubgraphSize (either (const Nothing) Just)

compareCaptureToIdentity :: (a :: Diagram String) ~> b -> a ~> b -> Ordering
compareCaptureToIdentity = Completion.compareCaptureToIdentity (either (const Nothing) Just)

-- A free-structure box's first output continues its enclosing composition.
-- Subsequent outputs begin the child arrows one level deeper.
boxDepths :: (a :: Diagram String) ~> b -> Maybe [(Int, Either (StructureBox Structures) String)]
boxDepths diagram = walk (map (0,) ins) IM.empty
  where
    (_, ins, _, boxes) = hypergraphParts diagram
    byInput = IM.fromList [(i, (operation, outs)) | Box operation (i : _) outs <- boxes]
    walk [] seen
      | IM.size seen == length boxes = Just (IM.elems seen)
      | otherwise = Nothing
    walk ((depth, node) : pending) seen = case IM.lookup node byInput of
      Nothing -> walk pending seen
      Just (operation, out : children)
        | IM.notMember node seen ->
            walk
              ((depth, out) : map (depth + 1,) children ++ pending)
              (IM.insert node (depth, operation) seen)
      Just _ -> Nothing

-- Each capture contributes its own depth sum and its box count times the
-- depth of its occurrence. For a size tie, require every coefficient to
-- decrease or stay equal under substitution.
compareSubgraphDepth :: (a :: Diagram String) ~> b -> a ~> b -> Ordering
compareSubgraphDepth lhs rhs = case (boxDepths lhs, boxDepths rhs) of
  (Just left, Just right)
    | measure (const (1 :: Int)) left == measure (const (1 :: Int)) right ->
        case (measure id left, measure id right) of
          (l@(fixedL, capturesL), r@(fixedR, capturesR))
            | l /= r && fixedL >= fixedR && M.isSubmapOfBy (<=) capturesR capturesL -> GT
            | l /= r && fixedR >= fixedL && M.isSubmapOfBy (<=) capturesL capturesR -> LT
          _ -> EQ
  _ -> EQ
  where
    measure weight boxes =
      ( sum [weight depth | (depth, Left _) <- boxes]
      , M.fromListWith (+) [(name, weight depth) | (depth, Right name) <- boxes]
      )

lawCompletionOptions :: SubgraphCompletionOptions FREE_OB (Either (StructureBox Structures) String)
lawCompletionOptions =
  SubgraphCompletionOptions
    { subgraphMaxRules = 4
    , subgraphMaxDepth = 2
    , subgraphFindOverlaps = \roundNumber rules -> do
        let endpoint = case someSymbolVal ("boundary" ++ show roundNumber) of
              SomeSymbol (_ :: Proxy name) -> freeObjectVariable @Structures @name
        boundary <- subgraphBoundaryOverlaps (Right . show) (const endpoint) rules
        repeated <- subgraphRepeatedCaptureOverlaps (Right . show) (specialiseFreeObjectSorts @Structures) rules
        pure (boundary ++ repeated)
    , subgraphClassify = either (Left . Left) Right
    , subgraphReductionOrder = compareSubgraphSize
    , subgraphPrepareLearned = withFreeObjectParameters
    }

completeLawRules
  :: [Rule FREE_OB (Either (StructureBox Structures) String)]
  -> Either String [Rule FREE_OB (Either (StructureBox Structures) String)]
completeLawRules seeds = do
  result <- completeSubgraphs lawCompletionOptions seeds
  case result of
    SubgraphComplete rules _ -> Right (drop (length seeds) rules)
    SubgraphIncomplete _ (SubgraphRuleLimit _) -> Left "law completion reached the rule limit"
    SubgraphIncomplete _ (SubgraphDepthLimit _) -> Left "law completion reached the join depth limit"
    SubgraphIncomplete _ (SubgraphOrientationFailure err _) -> Left err

-- Only the two cancellation laws are needed here. The other closed laws test
-- naturality and the definition of the derived internal-hom action. That
-- definition expands identically on both sides in FREE, so it makes no progress.
closedRules :: Either String [(String, Rule FREE_OB (Either (StructureBox Structures) String))]
closedRules =
  traverse
    (\name -> (name,) <$> freeLawRule @ClosedStructures @Structures name)
    ["curry left inverse", "curry right inverse"]

type LawObject name = ObjectVariable @Structures name
type InitialIn (a :: k) = InitialObject :: k
type LawInitial = InitialIn (LawObject "a")

-- Transport initial uniqueness along absorption. Endomorphisms are handled
-- by the learned identity rules. At 0 ** 0 choose absorbL.
canonicalAbsorptionRules :: Either String [Rule FREE_OB (Either (StructureBox Structures) String)]
canonicalAbsorptionRules =
  canonicalAbsorptionRulesWith @Structures
    ( \lhs rhs ->
        withFreeObjectParameters
          <$> subgraphRule
            (either (Left . Left) Right)
            (fromFreeWith (\case {}) id lhs)
            (fromFreeWith (\case {}) id rhs)
    )
    (hasShape (freeObjectSort @LawInitial))
    (hasShape (freeObjectSort @(LawInitial ** LawInitial)))
  where
    hasShape patternSort actual =
      isJust (specialiseFreeObjectSorts @Structures [patternSort] [actual] [(0, 0)])

closedDerivedRules :: Either String [Rule FREE_OB (Either (StructureBox Structures) String)]
closedDerivedRules = do
  let derive lhs rhs =
        withFreeObjectParameters <$> subgraphRule (either (Left . Left) Right) lhs rhs
  -- Successive naturality steps can change both tensor factors.
  -- Fuse them before considering further nested overlaps.
  merge <- freeLawRule @'[Monoidal] @Structures "tensor interchange"
  let p = namedArrow "p" :: (LawObject "a" ** LawObject "b") ~> LawObject "c"
      pre = namedArrow "f" :: LawObject "d" ~> LawObject "a"
      arg = namedArrow "g" :: LawObject "e" ~> LawObject "b"
  -- Apply first-argument naturality to p . (id ** g) and use interchange
  -- to identify (id ** g) . (f ** id) with f ** g.
  pull <-
    derive
      (fromFreeWith (\case {}) id (C.curry @_ @(LawObject "d") @(LawObject "e") (p . (pre ** arg))))
      (fromFreeWith (\case {}) id (C.curry @_ @(LawObject "a") @(LawObject "e") (p . (obj @(LawObject "a") ** arg)) . pre))
  pure [merge, pull]

nestedLawCompletionOptions :: SubgraphCompletionOptions FREE_OB (Either (StructureBox Structures) String)
nestedLawCompletionOptions =
  lawCompletionOptions
    { subgraphFindOverlaps = \roundNumber entries -> do
        ordinary <- subgraphFindOverlaps lawCompletionOptions roundNumber entries
        endomorphic <- subgraphBoundaryOverlaps (Right . show) id entries
        nested <- subgraphNestedCaptureOverlaps (Right . show) (specialiseFreeObjectSorts @Structures) entries
        pure (ordinary ++ endomorphic ++ nested)
    }

coherenceRules :: Either String [(String, Rule FREE_OB (Either (StructureBox Structures) String))]
coherenceRules = do
  monoidal <-
    traverse
      (\name -> (name,) <$> freeLawRule @'[Monoidal] @Structures name)
      [ "tensor identity"
      , "leftUnitor tensor"
      , "rightUnitor tensor"
      , "leftUnitor left inverse"
      , "leftUnitor right inverse"
      , "rightUnitor left inverse"
      , "rightUnitor right inverse"
      , "associator left inverse"
      , "associator right inverse"
      ]
  swapRule <- freeLawRule @SymMonoidalStructures @Structures "swap self-inverse"
  pure (monoidal ++ [("swap self-inverse", swapRule)])

compiledClosedRules :: Either String (CompiledRules String FREE_OB (Either (StructureBox Structures) String))
compiledClosedRules = closedRuleSet >>= compileRules

closedRuleSet :: Either String [(String, Rule FREE_OB (Either (StructureBox Structures) String))]
closedRuleSet = concat <$> sequence [productRules, closedRules, coherenceRules]

-- * Normalisation examples

intArrow :: BoolWire ~> IntWire
intArrow = namedArrow "toInt"
charArrow :: BoolWire ~> CharWire
charArrow = namedArrow "toChar"
preprocess :: BoolWire ~> BoolWire
preprocess = namedArrow "preprocess"
pairedArrow :: BoolWire ~> PairWire
pairedArrow = namedArrow "paired"

productExpression :: BoolWire ~> ((PairWire && PairWire) && TerminalWire)
productExpression =
  ( ((fst . branches) &&& (snd . branches))
      &&& ((fst &&& snd) . ((fst . pairedArrow) &&& (snd . pairedArrow)))
  )
    &&& namedArrow "toTerminal"
  where
    branches = (intArrow . preprocess) &&& (charArrow . preprocess)
productNormalForm :: BoolWire ~> ((PairWire && PairWire) && TerminalWire)
productNormalForm = (((intArrow &&& charArrow) . preprocess) &&& pairedArrow) &&& terminate

type BodyInput = BoolWire ** IntWire
functionBody :: BodyInput ~> CharWire
functionBody = namedArrow "body"
functionArrow :: BoolWire ~> (IntWire C.~~> CharWire)
functionArrow = namedArrow "function"

beta :: (BodyInput ~> CharWire) -> BodyInput ~> CharWire
beta f = C.uncurry @IntWire @CharWire (C.curry @Syntax @BoolWire @IntWire f)
eta :: (BoolWire ~> (IntWire C.~~> CharWire)) -> BoolWire ~> (IntWire C.~~> CharWire)
eta f = C.curry @Syntax @BoolWire @IntWire (C.uncurry @IntWire @CharWire f)

closedExpression :: BodyInput ~> ((CharWire && CharWire) && TerminalWire)
closedExpression =
  ( (fst . (beta (beta functionBody) &&& (namedArrow "unused" :: BodyInput ~> IntWire)))
      &&& C.uncurry @IntWire @CharWire (eta (eta functionArrow))
  )
    &&& namedArrow "toTerminal"
closedNormalForm :: BodyInput ~> ((CharWire && CharWire) && TerminalWire)
closedNormalForm = (functionBody &&& C.uncurry @IntWire @CharWire functionArrow) &&& terminate

-- Projection-style swap, compiled with an embedded product input rather than
-- destructuring the input tuple in Haskell.
cccSwap :: PairWire ~> (CharWire && IntWire)
cccSwap =
  CCC.toCCC @(CCC.F PairWire) @(CCC.F CharWire CCC.:** CCC.F IntWire)
    (\p -> (CCC.liftF snd p, CCC.liftF fst p))

sqtSwap :: (IntWire ** CharWire) ~> (CharWire ** IntWire)
sqtSwap =
  Sqt.runSqt @(Sqt.F IntWire Sqt.:** Sqt.F CharWire) @(Sqt.F CharWire Sqt.:** Sqt.F IntWire)
    (\ds -> Sqt.lam (\(a, b) -> (b, a)) Sqt.! ds)

fromInt :: IntWire ~> BoolWire
fromInt = namedArrow "fromInt"
fromChar :: CharWire ~> BoolWire
fromChar = namedArrow "fromChar"
postprocess :: BoolWire ~> BoolWire
postprocess = namedArrow "postprocess"
collectedArrow :: SumWire ~> BoolWire
collectedArrow = namedArrow "collected"

coproductExpression :: ((SumWire || SumWire) || InitialObject) ~> BoolWire
coproductExpression =
  ( ((branches . lft) ||| (branches . rgt))
      ||| (((collectedArrow . lft) ||| (collectedArrow . rgt)) . (lft ||| rgt))
  )
    ||| namedArrow "fromInitial"
  where
    branches = (postprocess . fromInt) ||| (postprocess . fromChar)
coproductNormalForm :: ((SumWire || SumWire) || InitialObject) ~> BoolWire
coproductNormalForm = ((postprocess . (fromInt ||| fromChar)) ||| collectedArrow) ||| initiate

-- * Test support

-- A small additional structure checks both orientations and selection errors.
type HasTwist :: Kind -> Constraint
class (CategoryOf k) => HasTwist k where
  twist :: (Ob (a :: k)) => a ~> a
instance (NamedArrows (FREE cs p)) => HasTwist (FREE cs p) where
  twist = namedArrow "twist"
instance Laws '[HasTwist] where
  laws =
    [ Law "expand" \ @a _ -> obj @a === twist . twist
    , Law "duplicate" \ @a _ -> obj @a === twist . twist
    , Law "duplicate" \ @a _ -> obj @a === twist . twist
    ]

interpretTwist :: LawBody '[HasTwist] -> Equation (Diagram String)
interpretTwist body =
  withSides
    (runIdentity (body @BoolWire @BoolWire @BoolWire @BoolWire @BoolWire @BoolWire (\name -> Identity (namedArrow name))))
    (\lhs rhs -> graph lhs :=: graph rhs)

-- This expansion creates a product object that is absent from the left side.
instance Laws '[HasBinaryProducts, HasTwist] where
  laws =
    [ Law "expand output" \ @a @b mor -> do
        f <- mor @a @b "f"
        f === fst @_ @b @b . (f &&& f)
    ]

-- A base quiver also works; named arrows are useful for compound endpoints.
type Base :: CAT SORT
data Base a b where
  Base :: (Ob a, Ob b) => String -> Base a b
instance Show (Base a b) where
  show (Base name) = show name

closeDiagram :: (a :: Diagram String) ~> b -> (Wires '[] :: Diagram String) ~> Wires '[]
closeDiagram f@Objs = box (Right "sink") . f . box (Right "source")

checkNormalisation
  :: CompiledRules key FREE_OB (Either (StructureBox Structures) String)
  -> (a :: Syntax) ~> b
  -> a ~> b
  -> Property ()
checkNormalisation compiled original expected = do
  let result = normalise unlimitedRewrites compiled (closeDiagram (graph original))
  expect "normal form reached" NormalForm (normalisationStatus result)
  check "wrong normal form in context" (isomorphic (closeDiagram (graph expected)) (normalisedGraph result))
  check "no reduction applied" (normalisationRewrites result > 0)
  expect
    "normalising again does no work"
    0
    (normalisationRewrites (normalise unlimitedRewrites compiled (normalisedGraph result)))

test :: TestTree
test =
  testGroup
    "Law rewriting"
    [ testGroup
        "Compilation"
        [ testProperty "compilation preserves identity and composition" $ do
            check "identity gained a box" (isomorphic (graph (obj @BoolWire)) id)
            check
              "composition changed graph connections"
              (isomorphic (graph (intArrow . preprocess)) (graph intArrow . graph preprocess))
        , testProperty "base generators compile inside structural children" $
            let f = emb (Base "base") :: (EMB (T Bool) :: FREE Structures Base) ~> EMB (T Int)
                term = f &&& f
                (_, _, _, boxes) = hypergraphParts (fromFreeWith (\(Base name) -> name) id term)
            in expect "base labels survive" ["base", "base"] [name | Box (Right name) _ _ <- boxes]
        ]
    , completionTests
    , testGroup
        "Normalisation"
        [ testProperty "products and coproducts share one compiled rule set" $ do
            compiled <- either testFailed pure (((++) <$> productRules <*> coproductRules) >>= compileRules)
            let original = (fst . (intArrow &&& charArrow)) . ((fromInt ||| fromChar) . lft)
                result = normalise unlimitedRewrites compiled (graph (original &&& original))
                expected = (obj @IntWire &&& obj @IntWire) . intArrow . fromInt
            expect "normal form reached" NormalForm (normalisationStatus result)
            check "no rewrites applied" (normalisationRewrites result > 0)
            check "wrong mixed normal form" (isomorphic (graph expected) (normalisedGraph result))
        , testProperty "coproduct and initial object laws normalise a larger expression" $ do
            compiled <- either testFailed pure compiledCoproductRules
            checkNormalisation compiled coproductExpression coproductNormalForm
        , testProperty "product normalisation preserves the surrounding graph" $ do
            compiled <- either testFailed pure compiledProductRules
            checkNormalisation compiled productExpression productNormalForm
        ]
    , testGroup
        "RightClosed structure"
        [ testProperty "CCC projection swap reduces with learned pairing fusion" $ do
            rules <- either testFailed pure (map snd <$> freeLawRules @'[HasBinaryProducts] @Structures)
            limited <- either testFailed pure (completeSubgraphs lawCompletionOptions{subgraphMaxRules = 0} rules)
            case limited of
              SubgraphIncomplete retained (SubgraphRuleLimit (CriticalOverlap leftKey rightKey _ _ _)) -> do
                expect "rule limit preserves the seed rules" (length rules) (length retained)
                check "fork has two distinct seed rule keys" $
                  leftKey /= rightKey && all (\key -> key >= 0 && key < length retained) [leftKey, rightKey]
              _ -> testFailed "expected an unresolved fork at the rule limit"
            learned <- either testFailed pure (completeLawRules rules)
            expect "rules learned one at a time" 2 (length learned)
            let nextChar = namedArrow "nextChar" :: CharWire ~> CharWire
                lhs = (fromInt *** nextChar) . (intArrow &&& charArrow)
                rhs = (fromInt . intArrow) &&& (nextChar . charArrow)
                crossed = ((nextChar . snd) &&& (fromInt . fst)) . (intArrow &&& charArrow)
                crossedRhs = (nextChar . charArrow) &&& (fromInt . intArrow)
            compiledLearned <- either testFailed pure (compileRules (zip [0 :: Int ..] learned))
            check "no learned rule performs pairing fusion" $
              any (isomorphic (graph rhs) . snd) (rewritesCompiled compiledLearned (graph lhs))
            check "no learned rule performs pairing fusion on crossed branches" $
              any (isomorphic (graph crossedRhs) . snd) (rewritesCompiled compiledLearned (graph crossed))
            compiled <- either testFailed pure (compileReducingRules (zip [0 :: Int ..] (learned ++ rules)))
            checkNormalisation compiled cccSwap (snd &&& fst)
        , testProperty "Sequent applied swap reduces with decreasing box count" $ do
            compiled <- either testFailed pure (closedRuleSet >>= compileReducingRules)
            checkNormalisation compiled sqtSwap (swap @Syntax @IntWire @CharWire)
        , testProperty "beta and eta simplify with products and terminal objects" $ do
            compiled <- either testFailed pure compiledClosedRules
            checkNormalisation compiled closedExpression closedNormalForm
        , testProperty "eta cancellation captures a composite function" $ do
            compiled <- either testFailed pure compiledClosedRules
            checkNormalisation compiled (eta (functionArrow . preprocess)) (functionArrow . preprocess)
        , testProperty "nested beta and eta overlaps join" $ do
            seeds <- either testFailed pure closedRules
            compiled <- either testFailed pure (compileRules seeds)
            forks <-
              either testFailed pure $
                subgraphNestedCaptureOverlaps (Right . show) (specialiseFreeObjectSorts @Structures) seeds
            expect "two nested cancellation forks" 2 (length forks)
            let checkFork fork@(CriticalOverlap leftKey rightKey _ _ _) = do
                  expect "beta overlaps eta" ("curry left inverse", "curry right inverse") (leftKey, rightKey)
                  expect "both reductions give the same graph" (Just True) (checkOverlapJoin (Just 0) compiled fork)
            mapM_ checkFork forks
        , testProperty "closed-law completion with derived seeds joins the eta naturality fork" $ do
            closed <- either testFailed pure (freeLawRules @ClosedStructures @Structures)
            derived <- either testFailed pure closedDerivedRules
            let seeds = map snd closed ++ derived
                indexed = zip [0 ..] (map snd closed)
                names = zip [0 ..] (map fst closed)
            forks <-
              either testFailed pure $
                subgraphNestedCaptureOverlaps (Right . show) (specialiseFreeObjectSorts @Structures) indexed
            fork <- case [ f
                         | f@(CriticalOverlap a b _ _ _) <- forks
                         , lookup a names == Just "curry right inverse"
                         , lookup b names == Just "curry naturality"
                         ] of
              [f] -> pure f
              _ -> testFailed "expected an eta naturality fork among the original laws"
            let options = nestedLawCompletionOptions{subgraphReductionOrder = \a b -> compareSubgraphSize a b <> compareSubgraphDepth a b}
            completed <- either testFailed pure (completeSubgraphs options seeds)
            case completed of
              SubgraphComplete rules compiled -> do
                expect "one more rule learned" 1 (length rules - length seeds)
                expect "the original eta naturality fork joins" (Just True) (checkOverlapJoin (Just 2) compiled fork)
              _ -> testFailed "expected closed-law completion to finish within the rule and depth limits"
        , testProperty "closed-law completion orients the curry naturality self-overlap" $ do
            seeds <- either testFailed pure (freeLawRules @ClosedStructures @Structures)
            -- A same-sort prefix can sit inside the capture or outside the match.
            let findOverlaps roundNumber entries =
                  (++)
                    <$> subgraphFindOverlaps lawCompletionOptions roundNumber entries
                    <*> subgraphBoundaryOverlaps (Right . show) id entries
                options = lawCompletionOptions{subgraphFindOverlaps = findOverlaps}
                rules = map snd seeds
            result <- either testFailed pure (completeSubgraphs options rules)
            case result of
              SubgraphIncomplete _ (SubgraphOrientationFailure _ fork@(CriticalOverlap leftKey rightKey _ left right)) -> do
                let keys = [key | (i, (key, _)) <- zip [0 ..] seeds, i == leftKey || i == rightKey]
                expect "one rule matches in two ways" leftKey rightKey
                expect "the overlapping rule is curry naturality" ["curry naturality"] keys
                check "the two reducts differ" (not (isomorphic left right))
                let order a b = compareSubgraphSize a b <> compareSubgraphDepth a b
                completed <- either testFailed pure (completeSubgraphs options{subgraphReductionOrder = order} rules)
                (learned, augmented) <- case completed of
                  SubgraphComplete allRules compiled
                    | [learned] <- drop (length rules) allRules -> pure (learned, compiled)
                  _ -> testFailed "expected closed-law completion to finish after learning one rule"
                expect "the learned rule joins the symbolic fork" (Just True) (checkOverlapJoin (Just 1) augmented fork)
                let nextChar = namedArrow "nextChar" :: CharWire ~> CharWire
                    body = nextChar . functionBody
                    inside prefix = C.curry @Syntax @BoolWire @BoolWire (body . (prefix ** intArrow))
                    outside prefix = inside (obj @BoolWire) . prefix
                    concreteDepth = fmap (sum . map fst) . boxDepths
                    checkPrefix prefix = do
                      let before = graph (inside prefix)
                          reducts = rewrites learned before
                      check "the learned rule moves the prefix out of curry" $
                        any (isomorphic (graph (outside prefix))) reducts
                      depth <- maybe (testFailed "expected a scoped source diagram") pure (concreteDepth before)
                      check "every match decreases depth" $
                        all (maybe False (< depth) . concreteDepth) reducts
                checkPrefix preprocess
                checkPrefix (preprocess . preprocess)
                let identityCase = graph (inside (obj @BoolWire))
                check "an identity prefix makes the two sides identical" $
                  isomorphic identityCase (graph (outside (obj @BoolWire)))
                expect "identity prefix enables no rewrite" 0 (length (rewrites learned identityCase))
              _ -> testFailed "expected an unorientable curry naturality fork"
        ]
    , testProperty "compact-closed laws remove zigzags in free and Sequent expressions" $ do
        compact <- either testFailed pure (freeLawRules @CompactClosedStructures @Structures)
        coherence <- either testFailed pure coherenceRules
        compiled <- either testFailed pure (compileRules (compact ++ coherence))
        let snake =
              rightUnitor @Syntax @BoolWire
                . (obj @BoolWire ** dualityCounit @Syntax @BoolWire)
                . associator @Syntax @BoolWire @(Dual BoolWire) @BoolWire
                . (dualityUnit @Syntax @BoolWire ** obj @BoolWire)
                . leftUnitorInv @Syntax @BoolWire
        checkNormalisation compiled (intArrow . snake) intArrow
        let f = namedArrow "onDual" :: Dual BoolWire ~> Dual IntWire
        checkNormalisation compiled (f . snakeDualT @BoolWire) f
    , testGroup
        "Terminal objects"
        [ testProperty "terminal uniqueness rewrites generators with compound domains" $ do
            r <- either testFailed pure (freeLawRule @'[HasTerminalObject] @Structures "terminal uniqueness")
            let host = graph (namedArrow "discardPair" :: PairWire ~> TerminalWire)
                expected = graph (terminate @Syntax @PairWire)
                results = rewrites r host
            expect "one terminal rewrite" 1 (length results)
            check "wrong terminal normal form" (all (isomorphic expected) results)
        , testProperty "terminal uniqueness preserves nonterminal outputs" $ do
            r <- either testFailed pure (freeLawRule @'[HasTerminalObject] @Structures "terminal uniqueness")
            expect "ordinary generator retained" 0 (length (rewrites r (graph intArrow)))
        ]
    , testGroup
        "Object parameters"
        [ testProperty "monoidal laws accept six independent object types" $ do
            let verify :: forall (a :: Syntax) b. String -> a ~> b -> a ~> b -> Property ()
                verify name before after = do
                  rule <- either testFailed pure (freeLawRule @'[Monoidal] @Structures name)
                  check name (any (isomorphic (graph after)) (rewrites rule (graph before)))
                f = intArrow
                g = namedArrow "g" :: IntWire ~> CharWire
                h = namedArrow "h" :: PairWire ~> SumWire
                i = namedArrow "i" :: SumWire ~> TerminalWire
                j = namedArrow "j" :: CharWire ~> PairWire
            verify "tensor interchange" ((g ** i) . (f ** h)) ((g . f) ** (i . h))
            verify "associator naturality" (associator . ((f ** j) ** i)) ((f ** (j ** i)) . associator)
            verify "associatorInv naturality" (associatorInv . (f ** (j ** i))) (((f ** j) ** i) . associatorInv)
        , testProperty "one rule handles different instantiations in one batch" $ do
            r <- either testFailed pure (freeLawRule @'[HasBinaryProducts] @Structures "fst")
            compiled <- either testFailed pure (compileRules [("fst", r)])
            let host = (fst . (intArrow &&& charArrow)) &&& (fst . (preprocess &&& preprocess))
                result = normalise unlimitedRewrites compiled (graph host)
            expect "both instantiations rewritten" 2 (normalisationRewrites result)
            expect "compatible matches share one batch" 1 (normalisationBatches result)
            check "wrong normal form" (isomorphic (graph (intArrow &&& preprocess)) (normalisedGraph result))
        , testProperty "object variables bind whole products and coproducts" $ do
            r <- either testFailed pure (freeLawRule @'[HasBinaryProducts] @Structures "fst")
            let g = namedArrow "summed" :: BoolWire ~> SumWire
                host = graph (fst . (pairedArrow &&& g))
                results = rewrites r host
            expect "one match" 1 (length results)
            check "compound binding lost" (all (isomorphic (graph pairedArrow)) results)
        , testProperty "shared object variables reject inconsistent arrow types" $ do
            r <- either testFailed pure (freeLawRule @'[HasBinaryProducts] @Structures "pairing naturality")
            let h = namedArrow "preprocess" :: BoolWire ~> IntWire
                g = namedArrow "toChar" :: IntWire ~> CharWire
                host = graph ((intArrow . preprocess) &&& (g . h))
            expect "incompatible intermediate types matched" 0 (length (rewrites r host))
        , testProperty "replacement constructs fresh compound object sorts" $ do
            r <- either testFailed pure (freeLawRule @'[HasBinaryProducts, HasTwist] @Structures @String "expand output")
            let checkExpansion :: forall (a :: Syntax) b. a ~> b -> Property ()
                checkExpansion f@Objs = do
                  let host = graph f
                      expected = graph (fst @Syntax @b @b . (f &&& f))
                      results = rewrites r host
                  expect "one expansion" 1 (length results)
                  check "wrong reflected replacement sorts" (all (isomorphic expected) results)
            checkExpansion intArrow
            checkExpansion pairedArrow
            checkExpansion (namedArrow "summed" :: BoolWire ~> SumWire)
        , testProperty "object parameters work with a different source quiver" $ do
            r <- either testFailed pure (freeLawRule @'[HasBinaryProducts] @Structures "fst")
            let f = emb (Base "f") :: (EMB (T Bool) :: FREE Structures Base) ~> EMB (T Int)
                g = emb (Base "g") :: (EMB (T Bool) :: FREE Structures Base) ~> EMB (T Char)
                host = fromFreeWith (\(Base name) -> name) id (fst . (f &&& g))
                expected = fromFreeWith (\(Base name) -> name) id f
                results = rewrites r host
            expect "one base-generator cancellation" 1 (length results)
            check "source category changed" (all (isomorphic expected) results)
        ]
    , testGroup
        "Matching"
        [ testProperty "product projection captures composite branches" $ do
            r <- either testFailed pure (freeLawRule @'[HasBinaryProducts] @Structures "fst")
            let retained = intArrow . preprocess
                discarded = (charArrow . preprocess) &&& pairedArrow
                results = rewrites r (graph (fst . (retained &&& discarded)))
            expect "one composite projection" 1 (length results)
            check "composite branch changed" (all (isomorphic (graph retained)) results)
        , testProperty "generator names cannot collide with structural skeletons" $ do
            r <- either testFailed pure (freeLawRule @'[HasBinaryProducts] @Structures "fst")
            let generator = namedArrow (show (Fst @IntWire @CharWire)) :: BoolWire ~> IntWire
                results = rewrites r (graph (fst . (generator &&& charArrow)))
            expect "one projection" 1 (length results)
            check "generator mistaken for a structural operation" (all (isomorphic (graph generator)) results)
        ]
    , testGroup
        "Law selection"
        [ testProperty "reversed product projection rejects unbound parameters" $
            case freeLawRuleWithDirection @'[HasBinaryProducts] @Structures @String "fst" RightToLeft of
              Left err -> expect "unbound g" "subgraphRule: unbound arrow parameter on the right" err
              Right _ -> testFailed "accepted unbound replacement parameter"
        , testProperty "RightToLeft reverses the equation as written" $
            case rewritesWithDirection @'[HasTwist]
              "expand"
              RightToLeft
              interpretTwist
              (closeDiagram (graph (twist @Syntax @BoolWire . twist))) of
              Left err -> testFailed err
              Right results -> do
                expect "one cancellation" 1 (length results)
                check "wrong result" (all (isomorphic (closeDiagram (graph (obj @BoolWire)))) results)
        , testProperty "default direction reports unsupported left boundaries" $
            case ruleWith @'[HasTwist] "expand" interpretTwist of
              Left _ -> pure ()
              Right _ -> testFailed "accepted the identity as an injective left interface"
        , testProperty "unknown names fail before interpreting the law" $
            case ruleWith @'[HasTwist] "missing" (\_ -> error "interpreted missing law") of
              Left err -> expect "unknown name" "ruleWith: unknown law \"missing\"" err
              Right _ -> testFailed "accepted unknown name"
        , testProperty "all-law compilation rejects duplicate names" $
            case parameterRulesWith @'[HasTwist] @_ @_ @String
              (\_ -> let term = graphWith Variable preprocess in term :=: term) of
              Left err -> expect "ambiguous name" "ruleWith: ambiguous law \"duplicate\"" err
              Right _ -> testFailed "accepted duplicate rule names"
        , testProperty "ambiguous names fail before interpreting the law" $
            case ruleWith @'[HasTwist] "duplicate" (\_ -> error "interpreted ambiguous law") of
              Left err -> expect "ambiguous name" "ruleWith: ambiguous law \"duplicate\"" err
              Right _ -> testFailed "accepted ambiguous name"
        ]
    ]

completionTests :: TestTree
completionTests =
  testGroup
    "Completion"
    [ testProperty "projection and pairing naturality join with symbolic arrows" $ do
        let names = ["fst", "pairing naturality"]
            f = namedArrow "f" :: BoolWire ~> IntWire
            g = namedArrow "g" :: BoolWire ~> CharWire
            h = namedArrow "h" :: CharWire ~> BoolWire
            source = graph (fst . ((f . h) &&& (g . h)))
            projected = graph (f . h)
            factored = graph (fst . ((f &&& g) . h))
        compiled <-
          either testFailed pure $
            traverse (\name -> (name,) <$> freeLawRule @'[HasBinaryProducts] @Structures name) names
              >>= compileRules
        let steps = rewritesCompiled compiled source
        case ([l | ("fst", l) <- steps, isomorphic projected l], [r | ("pairing naturality", r) <- steps, isomorphic factored r]) of
          (l : _, r : _) ->
            expect
              "both branches reduce to the same diagram"
              (Just True)
              (checkOverlapJoin (Just 1) compiled (CriticalOverlap "fst" "pairing naturality" source l r))
          _ -> testFailed "expected projection and pairing naturality to match the schematic source"
    , testProperty "completion learns pairing uniqueness with a whole-arrow capture" $ do
        projections <- either testFailed pure (freeLawRule @'[HasBinaryProducts] @Structures "pairing the projections")
        expand <-
          either testFailed pure $
            freeLawRuleWithDirection @'[HasBinaryProducts] @Structures "pairing naturality" RightToLeft
        let seeds = [("projections", projections), ("naturality", expand)]
            duplicated q = (fst . q) &&& (snd . q)
        forks <-
          either testFailed pure $
            subgraphBoundaryOverlaps (Right . show) (const (freeObjectVariable @Structures @"overlap")) seeds
        fork <- case [overlap | overlap@(CriticalOverlap leftKey rightKey _ _ _) <- forks, leftKey /= rightKey] of
          [overlap] -> pure overlap
          _ -> testFailed "expected one discovered overlap between projection cancellation and reverse naturality"
        compiled <- either testFailed pure (compileRules seeds)
        learned <-
          either testFailed pure $
            orientSubgraphOverlap
              1
              (either (Left . Left) Right)
              compareSubgraphSize
              compiled
              fork
        let checkCapture :: forall x. (Ob x) => x ~> PairWire -> Property ()
            checkCapture q = case rewrites (withFreeObjectParameters learned) (graph (duplicated q)) of
              [result] -> check "learned rule changed the captured arrow" (isomorphic (graph q) result)
              _ -> testFailed "expected one match for the learned rule"
        checkCapture (obj @PairWire)
        checkCapture (pairedArrow . preprocess)
    , testProperty "completion learns copairing fusion from the coproduct laws" $ do
        rules <- either testFailed pure coproductRules
        learned <- either testFailed pure (completeLawRules (map snd rules))
        expect "rules learned one at a time" 2 (length learned)
        let nextChar = namedArrow "nextChar" :: CharWire ~> CharWire
            lhs = (fromInt ||| fromChar) . (intArrow +++ nextChar)
            rhs = (fromInt . intArrow) ||| (fromChar . nextChar)
            crossed = (fromInt ||| fromChar) . ((rgt . nextChar) ||| (lft . intArrow))
            crossedRhs = (fromChar . nextChar) ||| (fromInt . intArrow)
        compiled <- either testFailed pure (compileRules (zip [0 :: Int ..] learned))
        check "no learned rule performs copairing fusion" $
          any (isomorphic (graph rhs) . snd) (rewritesCompiled compiled (graph lhs))
        check "no learned rule performs copairing fusion on crossed branches" $
          any (isomorphic (graph crossedRhs) . snd) (rewritesCompiled compiled (graph crossed))
    , testProperty "distributive completion learns initial identity and distribution over an injection" $ do
        seeds <- either testFailed pure ((++) <$> coproductRules <*> freeLawRules @DistributiveStructures @Structures)
        let literalOverlaps = subgraphLiteralBoundaryOverlaps (Right . show) (specialiseFreeObjectSorts @Structures)
            options =
              nestedLawCompletionOptions
                { subgraphFindOverlaps = \n entries ->
                    (++) <$> subgraphFindOverlaps nestedLawCompletionOptions n entries <*> literalOverlaps entries
                }
            initialRules = map snd seeds
            names = zip [0 ..] (map fst seeds)
        completed <- either testFailed pure (completeSubgraphs options initialRules)
        (rules, compiled) <- case completed of
          SubgraphComplete rules compiled -> pure (rules, compiled)
          SubgraphIncomplete rules (SubgraphRuleLimit _) ->
            either testFailed (pure . (rules,)) (compileRules (zip [0 ..] rules))
          _ -> testFailed "expected distributive completion to learn within the bounds"
        let learned = drop (length seeds) rules
            initial = graph (initiate @Syntax @InitialWire)
            expected = graph (obj @InitialWire)
            distribute = distL @Syntax @BoolWire @IntWire @CharWire
            collect = distLInv @BoolWire @IntWire @CharWire
            inject = lft @Syntax @(BoolWire ** IntWire) @(BoolWire ** CharWire)
        check "a learned rule reduces initiate to identity" $
          any (any (isomorphic expected) . (`rewrites` initial)) learned
        forks <- either testFailed pure (literalOverlaps (zip [0 ..] initialRules))
        let injectionForks =
              [ fork
              | fork@(CriticalOverlap a b _ _ _) <- forks
              , lookup a names == Just "lft"
              , lookup b names == Just "distL right inverse"
              ]
        check "literal discovery finds the distributivity-injection fork" (not (null injectionForks))
        check "the learned rules join the symbolic forks" $
          all ((== Just True) . checkOverlapJoin (Just 1) compiled) injectionForks
        checkNormalisation compiled (distribute . (obj @BoolWire ** lft @Syntax @IntWire @CharWire)) inject
        checkNormalisation compiled (collect . distribute) (obj @(BoolWire ** SumWire))
    , testProperty "absorption rewrites to a canonical map at each endpoint" $ do
        initial <- either testFailed pure (freeLawRules @'[HasInitialObject] @Structures)
        distributive <- either testFailed pure (freeLawRules @DistributiveStructures @Structures)
        let seeds = map snd (initial ++ filter (("absorb" `isPrefixOf`) . fst) distributive)
            options =
              lawCompletionOptions
                { subgraphFindOverlaps = \_ -> subgraphBoundaryOverlaps (Right . show) id
                , subgraphReductionOrder = \a b -> compareSubgraphSize a b <> compareCaptureToIdentity a b
                }
        completed <- either testFailed pure (completeSubgraphs options seeds)
        learned <- case completed of
          SubgraphComplete rules _ -> pure (drop (length seeds) rules)
          _ -> testFailed "expected absorption completion to finish within the bounds"
        compiled <- either testFailed pure (compileRules (zip [0 :: Int ..] learned))
        let checkEndomorphism :: forall (a :: Syntax). (Ob a) => Property ()
            checkEndomorphism = do
              let endo = namedArrow "endo" :: a ~> a
                  identity = graph (obj @a)
                  reducesToIdentity term =
                    check "a learned rule reduces the capture to identity" $
                      any (isomorphic identity . snd) (rewritesCompiled compiled (graph term))
              reducesToIdentity endo
              reducesToIdentity (endo . endo)
              expect "the identity wire gives no rewrite" 0 (length (rewritesCompiled compiled identity))
        checkEndomorphism @(BoolWire ** InitialWire)
        checkEndomorphism @(InitialWire ** BoolWire)
        canonical <- either testFailed pure canonicalAbsorptionRules
        combined <- either testFailed pure (compileRules (zip [0 :: Int ..] (seeds ++ learned ++ canonical)))
        let boxes diagram = let (_, _, _, bs) = hypergraphParts diagram in [operation | Box operation _ _ <- bs]
            left = boxes (graph (absorbL @Syntax @InitialWire))
            right = boxes (graph (absorbR @Syntax @InitialWire))
            initialBoxes = boxes (graph (initiate @Syntax @InitialWire))
            primitives = left ++ right ++ initialBoxes
            rank diagram =
              let labels = boxes diagram
              in (length (filter (`notElem` primitives) labels), length labels, length (filter (`elem` right) labels))
            checkGraphs
              :: ((Wires as :: Diagram String) ~> Wires bs)
              -> ((Wires as :: Diagram String) ~> Wires bs)
              -> Property ()
            checkGraphs source target = do
              let steps = map snd (rewritesCompiled combined source)
              check "each effective rewrite decreases the absorption rank" (all ((< rank source) . rank) steps)
              check "the canonical map is irreducible" (null (rewritesCompiled combined target))
              check "a rewrite reaches the canonical map" (isomorphic source target || any (isomorphic target) steps)
            checkCanonical term expected = checkGraphs (graph term) (graph expected)
        let absorb = absorbL @Syntax @BoolWire
        checkCanonical absorb absorb
        checkCanonical (initiate @Syntax @InitialWire . absorb) absorb
        checkCanonical (namedArrow "toZero") absorb
        checkCanonical (namedArrow "toBool") (initiate @Syntax @BoolWire . absorb)
        checkCanonical (absorbR @Syntax @InitialWire) (absorbL @Syntax @InitialWire)
        checkCanonical
          (initiate @Syntax @BoolWire . absorbR @Syntax @InitialWire)
          (initiate @Syntax @BoolWire . absorbL @Syntax @InitialWire)
        checkCanonical (namedArrow "fromLeftZero") (initiate @Syntax @BoolWire . absorbR @Syntax @CharWire)
        let schematicAbsorb = fromFreeWith (\case {}) id (absorbL @_ @(LawObject "a"))
        checkGraphs schematicAbsorb schematicAbsorb
        checkGraphs
          (fromFreeWith (\case {}) id (absorbR @_ @LawInitial))
          (fromFreeWith (\case {}) id (absorbL @_ @LawInitial))
    ]
