{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Compile free syntax into typed hypergraphs. Each structure box connects its
-- outer endpoints to the endpoints of its immediate children. Composition shares
-- nodes, and identity is a wire. No interpretation of the structures in the
-- hypergraph category is required. A structure box's inputs are its outer input
-- followed by its child outputs; its outputs are its outer output followed by
-- its child inputs. These connections keep child boundaries distinct from the
-- surrounding composition and expose the children to matching.
--
-- 'freeLawRules' compiles laws with object variables and whole-arrow parameters.
-- Object matching uses the reflected free-object grammar, so variables can bind
-- compound objects without adding graph-specific instances of the structures.
-- 'compileFreeLaws' and 'simplifyFree' provide a typed round trip for binary
-- (co)product, initial and terminal object, closed structure, distributive,
-- and trace laws.
module Proarrow.Tools.HypergraphRewrite.Free
  ( NamedArrows (..)
  , Struct (NamedArrow)
  , FREE_OB
  , FreeWire
  , StructureBox
  , fromFreeWith
  , freeLawRule
  , freeLawRuleWithDirection
  , freeLawRules
  , FreeLabel
  , FreeRules
  , freeTermRule
  , freeTermRules
  , withFreeTermParameters
  , freeCompletionOptions
  , compileFreeLaws
  , FreeSimplification (..)
  , simplifyFree
  , simplifyFreeDefault
  , renderFreeRule
  , renderLearnedFreeLaws
  , ObjectVariable
  , ObjectSyntax
  , freeObjectSort
  , freeObjectVariable
  , withFreeObjectParameters
  , specialiseFreeObjectSorts
  ) where

import Control.Applicative ((<|>))
import Control.Monad (foldM, unless)
import Control.Monad.Trans.Class (lift)
import Control.Monad.Trans.State.Strict (State, StateT, evalState, get, put, runState, runStateT)
import Data.Char (isAlphaNum)
import Data.Containers.ListUtils (nubOrd)
import Data.Either (fromLeft, rights)
import Data.Functor.Identity (Identity (..))
import Data.IntMap.Strict qualified as IM
import Data.IntSet qualified as IS
import Data.Kind (Constraint, Type)
import Data.List (intercalate, stripPrefix, (!?))
import Data.Map.Strict qualified as M
import Data.Maybe (mapMaybe)
import Data.Proxy (Proxy (..))
import Data.Set qualified as S
import Data.Type.Equality ((:~:) (..), (:~~:) (..))
import GHC.TypeLits (SomeSymbol (..), Symbol, someSymbolVal)
import Type.Reflection
  ( SomeTypeRep (..)
  , TypeRep
  , Typeable
  , eqTypeRep
  , typeRep
  , typeRepKind
  , typeRepTyCon
  , withTypeable
  , pattern App
  , pattern Con'
  , pattern Fun
  )
import Type.Reflection.Unsafe (mkTrCon)
import Prelude hiding (curry, id, (**), (.))
import Prelude qualified as P

import Numeric.Natural (Natural)
import Proarrow.Category.Enriched.Thin (Discrete)
import Proarrow.Category.Instance.Free
  ( All
  , Elem (..)
  , ElemEvidence (..)
  , Embed
  , FREE (..)
  , Free (..)
  , FreeChild (..)
  , FreeObject
  , FreeObjectFormers (..)
  , HasStructure (..)
  , IsFreeOb (..)
  , StructureChild (..)
  , checkFree
  , emb
  , fromAll
  , fromAllEvidence
  , sameElem
  , structureChildren
  , withLowerOb
  )
import Proarrow.Category.Instance.OpenHypergraph
  ( Box (..)
  , OPENHG
  , SomeSort
  , Wires
  , hypergraphParts
  , unsafeOpenHypergraph
  )
import Proarrow.Category.Instance.Paths (EqGen, SomeGenerator (..))
import Proarrow.Category.Instance.Sub (SUBCAT (..))
import Proarrow.Core (Any, CAT, CategoryOf (..), Kind, Promonad ((.)), Show2, UN, type (+->))
import Proarrow.Object (SomeOf (..), someRepOf, pattern Objs)
import Proarrow.Optic.Iso ()
import Proarrow.Profunctor.Instance.Initial (InitialProfunctor)
import Proarrow.Profunctor.Representable (Rep)
import Proarrow.Tools.HypergraphRewrite
  ( CompiledRules
  , NormalisationResult (..)
  , NormalisationStatus
  , RewriteLimits (..)
  , compileRules
  , normalise
  , subgraphRule
  , withSortParameters
  )
import Proarrow.Tools.HypergraphRewrite.Completion
  ( SubgraphCompletion (..)
  , SubgraphCompletionOptions (..)
  , compareCaptureToIdentity
  , compareSubgraphSize
  , completeSubgraphs
  , subgraphBoundaryOverlaps
  , subgraphLiteralBoundaryOverlaps
  , subgraphNestedCaptureOverlaps
  , subgraphRepeatedCaptureOverlaps
  )
import Proarrow.Tools.HypergraphRewrite.Internal (Graph (..), PortGraph (..), Rule (..), rulePattern)
import Proarrow.Tools.HypergraphRewrite.Laws (Direction (..), subgraphRuleWithDirection)
import Proarrow.Tools.Laws (Equation, Labelled (..), LawBody, Laws (..), ProEquation (..), lawName, withSides)

-- | Named generators with arbitrary free-object endpoints, including compound
-- objects. Unlike 'Emb', these are not restricted to embedded base objects.
type NamedArrows :: Kind -> Constraint
class (CategoryOf k) => NamedArrows k where
  namedArrow :: (Ob (a :: k), Ob b) => String -> a ~> b

instance (NamedArrows `Elem` cs) => HasStructure cs p NamedArrows where
  data Struct NamedArrows a b where
    NamedArrow :: (Ob a, Ob b) => String -> Struct NamedArrows a b
  sameStructure (NamedArrow x) (NamedArrow y) = x P.== y
  foldStructure @f _ (NamedArrow @a @b name) = P.pure P.$ withLowerOb @f @a (withLowerOb @f @b (namedArrow name))

instance Show (Struct NamedArrows a b) where
  show (NamedArrow name) = show name

instance (NamedArrows `Elem` cs) => NamedArrows (FREE cs p) where
  namedArrow name = St (NamedArrow name) Nil

-- Discrete object shapes, restricted to those with runtime type evidence.
type data FREE_SHAPE = FO Type
instance CategoryOf FREE_SHAPE where
  type (~>) = (:~:)
  type Ob a = Any a

-- | Discrete sorts for reflected free objects.
type FREE_OB = SUBCAT (Typeable :: FREE_SHAPE -> Constraint)

-- | One wire carrying the exact source object, including its syntax category.
type FreeWire :: forall {k} {cs} {p :: CAT k} {l}. FREE cs p -> OPENHG FREE_OB l
type FreeWire a = Wires '[SUB (FO (Proxy a))]

-- | A structural operation distinguished by its signature's position in @cs@.
-- Child arrows do not participate in equality; their graph connections do.
type StructureBox :: [Kind -> Constraint] -> Type
data StructureBox cs where
  StructureBox
    :: (HasStructure ds p c, Ob a, Ob b, Typeable a, Typeable b)
    => ElemEvidence c cs -> Struct c (a :: FREE ds p) b -> [Either String Int] -> StructureBox cs

instance Eq (StructureBox cs) where
  StructureBox c s _ == StructureBox d t _ =
    case sameElem c d of
      Just Refl -> sameStructure s t
      Nothing -> False
instance Show (StructureBox cs) where
  show (StructureBox _ _ rendered) = concatMap (fromLeft "\"_\"") rendered

data Building k l = Building Int [FreeObject k] [Box l Int]

-- | Compile syntax, mapping base generators and named generators to labels.
-- Host and rule syntax must use the same @cs@ and @p@, so their reflected wire
-- sorts agree. Named generators can be mapped to parameters when compiling laws.
-- The base is discrete, and all structures must have instances on the source
-- free category.
fromFreeWith
  :: forall {k} {cs} {p :: CAT k} l (a :: FREE cs p) b
   . ( Typeable k
     , Typeable cs
     , Typeable p
     , forall (x :: k). (Ob x) => Typeable x
     , Discrete k
     , All cs (FREE cs p)
     , Show2 p
     , NamedArrows `Elem` cs
     )
  => (forall x y. (Ob x, Ob y) => p x y -> l)
  -> (String -> l)
  -> Free a b
  -> (FreeWire a :: OPENHG FREE_OB (Either (StructureBox cs) l)) ~> FreeWire b
fromFreeWith generator named =
  fst
    P.. fromFreeLabels
      (Right P.. generator)
      ( \ @c s -> case elemEvidence @c @cs of
          position | Just Refl <- sameElem position (elemEvidence @NamedArrows @cs) -> case s of
            NamedArrow name -> Right (named name)
          position -> Left (StructureBox position s (renderOperation s))
      )

-- Render references to children without expanding their syntax in the label.
renderOperation
  :: forall {k} {cs} {p :: CAT k} c (a :: FREE cs p) b
   . (HasStructure cs p c, Discrete k, All cs (FREE cs p), Show2 p, NamedArrows `Elem` cs)
  => Struct c a b -> [Either String Int]
renderOperation s =
  fromAll @c @cs @(FREE cs p) $
    template (show (evalState (foldStructure @_ @_ @_ @_ @(Rep (Embed :: k +-> FREE cs p)) placeholder s) 0))
  where
    marker = "__proarrow_child_"
    placeholder
      :: forall (x :: FREE cs p) y
       . Free x y -> State Int (Lower (Rep (Embed :: k +-> FREE cs p)) x ~> Lower (Rep (Embed :: k +-> FREE cs p)) y)
    placeholder Objs = do
      i <- get
      put (i + 1)
      pure (namedArrow (marker ++ show i))

    template text = case break (== '"') text of
      (literal, []) -> [Left literal]
      (literal, '"' : rest)
        | Just number <- stripPrefix marker rest
        , [(i, '"' : suffix)] <- reads number ->
            Left literal : Right i : template suffix
      (literal, quote : rest) -> Left (literal ++ [quote]) : template rest

fromFreeLabels
  :: forall {k} {cs} {p :: CAT k} l (a :: FREE cs p) b
   . ( Typeable k
     , Typeable cs
     , Typeable p
     , forall (x :: k). (Ob x) => Typeable x
     , Discrete k
     , All cs (FREE cs p)
     )
  => (forall x y. (Ob x, Ob y) => p x y -> l)
  -> (forall c (x :: FREE cs p) y. (HasStructure cs p c, Ob x, Ob y, Typeable x, Typeable y) => Struct c x y -> l)
  -> Free a b
  -> ((FreeWire a :: OPENHG FREE_OB l) ~> FreeWire b, [FreeObject (FREE cs p)])
fromFreeLabels generator structure term@Objs =
  withTypeableFreeOb @a $
    withTypeableFreeOb @b $
      let ((input, output), Building _ nodes boxes) = runState build (Building 0 [] [])
          objects = reverse nodes
          sorts = map (\(Some @x) -> Some @(SUB (FO (Proxy x)))) objects
      in (unsafeOpenHypergraph sorts [input] [output] (reverse boxes), objects)
  where
    build = do
      input <- fresh @a
      output <- go input term
      pure (input, output)

    fresh :: forall (x :: FREE cs p). (Ob x) => State (Building (FREE cs p) l) Int
    fresh = withTypeableFreeOb @x $ do
      Building next nodes boxes <- get
      put (Building (next + 1) (Some @x : nodes) boxes)
      pure next

    emit boxLabel inputs outputs = do
      Building next nodes boxes <- get
      put (Building next nodes (Box boxLabel inputs outputs : boxes))

    go :: forall (x :: FREE cs p) y. Int -> Free x y -> State (Building (FREE cs p) l) Int
    go input Nil = pure input
    go input (Emb p previous) = do
      mid <- go input previous
      output <- fresh @y
      emit (generator p) [mid] [output]
      pure output
    go input (St @c (s :: Struct c m y) previous) = do
      mid <- go input previous
      output <- fresh @y
      children <- traverse child (structureChildren s)
      withTypeableFreeOb @m $
        withTypeableFreeOb @y $
          emit (structure @c s) (mid : map snd children) (output : map fst children)
      pure output

    child :: StructureChild cs p -> State (Building (FREE cs p) l) (Int, Int)
    child (StructureChild (f@Objs :: Free x y)) = do
      input <- fresh @x
      output <- go input f
      pure (input, output)

type FreeGenerator :: [Kind -> Constraint] -> CAT k -> Type -> Type
data FreeGenerator cs p l where
  FreeGenerator
    :: (Typeable a, Typeable b)
    => l -> Free (a :: FREE cs p) b -> FreeGenerator cs p l

instance (Eq l) => Eq (FreeGenerator cs p l) where
  FreeGenerator l _ == FreeGenerator r _ = l == r

-- | Structure boxes, opaque names for completion, and concrete generators.
-- Use @Right (Left name)@ to represent an unknown arrow in a schematic overlap.
-- Classify these names as captures when learning a rule.
type FreeLabel :: [Kind -> Constraint] -> CAT k -> Type -> Type
type FreeLabel cs p l = Either (StructureBox cs) (Either String (FreeGenerator cs p l))

-- | Compiled laws for rewriting free syntax while preserving its generators.
type FreeRules :: Type -> [Kind -> Constraint] -> CAT k -> Type -> Type
type FreeRules key cs p l = CompiledRules key FREE_OB (FreeLabel cs p l)

-- | Compile an entire law set in its declared orientation. Reuse the result
-- across terms that share the same syntax, quiver and generator key type.
-- Named arrows used as parameters are internal to compilation.
compileFreeLaws
  :: forall laws cs {k} (p :: CAT k) l
   . ( Laws laws
     , Typeable cs
     , All cs (ObjectSyntax (NamedArrows ': cs))
     , All laws (ObjectSyntax (NamedArrows ': cs))
     , Eq l
     )
  => Either String (FreeRules String cs p l)
compileFreeLaws = freeTermRules @laws @cs >>= compileRules

-- | Compile individual laws for use with 'freeCompletionOptions'. Their
-- schematic sorts use @NamedArrows ': cs@ when configuring a custom search.
freeTermRules
  :: forall laws cs {k} (p :: CAT k) l
   . ( Laws laws
     , Typeable cs
     , All cs (ObjectSyntax (NamedArrows ': cs))
     , All laws (ObjectSyntax (NamedArrows ': cs))
     )
  => Either String [(String, Rule FREE_OB (FreeLabel cs p l))]
freeTermRules = traverse compile (laws @laws)
  where
    compile law = do
      let name = lawName law
      r <-
        subgraphRuleWithDirection @laws name LeftToRight (either (Left P.. Left) Right) $
          objectLawWith @laws @(NamedArrows ': cs) (freeTermGraph @cs)
      pure (name, withFreeTermParameters @cs r)

-- | Construct a rule from schematic free terms in the same signature used by
-- 'freeTermRules'. Named arrows stand for whole-arrow captures.
freeTermRule
  :: forall cs {k} (p :: CAT k) l (a :: ObjectSyntax (NamedArrows ': cs)) b
   . (Typeable cs, All cs (ObjectSyntax (NamedArrows ': cs)))
  => Free a b -> Free a b -> Either String (Rule FREE_OB (FreeLabel cs p l))
freeTermRule lhs rhs =
  withFreeTermParameters @cs
    <$> subgraphRule (either (Left P.. Left) Right) (freeTermGraph @cs lhs) (freeTermGraph @cs rhs)

freeTermGraph
  :: forall cs (a :: ObjectSyntax (NamedArrows ': cs)) b
   . (Typeable cs, All cs (ObjectSyntax (NamedArrows ': cs)))
  => Free a b -> (FreeWire a :: OPENHG FREE_OB (Either (StructureBox cs) String)) ~> FreeWire b
freeTermGraph = fst P.. fromFreeLabels (\case {}) classify
  where
    classify
      :: forall c (x :: ObjectSyntax (NamedArrows ': cs)) y
       . (HasStructure (NamedArrows ': cs) ObjectQuiver c, Ob x, Ob y, Typeable x, Typeable y)
      => Struct c x y -> Either (StructureBox cs) String
    classify s = case elemEvidence @c @(NamedArrows ': cs) of
      ElemHere -> case s of NamedArrow name -> Right name
      ElemThere position -> Left (StructureBox position s (renderOperation s))

-- | Instantiate a schematic rule learned from 'freeTermRules'.
withFreeTermParameters
  :: forall cs {k} {p :: CAT k} l. (Typeable cs) => Rule FREE_OB (FreeLabel cs p l) -> Rule FREE_OB (FreeLabel cs p l)
withFreeTermParameters = withSortParameters $ \patternSorts actual replacement ->
  matchObjectSortsFrom @(NamedArrows ': cs) @cs True patternSorts actual replacement
    <|> matchObjectSorts @(NamedArrows ': cs) patternSorts actual replacement

-- | Options for 'Proarrow.Tools.HypergraphRewrite.Completion.completeSubgraphs'
-- on rules from 'freeTermRules' and 'freeTermRule'. Supply the maximum number
-- of learned rules and the join depth per branch, in that order. A successful
-- result supplies compiled rules directly to 'simplifyFree'.
--
-- Searches fresh- and same-sort boundary contexts, repeated and nested
-- captures, and literal boundary extensions. The order decreases literal box
-- count without increasing use of any capture, and allows a lone capture to
-- reduce to identity. Completion is relative to these overlap templates and
-- the supplied bounds. Use record updates to override individual choices.
{-# INLINE freeCompletionOptions #-}
freeCompletionOptions
  :: forall cs {k} {p :: CAT k} l
   . (Typeable cs, Eq l)
  => Natural -> Natural -> SubgraphCompletionOptions FREE_OB (FreeLabel cs p l)
freeCompletionOptions maxRules maxDepth =
  SubgraphCompletionOptions
    { subgraphMaxRules = maxRules
    , subgraphMaxDepth = maxDepth
    , subgraphFindOverlaps = \roundNumber entries -> do
        let endpoint = freshBoundarySort @(NamedArrows ': cs) roundNumber (map snd entries)
        boundary <- subgraphBoundaryOverlaps opaque (const endpoint) entries
        repeated <- subgraphRepeatedCaptureOverlaps opaque specialise entries
        sameSortBoundary <- subgraphBoundaryOverlaps opaque P.id entries
        nested <- subgraphNestedCaptureOverlaps opaque specialise entries
        literal <- subgraphLiteralBoundaryOverlaps opaque specialise entries
        pure (boundary ++ repeated ++ sameSortBoundary ++ nested ++ literal)
    , subgraphClassify = \box -> maybe (Left box) Right (captureName box)
    , subgraphReductionOrder = \a b -> compareSubgraphSize captureName a b <> compareCaptureToIdentity captureName a b
    , subgraphPrepareLearned = withFreeTermParameters @cs
    }
  where
    opaque = Right P.. Left P.. show
    specialise = specialiseFreeObjectSorts @(NamedArrows ': cs)
    captureName (Right (Left name)) = Just name
    captureName _ = Nothing

freshBoundarySort
  :: forall (cs :: [Kind -> Constraint]) l. (Typeable cs) => Natural -> [Rule FREE_OB l] -> SomeSort FREE_OB
freshBoundarySort roundNumber rules = fresh prefix 0
  where
    prefix = "boundary" ++ show roundNumber
    used =
      S.fromList
        [ variable
        | rule <- rules
        , let PortGraph sorts _ _ = rulePattern rule
        , object <- mapMaybe objectType sorts
        , variable <- objectVariables (isObjectVariable @cs) object
        ]
    fresh name (suffix :: Natural) = case someSymbolVal name of
      SomeSymbol (_ :: Proxy symbol)
        | S.member (SomeTypeRep (typeRep @(ObjectVariable @cs symbol))) used ->
            fresh (prefix ++ "_" ++ show suffix) (suffix + 1)
        | otherwise -> freeObjectVariable @cs @symbol

-- | A term at the original type, with the reason rewriting stopped and the
-- number of rule applications and batches performed.
type FreeSimplification :: forall {k} {cs} {p :: CAT k}. FREE cs p -> FREE cs p -> Type
data FreeSimplification a b = FreeSimplification
  { simplifiedTerm :: Free a b
  , simplificationStatus :: NormalisationStatus
  , simplificationRewrites :: Natural
  , simplificationBatches :: Natural
  }

-- | Rewrite a free term under a compiled law set and rebuild its typed syntax.
-- The generator key must distinguish unequal generators at the same endpoints,
-- since it is used when testing repeated captures. The rebuilt term retains
-- the generator values themselves.
--
-- Operations with matching concrete types are rebuilt through 'foldStructure'.
-- For schematic operations, the structure supplies 'rebuildStructure'.
-- Object formers registered by the target signature supply witnesses for fresh wires.
-- Restrict a discrete base to @SUBCAT Typeable@ if its objecthood does not
-- already provide runtime type evidence.
simplifyFree
  :: forall {k} {cs} {p :: CAT k} key l (a :: FREE cs p) b
   . ( Typeable k
     , Typeable cs
     , Typeable p
     , forall (x :: k). (Ob x) => Typeable x
     , Discrete k
     , All cs (FREE cs p)
     , FreeObjectFormers cs cs p
     , Eq l
     )
  => RewriteLimits
  -> FreeRules key cs p l
  -> (forall x y. (Ob x, Ob y) => p x y -> l)
  -> Free a b
  -> Either String (FreeSimplification a b)
simplifyFree limits rules key term@Objs =
  withTypeableFreeOb @a $ withTypeableFreeOb @b $ do
    let (graph, objects) =
          fromFreeLabels (Right P.. Right P.. generator) (\ @c s -> Left (StructureBox (elemEvidence @c @cs) s [])) term
        result = normalise limits rules graph
    output <- if normalisationRewrites result == 0 then Right term else rebuildTerm objects (normalisedGraph result)
    pure
      (FreeSimplification output (normalisationStatus result) (normalisationRewrites result) (normalisationBatches result))
  where
    generator :: forall x y. (Ob x, Ob y) => p x y -> FreeGenerator cs p l
    generator p = FreeGenerator (key p) (emb p :: Free (EMB x :: FREE cs p) (EMB y))

-- | Simplify using the declared 'Laws' of the term's structure list and
-- compare generators with 'EqGen'. First try completion with up to four
-- learned rules and a join depth of two per branch. If a fork remains
-- unresolved, use the rules learned so far along with the declared laws.
-- Simplification has a budget of 1024 rewrite steps. 'simplificationStatus'
-- reports whether the result reached a normal form under the available
-- rules or used up the rewrite budget.
simplifyFreeDefault
  :: forall {k} {cs} {p :: CAT k} (a :: FREE cs p) b
   . ( Typeable k
     , Typeable cs
     , Typeable p
     , forall (x :: k). (Ob x) => Typeable x
     , Discrete k
     , All cs (FREE cs p)
     , FreeObjectFormers cs cs p
     , EqGen p
     , Laws cs
     , All cs (ObjectSyntax (NamedArrows ': cs))
     )
  => Free a b -> Either String (FreeSimplification a b)
simplifyFreeDefault term = do
  (_, completed) <- defaultFreeCompletion @cs @p @(SomeGenerator Any p)
  rules <- case completed of
    SubgraphComplete _ compiled -> Right compiled
    SubgraphIncomplete retained _ -> compileRules (zip [0 :: Int ..] retained)
  simplifyFree (RewriteLimits (Just 1024) Nothing) rules SomeGenerator term

defaultFreeCompletion
  :: forall cs {k} (p :: CAT k) l
   . (Laws cs, Typeable cs, All cs (ObjectSyntax (NamedArrows ': cs)), Eq l)
  => Either String (Int, SubgraphCompletion FREE_OB (FreeLabel cs p l))
defaultFreeCompletion = do
  seeds <- map snd <$> freeTermRules @cs @cs @p @l
  completed <- completeSubgraphs (freeCompletionOptions @cs 4 2) seeds
  pure (length seeds, completed)

-- | Show the rules learned by the same completion used by 'simplifyFreeDefault'.
-- The output is Haskell-style equational notation. Arrow variables in the
-- left side are patterns, with repeated names requiring equal matches.
renderLearnedFreeLaws
  :: forall cs
   . (Laws cs, Typeable cs, All cs (ObjectSyntax (NamedArrows ': cs)))
  => Either String [String]
renderLearnedFreeLaws = do
  (seedCount, completed) <- defaultFreeCompletion @cs @(InitialProfunctor :: CAT ()) @()
  let rules = case completed of
        SubgraphComplete retained _ -> retained
        SubgraphIncomplete retained _ -> retained
  traverse renderFreeRule (drop seedCount rules)

-- | Print a schematic free rule as a Haskell-style equation. The rule must
-- represent a free composition spine with recursively nested child arrows.
renderFreeRule :: (Show l) => Rule FREE_OB (FreeLabel cs p l) -> Either String String
renderFreeRule (SortRule _ r) = renderFreeRule r
renderFreeRule (SubgraphRule lhs@(Graph _ _ _ boxes) rhs) = do
  let captures = nubOrd [name | Box (Right name) _ _ <- boxes]
      names = M.fromList (zip captures ["f" ++ show i | i <- [0 :: Int ..]])
  l <- renderFreeRuleSide names lhs
  r <- renderFreeRuleSide names rhs
  pure (l ++ " = " ++ r)
renderFreeRule _ = Left "renderFreeRule: expected a schematic free rule"

renderFreeRuleSide
  :: (Show l)
  => M.Map String String -> Graph FREE_OB (Either (FreeLabel cs p l) String) -> Either String String
renderFreeRuleSide names (Graph _ [start] [end] boxes) = do
  (term, used) <- runStateT (renderPath end start) IS.empty
  unless (IS.size used == length boxes) invalid
  pure term
  where
    nextStep = freeSpineStep malformed boxes
    malformed = "renderFreeRule: malformed free syntax"
    invalid = Left malformed
    operand text
      | all (\c -> isAlphaNum c || c == '_') text = text
      | otherwise = "(" ++ text ++ ")"
    renderPath to from = do
      steps <- walk to from
      pure $ case reverse steps of
        [] -> "id"
        [step] -> step
        spine -> intercalate " . " (map operand spine)
    walk to from
      | from == to = pure []
      | otherwise = do
          (boxLabel, next, starts, ends) <- nextStep from
          unless (length starts == length ends) (lift invalid)
          children <- traverse (uncurry renderPath) (zip ends starts)
          step <- lift (renderBox boxLabel children)
          (step :) <$> walk to next
    renderBox (Right name) [] = maybe invalid Right (M.lookup name names)
    renderBox (Left (Right (Left name))) [] = Right ("namedArrow " ++ show name)
    renderBox (Left (Right (Right (FreeGenerator key _)))) [] = Right (show key)
    renderBox (Left (Left (StructureBox _ _ template))) children
      | IS.fromList (rights template) == IS.fromList [0 .. length children - 1] =
          concat <$> traverse (either Right (\i -> maybe invalid (Right P.. operand) (children !? i))) template
    renderBox _ _ = invalid
renderFreeRuleSide _ _ = Left "renderFreeRule: expected one input and one output"

type FreeWalk = StateT IS.IntSet (Either String)

-- Follow the unique outer input at each step. A box belongs to one spine,
-- including the spines of nested children.
freeSpineStep :: String -> [Box l Int] -> Int -> FreeWalk (l, Int, [Int], [Int])
freeSpineStep err boxes = step
  where
    byInput = IM.fromListWith (++) [(n, [(i, box)]) | (i, box@(Box _ (n : _) _)) <- zip [0 ..] boxes]
    step n = case IM.lookup n byInput of
      Just [(i, Box boxLabel (_ : ends) (next : starts))] -> do
        seen <- get
        unless (IS.notMember i seen) (lift (Left err))
        put (IS.insert i seen)
        pure (boxLabel, next, starts, ends)
      _ -> lift (Left err)

rebuildTerm
  :: forall {k} {cs} {p :: CAT k} l (a :: FREE cs p) b
   . ( Typeable k
     , Typeable cs
     , Typeable p
     , forall (x :: k). (Ob x) => Typeable x
     , Ob a
     , Ob b
     , Typeable a
     , Typeable b
     , All cs (FREE cs p)
     , FreeObjectFormers cs cs p
     , Discrete k
     )
  => [FreeObject (FREE cs p)]
  -> (FreeWire a :: OPENHG FREE_OB (FreeLabel cs p l)) ~> FreeWire b
  -> Either String (Free a b)
rebuildTerm objects diagram = case (ins, outs) of
  ([start], [end]) -> do
    (term, used) <- runStateT (path end start Nil) IS.empty
    unless (IS.size used == length boxes) (Left "simplifyFree: unused boxes")
    pure term
  _ -> Left "simplifyFree: expected one input and one output"
  where
    (sorts, ins, outs, boxes) = hypergraphParts diagram
    nodes = IM.fromDistinctAscList [(i, rep) | (i, sort) <- zip [0 ..] sorts, Just rep <- [objectType sort]]
    witnesses = foldl' addWitness M.empty objects
    nextStep = freeSpineStep malformed boxes
    malformed = "simplifyFree: malformed free syntax"
    invalid = Left malformed

    addWitness
      :: M.Map SomeTypeRep (FreeObject (FREE cs p))
      -> FreeObject (FREE cs p)
      -> M.Map SomeTypeRep (FreeObject (FREE cs p))
    addWitness known witness@(Some @x)
      | M.member rep known = known
      | otherwise = foldl' addChild (M.insert rep witness known) (freeObChildren @x)
      where
        rep = someRepOf witness
        addChild acc (Some @child) = withTypeableFreeOb @child (addWitness acc (Some @child))

    objectAt :: Int -> FreeWalk (FreeObject (FREE cs p))
    objectAt n = case IM.lookup n nodes >>= recoverObject of
      Just witness -> pure witness
      Nothing -> lift (Left "simplifyFree: no object witness for a rewritten wire")

    recoverObject :: SomeTypeRep -> Maybe (FreeObject (FREE cs p))
    recoverObject rep =
      M.lookup rep witnesses <|> recoverFreeObject @cs @cs @p recoverObject rep

    path
      :: forall (start :: FREE cs p) x y
       . (Typeable x, Typeable y)
      => Int -> Int -> Free start x -> FreeWalk (Free start y)
    path end here prefix@Objs = do
      unless (IM.lookup here nodes == Just (SomeTypeRep (typeRep @x))) (lift invalid)
      if here == end
        then case eqTypeRep (typeRep @x) (typeRep @y) of
          Just HRefl -> pure prefix
          Nothing -> lift invalid
        else do
          (operation, next, starts, ends) <- nextStep here
          Some @o <- objectAt next
          step <- rebuild @x @o operation starts ends
          path end next (step . prefix)

    rebuild
      :: forall (x :: FREE cs p) y
       . (Ob x, Ob y, Typeable x, Typeable y)
      => FreeLabel cs p l
      -> [Int]
      -> [Int]
      -> FreeWalk (Free x y)
    rebuild (Right (Right (FreeGenerator _ step))) [] [] = P.maybe (lift invalid) pure (checkFree step)
    rebuild (Left (StructureBox position operation _)) starts ends
      | length starts == length ends = do
          children <- traverse rebuildChild (zip starts ends)
          fromAllEvidence @_ @cs @(FREE cs p) position $
            P.maybe (lift invalidOperation) pure $
              restore operation children <|> rebuildStructure operation recoverObject children
    rebuild _ _ _ = lift invalidOperation

    restore
      :: forall {j} {ds} {q :: CAT j} c (src :: FREE ds q) dst (x :: FREE cs p) y
       . (HasStructure ds q c, c (FREE cs p), Ob src, Ob dst, Typeable src, Typeable dst, Typeable x, Typeable y)
      => Struct c src dst -> [FreeChild (FREE cs p)] -> Maybe (Free x y)
    restore operation children = do
      HRefl <- eqTypeRep (typeRep @src) (typeRep @x)
      HRefl <- eqTypeRep (typeRep @dst) (typeRep @y)
      (step, []) <- runStateT (foldStructure @_ @_ @_ @_ @(Rep (Embed :: k +-> FREE cs p)) child operation) children
      pure step
      where
        child
          :: forall (i :: FREE cs p) o
           . Free i o
          -> StateT
               [FreeChild (FREE cs p)]
               Maybe
               (Lower (Rep (Embed :: k +-> FREE cs p)) i ~> Lower (Rep (Embed :: k +-> FREE cs p)) o)
        child Objs = withTypeableFreeOb @i $ withTypeableFreeOb @o $ do
          FreeChild term : remaining <- get
          put remaining
          lift (checkFree term)

    rebuildChild :: (Int, Int) -> FreeWalk (FreeChild (FREE cs p))
    rebuildChild (start, end) = do
      Some @i <- objectAt start
      Some @o <- objectAt end
      FreeChild <$> path @_ @i @o end start Nil

    invalidOperation = Left "simplifyFree: cannot rebuild operation"

-- The five law objects are embedded symbolic objects. They may match any free
-- object, including a whole product or coproduct, in a concrete host syntax.
type data OBJECT_NAMES = OBJECT_NAME Symbol
instance CategoryOf OBJECT_NAMES where
  type (~>) = (:~:)
  type Ob a = Any a

type OBJECT_VARIABLES = SUBCAT (Typeable :: OBJECT_NAMES -> Constraint)
type ObjectQuiver = InitialProfunctor :: CAT OBJECT_VARIABLES

-- | Free syntax on symbolic object variables for constructing schematic rules.
type ObjectSyntax :: [Kind -> Constraint] -> Kind
type ObjectSyntax cs = FREE cs ObjectQuiver

-- | An object variable in the free syntax used to compile laws.
type ObjectVariable :: forall cs. Symbol -> ObjectSyntax cs
type ObjectVariable name = EMB (SUB (OBJECT_NAME name))

-- | A named sort variable for a schematic free diagram. Choose a name
-- distinct from other variables in the diagram when adding a new endpoint.
freeObjectVariable
  :: forall (cs :: [Kind -> Constraint]) (name :: Symbol). (Typeable cs, Typeable name) => SomeSort FREE_OB
freeObjectVariable = freeObjectSort @(ObjectVariable @cs name)

-- | The graph sort of a reflected free object.
freeObjectSort :: forall {k} {cs} {p :: CAT k} (a :: FREE cs p). (Typeable a) => SomeSort FREE_OB
freeObjectSort = objectSort (SomeTypeRep (typeRep @a))

instance Labelled (ObjectSyntax cs) where
  label _ f = f

-- | Compile a named law with object variables and whole-arrow parameters.
-- One rule handles every instantiation of its six object variables, including
-- compound objects. Repeated variables must have the same object shape. Named
-- arrows capture connected subdiagrams with their own input and output, including
-- anchored identities. Repeated names require boundary-preserving graph isomorphism;
-- substitution does not compare diagrams modulo other laws. Complete matches
-- contain at least one box, and identical replacements are skipped.
freeLawRule
  :: forall laws cs a
   . (Laws laws, Typeable cs, All cs (ObjectSyntax cs), All laws (ObjectSyntax cs), NamedArrows `Elem` cs, Eq a)
  => String -> Either String (Rule FREE_OB (Either (StructureBox cs) a))
freeLawRule name = freeLawRuleWithDirection @laws @cs name LeftToRight

-- | Like 'freeLawRule', with an explicit orientation. Arrow parameters on the
-- right must occur on the left; an unbound right-side object rejects a match.
freeLawRuleWithDirection
  :: forall laws cs a
   . (Laws laws, Typeable cs, All cs (ObjectSyntax cs), All laws (ObjectSyntax cs), NamedArrows `Elem` cs, Eq a)
  => String -> Direction -> Either String (Rule FREE_OB (Either (StructureBox cs) a))
freeLawRuleWithDirection name direction =
  withFreeObjectParameters @cs
    <$> subgraphRuleWithDirection @laws name direction (either (Left P.. Left) Right) (objectLaw @laws @cs)

-- | Give a rule on the symbolic free objects used by 'freeLawRule' the
-- same object instantiation at match time. This also applies to a rule
-- learned from an overlap of symbolic law instances.
withFreeObjectParameters
  :: forall cs a. (Typeable cs) => Rule FREE_OB (Either (StructureBox cs) a) -> Rule FREE_OB (Either (StructureBox cs) a)
withFreeObjectParameters = withSortParameters (matchObjectSorts @cs)

-- | Compile all laws with 'freeLawRule''s object and whole-arrow parameters,
-- retaining their names for a shared 'Proarrow.Tools.HypergraphRewrite.compileRules'.
--
-- >>> import Proarrow.Limit.BinaryProduct (HasBinaryProducts)
-- >>> type ProductStructures = '[NamedArrows, HasBinaryProducts]
-- >>> fmap (map fst) (freeLawRules @'[HasBinaryProducts] @ProductStructures @String)
-- Right ["fst","snd","pairing naturality","pairing the projections","pairing uniqueness"]
freeLawRules
  :: forall laws cs a
   . (Laws laws, Typeable cs, All cs (ObjectSyntax cs), All laws (ObjectSyntax cs), NamedArrows `Elem` cs, Eq a)
  => Either String [(String, Rule FREE_OB (Either (StructureBox cs) a))]
freeLawRules =
  traverse (\law -> (lawName law,) <$> freeLawRule @laws @cs (lawName law)) (laws @laws)

objectLaw
  :: forall laws cs
   . (Typeable cs, All cs (ObjectSyntax cs), All laws (ObjectSyntax cs), NamedArrows `Elem` cs)
  => LawBody laws -> Equation (OPENHG FREE_OB (Either (StructureBox cs) String))
objectLaw = objectLawWith @laws @cs (fromFreeWith (\case {}) P.id)

objectLawWith
  :: forall laws cs l
   . (NamedArrows `Elem` cs, All laws (ObjectSyntax cs))
  => (forall (a :: ObjectSyntax cs) b. Free a b -> (FreeWire a :: OPENHG FREE_OB l) ~> FreeWire b)
  -> LawBody laws
  -> Equation (OPENHG FREE_OB l)
objectLawWith convert body =
  withSides
    ( runIdentity
        ( body
            @(ObjectVariable @cs "a")
            @(ObjectVariable @cs "b")
            @(ObjectVariable @cs "c")
            @(ObjectVariable @cs "d")
            @(ObjectVariable @cs "e")
            @(ObjectVariable @cs "f")
            (\name -> Identity (namedArrow name))
        )
    )
    (\lhs rhs -> convert lhs :=: convert rhs)

objectType :: SomeSort FREE_OB -> Maybe SomeTypeRep
objectType (Some @x) = case typeRep @(UN SUB x) of
  App outer (App proxy a)
    | typeRepTyCon outer == typeRepTyCon (typeRep @(FO ()))
    , typeRepTyCon proxy == typeRepTyCon (typeRep @(Proxy ())) ->
        Just (SomeTypeRep a)
  _ -> Nothing

objectSort :: SomeTypeRep -> SomeSort FREE_OB
objectSort (SomeTypeRep (rep :: TypeRep a)) =
  withTypeable (typeRepKind rep) $ withTypeable rep $ Some @(SUB (FO (Proxy a)))

-- | Rename the inserted diagram's variables apart, then specialise the
-- receiving diagram by aligning the given pairs of node indices. Variables
-- unconstrained by those pairs remain symbolic.
specialiseFreeObjectSorts
  :: forall (cs :: [Kind -> Constraint])
   . (Typeable cs)
  => [SomeSort FREE_OB]
  -> [SomeSort FREE_OB]
  -> [(Int, Int)]
  -> Maybe ([SomeSort FREE_OB], [SomeSort FREE_OB])
specialiseFreeObjectSorts outer inner anchors = do
  outerTypes <- traverse objectType outer
  innerTypes <- traverse objectType inner
  let variables = objectVariables (isObjectVariable @cs)
      innerVariables = nubOrd (concatMap variables innerTypes)
      used = M.fromList [(v, ()) | v <- innerVariables ++ concatMap variables outerTypes]
      fresh n = case someSymbolVal ("overlap" ++ show n) of
        SomeSymbol (_ :: Proxy name) -> SomeTypeRep (typeRep @(ObjectVariable @cs name))
      renaming = M.fromList (zip innerVariables [x | n <- [0 :: Integer ..], let x = fresh n, M.notMember x used])
  renamed <- map objectSort <$> traverse (substituteType (const False) renaming) innerTypes
  from <- traverse (\(i, _) -> outer !? i) anchors
  to <- traverse (\(_, j) -> renamed !? j) anchors
  specialised <- matchObjectSortsWith @cs False from to outer
  pure (specialised, renamed)

{-# INLINE objectVariables #-}
objectVariables :: (SomeTypeRep -> Bool) -> SomeTypeRep -> [SomeTypeRep]
objectVariables isVariable = go
  where
    go x@(SomeTypeRep rep)
      | isVariable x = [x]
      | App f a <- rep = go (SomeTypeRep f) ++ go (SomeTypeRep a)
      | otherwise = []

isObjectVariable :: forall (cs :: [Kind -> Constraint]). (Typeable cs) => SomeTypeRep -> Bool
isObjectVariable template = maybe False (\head' -> Just head' == variableHead) (objectNameHead template)
  where
    variableHead = objectNameHead (SomeTypeRep (typeRep @(ObjectVariable @cs "a")))
    objectNameHead :: SomeTypeRep -> Maybe (SomeTypeRep, SomeTypeRep, SomeTypeRep)
    objectNameHead (SomeTypeRep (App outer (App sub (App name _)))) =
      Just (SomeTypeRep outer, SomeTypeRep sub, SomeTypeRep name)
    objectNameHead _ = Nothing

-- Match one-way: host objects are ground terms, even if their names happen to
-- look like variables. Kind and quiver substitutions keep every result in the
-- host's source category; the structure list must remain the same.
matchObjectSorts
  :: forall (cs :: [Kind -> Constraint])
   . (Typeable cs)
  => [SomeSort FREE_OB] -> [SomeSort FREE_OB] -> [SomeSort FREE_OB] -> Maybe [SomeSort FREE_OB]
matchObjectSorts = matchObjectSortsWith @cs True

matchObjectSortsWith
  :: forall (cs :: [Kind -> Constraint])
   . (Typeable cs)
  => Bool -> [SomeSort FREE_OB] -> [SomeSort FREE_OB] -> [SomeSort FREE_OB] -> Maybe [SomeSort FREE_OB]
matchObjectSortsWith = matchObjectSortsFrom @cs @cs

matchObjectSortsFrom
  :: forall (source :: [Kind -> Constraint]) (target :: [Kind -> Constraint])
   . (Typeable source, Typeable target)
  => Bool -> [SomeSort FREE_OB] -> [SomeSort FREE_OB] -> [SomeSort FREE_OB] -> Maybe [SomeSort FREE_OB]
matchObjectSortsFrom requireBound patterns actual replacement = do
  templates <- traverse objectType patterns
  objects <- traverse objectType actual
  rhs <- traverse objectType replacement
  unless (length templates == length objects) Nothing
  first <- case objects of
    x : _ -> Just x
    [] -> Nothing
  (hostKind, hostBase, hostQuiver) <- sourceContext first
  unless (all ((== hostKind) P.. objectKind) objects) Nothing
  let context =
        M.fromList
          [ (SomeTypeRep (typeRep @(ObjectSyntax source)), hostKind)
          , (SomeTypeRep (typeRep @OBJECT_VARIABLES), hostBase)
          , (SomeTypeRep (typeRep @ObjectQuiver), hostQuiver)
          , (SomeTypeRep (typeRep @source), SomeTypeRep (typeRep @target))
          ]
  bindings <- foldM (\env (template, object) -> unify env template object) context (zip templates objects)
  specialised <- traverse (substituteType (\t -> requireBound && isObjectVariable @source t) bindings) rhs
  unless (all ((== hostKind) P.. objectKind) specialised) Nothing
  pure (map objectSort specialised)
  where
    objectKind (SomeTypeRep rep) = SomeTypeRep (typeRepKind rep)
    sourceContext (SomeTypeRep rep) = case typeRepKind rep of
      kind@(App (App (Con' constructor [base]) structures) quiver)
        | constructor == typeRepTyCon (typeRep @(ObjectSyntax '[]))
        , SomeTypeRep structures == SomeTypeRep (typeRep @target) ->
            Just (SomeTypeRep kind, base, SomeTypeRep quiver)
      _ -> Nothing

    unify env template object
      | Just expected <- M.lookup template env = if expected == object then Just env else Nothing
      | isObjectVariable @source template = Just (M.insert template object env)
    -- Equal compound sorts can still bind variables needed by the replacement.
    unify env (SomeTypeRep (App f x)) (SomeTypeRep (App g y)) =
      unify env (SomeTypeRep f) (SomeTypeRep g) >>= \env' -> unify env' (SomeTypeRep x) (SomeTypeRep y)
    unify env (SomeTypeRep (Con' c ks)) (SomeTypeRep (Con' d ls))
      | c == d, length ks == length ls = foldM (\e (a, b) -> unify e a b) env (zip ks ls)
    unify env template object
      | template == object = Just env
      | otherwise = Nothing

substituteType :: (SomeTypeRep -> Bool) -> M.Map SomeTypeRep SomeTypeRep -> SomeTypeRep -> Maybe SomeTypeRep
substituteType reject env = substitute
  where
    substitute template
      | Just object <- M.lookup template env = Just object
      | reject template = Nothing
    substitute (SomeTypeRep (App f x)) = do
      f' <- substitute (SomeTypeRep f)
      x' <- substitute (SomeTypeRep x)
      applyType f' x'
    substitute original@(SomeTypeRep (Con' c kinds)) = do
      kinds' <- traverse substitute kinds
      -- The constructor and arity come from a compiler-produced TypeRep. Only
      -- its source-category kind arguments change; explicit applications below
      -- check their argument kinds before constructing a reflected sort.
      pure (if kinds' == kinds then original else SomeTypeRep (mkTrCon c kinds'))

applyType :: SomeTypeRep -> SomeTypeRep -> Maybe SomeTypeRep
applyType (SomeTypeRep f) (SomeTypeRep x) = case typeRepKind f of
  Fun argument result -> case eqTypeRep (typeRepKind result) (typeRep @Type) of
    Just HRefl -> case eqTypeRep argument (typeRepKind x) of
      Just HRefl -> Just (SomeTypeRep (App f x))
      Nothing -> Nothing
    Nothing -> Nothing
  _ -> Nothing
