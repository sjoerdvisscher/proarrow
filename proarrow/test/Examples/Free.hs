{- HLINT ignore "Redundant $" -}
{-# LANGUAGE LinearTypes #-}

-- | Fold a free-category pipeline through an interpretation and check that rewriting produces
-- typed terms that still fold to the expected results.
module Examples.Free where

import Data.Functor.Const (Const (..))
import Data.Kind (Type)
import Data.Maybe (isJust, isNothing)
import Data.Type.Equality qualified as Equality
import Data.Typeable (Typeable)
import Test.Falsify (Property, testFailed)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude qualified as P

import Examples.HypergraphRewrite.Absorption (canonicalAbsorptionRulesWith)
import Proarrow.Category.Enriched.Thin (Finite (..), Indexed (..))
import Proarrow.Category.Instance.Discrete (DISCRETE (..), Discrete (..))
import Proarrow.Category.Instance.Free
  ( Embed
  , FREE (..)
  , Free (..)
  , HasStructure (..)
  , Lower
  , StructureChild (..)
  , emb
  , fold
  , foldA
  , structureChildren
  )
import Proarrow.Category.Instance.OpenHypergraph (sameSort)
import Proarrow.Category.Instance.Paths (EqGen (..), SomeGenerator (..))
import Proarrow.Category.Instance.Sub (Forget, SUBCAT (..), Sub (..))
import Proarrow.Category.Monoidal (Monoidal, Premonoidal (..), SymMonoidal (..), (**))
import Proarrow.Category.Monoidal.Closed (ClosedStructures, RightClosed (..))
import Proarrow.Category.Monoidal.Distributive (Distributive (distL, distR), DistributiveStructures, distLInv)
import Proarrow.Category.Monoidal.Strength
  ( LeftTraced
  , LeftTracedStructures
  , RightTraced
  , RightTracedStructures
  , TracedMonoidal
  , TracedStructures
  , leftTrace
  , rightTrace
  , trace
  )
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (lft, rgt, (|||)), type (||))
import Proarrow.Colimit.BinaryCoproduct qualified as Coproduct
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (Any, CAT, CategoryOf (..), Promonad (..), type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts, Struct (..), fst, snd, (&&&), type (*!))
import Proarrow.Limit.Terminal (HasTerminalObject (..), Semicartesian (termToUnit))
import Proarrow.Object (pattern Objs)
import Proarrow.Profunctor.Instance.Composition (type (:.:))
import Proarrow.Profunctor.Representable (Rep, Representable (..))
import Proarrow.Testing (check, expect)
import Proarrow.Tools.HypergraphRewrite (NormalisationStatus (..), RewriteLimits (..), compileRules)
import Proarrow.Tools.HypergraphRewrite.Completion
  ( SubgraphCompletion (..)
  , completeSubgraphs
  )
import Proarrow.Tools.HypergraphRewrite.Free
  ( FreeSimplification (..)
  , NamedArrows (..)
  , ObjectVariable
  , compileFreeLaws
  , freeCompletionOptions
  , freeObjectSort
  , freeTermRule
  , freeTermRules
  , renderLearnedFreeLaws
  , simplifyFree
  , simplifyFreeDefault
  )

type data TestTy = IntTy' | StringTy' | BoolTy'

instance Indexed TestTy
instance Finite TestTy where type Objects TestTy = '[IntTy', StringTy', BoolTy']

type IntTy = D IntTy'
type StringTy = D StringTy'
data Test a b where
  Show :: Test IntTy StringTy
  Read :: Test StringTy IntTy
  Succ :: Test IntTy IntTy
  Dup :: Test StringTy StringTy
deriving stock instance P.Show (Test a b)

instance EqGen Test where
  eqGen Show Show = P.Just Equality.Refl
  eqGen Read Read = P.Just Equality.Refl
  eqGen Succ Succ = P.Just Equality.Refl
  eqGen Dup Dup = P.Just Equality.Refl
  eqGen _ _ = P.Nothing

shw :: (i :: FREE cs Test) ~> EMB IntTy %1 -> i ~> EMB StringTy
shw = Emb Show

read :: (i :: FREE cs Test) ~> EMB StringTy %1 -> i ~> EMB IntTy
read = Emb Read

succ :: (i :: FREE cs Test) ~> EMB IntTy %1 -> i ~> EMB IntTy
succ = Emb Succ

dup :: (i :: FREE cs Test) ~> EMB StringTy %1 -> i ~> EMB StringTy
dup = Emb Dup

pipeline :: (i :: FREE cs Test) ~> EMB StringTy %1 -> i ~> EMB StringTy
pipeline x = dup (shw (succ (read x)))

pipelineWithInput
  :: (HasBinaryProducts (FREE cs Test)) => (i :: FREE cs Test) ~> EMB StringTy -> i ~> (EMB StringTy *! EMB StringTy)
pipelineWithInput x = x &&& pipeline x

data family Interp :: DISCRETE TestTy +-> Type
instance FunctorForRep Interp where
  type Interp @ IntTy = P.Int
  type Interp @ StringTy = P.String
  type Interp @ (D BoolTy') = P.Bool
  fmap Refl = id

-- | Read the string as an int, increment, show it, and duplicate, alongside the untouched input.
testFold :: P.String -> (P.String, P.String)
testFold = fold @'[HasBinaryProducts] @(Rep Interp) interp (pipelineWithInput Nil)

interp :: Test x y -> Rep Interp % x ~> Rep Interp % y
interp Show = P.show
interp Read = P.read
interp Succ = P.succ
interp Dup = \s -> s P.++ s

type RewriteStructures =
  '[ HasBinaryProducts
   , HasBinaryCoproducts
   , HasTerminalObject
   , HasInitialObject
   , Monoidal
   , SymMonoidal
   , RightClosed
   , Semicartesian
   , Distributive
   , LeftTraced
   , RightTraced
   , TracedMonoidal
   ]
type RewriteTest = Sub Test :: CAT (SUBCAT Typeable)
type RewriteInterp = Rep Interp :.: Rep (Forget Typeable)
type RewriteSyntax = FREE RewriteStructures RewriteTest
type RewriteSelf = Rep (Embed :: SUBCAT Typeable +-> RewriteSyntax)
type RewriteInt = EMB (SUB IntTy) :: RewriteSyntax
type RewriteString = EMB (SUB StringTy) :: RewriteSyntax
type RewriteBool = EMB (SUB (D BoolTy')) :: RewriteSyntax
type SchematicStructures = NamedArrows ': RewriteStructures
type RewriteZero = InitialObject :: RewriteSyntax
type SchematicZero = InitialFor (ObjectVariable @SchematicStructures "a")
type InitialFor (a :: k) = InitialObject :: k

rewriteKey :: RewriteTest a b -> SomeGenerator Any Test
rewriteKey (Sub g) = SomeGenerator g

rewriteGenerators :: Free (a :: RewriteSyntax) b -> [SomeGenerator Any Test]
rewriteGenerators term = getConst (foldA @RewriteStructures @RewriteInterp (\g -> Const [rewriteKey g]) term)

rewriteFold :: Free (a :: RewriteSyntax) b -> Lower RewriteInterp a ~> Lower RewriteInterp b
rewriteFold = fold @RewriteStructures @RewriteInterp (\(Sub g) -> interp g)

structureTests :: TestTree
structureTests =
  testGroup
    "Structure traversal"
    [ testProperty "product traversal exposes both branches in order" P.$ do
        let original = Prd parse duplicate
            (names, rebuilt) = foldStructure @_ @_ @_ @_ @RewriteSelf recordChild original
        expect "visited once in order" [[SomeGenerator Read], [SomeGenerator Dup]] names
        expect
          "enumeration agrees with traversal"
          names
          [rewriteGenerators child | StructureChild child <- structureChildren original]
        expect "rebuilt generator order" [SomeGenerator Read, SomeGenerator Dup] (rewriteGenerators rebuilt)
        expect "interpreted product" (123, "123123") (rewriteFold rebuilt "123")
    , testProperty "coproduct traversal exposes both branches in order" P.$ do
        let original = Coproduct.Sum parse increment
            (names, rebuilt) = foldStructure @_ @_ @_ @_ @RewriteSelf recordChild original
            interpreted = rewriteFold rebuilt
        expect "visited once in order" [[SomeGenerator Read], [SomeGenerator Succ]] names
        expect
          "enumeration agrees with traversal"
          names
          [rewriteGenerators child | StructureChild child <- structureChildren original]
        expect "rebuilt generator order" [SomeGenerator Read, SomeGenerator Succ] (rewriteGenerators rebuilt)
        expect "interpreted coproduct" (123, 124) (interpreted (P.Left "123"), interpreted (P.Right 123))
    , testProperty "product traversal sequences effects only for children" P.$ do
        check "ignored a failing child traversal" P.$
          isNothing (foldStructure @_ @_ @_ @_ @RewriteSelf (P.const P.Nothing) (Prd parse duplicate))
        check "visited a child of a projection" P.$
          isJust (foldStructure @_ @_ @_ @_ @RewriteSelf (P.const P.Nothing) (Fst @RewriteString @RewriteInt))
    , testProperty "coproduct traversal sequences effects only for children" P.$ do
        check "ignored a failing child traversal" P.$
          isNothing (foldStructure @_ @_ @_ @_ @RewriteSelf (P.const P.Nothing) (Coproduct.Sum parse increment))
        check "visited a child of an injection" P.$
          isJust (foldStructure @_ @_ @_ @_ @RewriteSelf (P.const P.Nothing) (Coproduct.Lft @RewriteString @RewriteInt))
    , testProperty "product operations compare independently of children and sorts" P.$ do
        let pair = Prd parse duplicate
            first = Fst @RewriteString @RewriteInt
        check "pairing operation depends on child data" (sameStructure pair (Prd increment increment))
        check "different projections compare equal" (P.not (sameStructure first (Snd @RewriteString @RewriteInt)))
        check "pairing compares equal to a projection" (P.not (sameStructure pair first))
    , testProperty "coproduct operations compare independently of children and sorts" P.$ do
        let copair = Coproduct.Sum parse increment
            left = Coproduct.Lft @RewriteString @RewriteInt
        check "copairing operation depends on child data" (sameStructure copair (Coproduct.Sum increment increment))
        check "different injections compare equal" (P.not (sameStructure left (Coproduct.Rgt @RewriteString @RewriteInt)))
        check "copairing compares equal to an injection" (P.not (sameStructure copair left))
    ]
  where
    parse = emb (Sub Read) :: Free RewriteString RewriteInt
    duplicate = emb (Sub Dup) :: Free RewriteString RewriteString
    increment = emb (Sub Succ) :: Free RewriteInt RewriteInt
    recordChild :: Free (a :: RewriteSyntax) b -> ([[SomeGenerator Any Test]], Lower RewriteSelf a ~> Lower RewriteSelf b)
    recordChild child@Objs = ([rewriteGenerators child], child)

test :: TestTree
test =
  testGroup
    "Free"
    [ testProperty
        "the pipeline folds through the interpretation"
        (expect "input paired with succ-then-duplicate" ("123", "124124") (testFold "123"))
    , structureTests
    , testProperty "default simplification uses the signature's laws and generator equality" P.$ do
        let parse = emb (Sub Read) :: Free (EMB (SUB StringTy) :: FREE '[HasBinaryProducts] RewriteTest) (EMB (SUB IntTy))
            increment = emb (Sub Succ)
            format = emb (Sub Show)
            source = (increment . parse) &&& (format . parse)
        result <- P.either testFailed P.pure (simplifyFreeDefault source)
        expect "normal form" NormalForm (simplificationStatus result)
        expect "pairing shares the parse" 1 (simplificationRewrites result)
        let (generators, interpreted) =
              foldA @'[HasBinaryProducts] @RewriteInterp
                (\g@(Sub arrow) -> ([rewriteKey g], interp arrow))
                (simplifiedTerm result)
        expect "generator order" [SomeGenerator Read, SomeGenerator Succ, SomeGenerator Show] generators
        expect "fold preserves the meaning" (124, "123") (interpreted "123")
    , testProperty "default completion learns to fuse crossed product projections" P.$ do
        let increment = emb (Sub Succ) :: Free (EMB (SUB IntTy) :: FREE '[HasBinaryProducts] RewriteTest) (EMB (SUB IntTy))
            format = emb (Sub Show)
            source = (snd &&& fst) . (increment &&& format)
        result <- P.either testFailed P.pure (simplifyFreeDefault source)
        expect "normal form" NormalForm (simplificationStatus result)
        check "completion did not enable a rewrite" (simplificationRewrites result P.> 0)
        let (generators, interpreted) =
              foldA @'[HasBinaryProducts] @RewriteInterp
                (\g@(Sub arrow) -> ([rewriteKey g], interp arrow))
                (simplifiedTerm result)
        expect "generators follow the swapped outputs" [SomeGenerator Show, SomeGenerator Succ] generators
        expect "fold preserves the meaning" ("123", 124) (interpreted 123)
    , testProperty "learned product rules print as composition equations" P.$ do
        rendered <- P.either testFailed P.pure (renderLearnedFreeLaws @'[HasBinaryProducts])
        expect
          "product clauses"
          [ "((f2 . fst) &&& (f3 . snd)) . (f0 &&& f1) = (f2 . f0) &&& (f3 . f1)"
          , "((f2 . snd) &&& (f3 . fst)) . (f0 &&& f1) = (f2 . f1) &&& (f3 . f0)"
          ]
          rendered
    , testProperty "default simplification splits right feedback over a tensor" P.$ do
        let increment = emb (Sub Succ) :: Free (EMB (SUB IntTy) :: FREE RightTracedStructures RewriteTest) (EMB (SUB IntTy))
            feedback = Nil @(EMB (SUB (D BoolTy')) ** Unit)
            source = rightTrace @Free (increment ** feedback)
        result <- P.either testFailed P.pure (simplifyFreeDefault source)
        expect "normal form" NormalForm (simplificationStatus result)
        check "splitting should expose a unit trace to simplify" (simplificationRewrites result P.>= 2)
        let interpreted = fold @RightTracedStructures @RewriteInterp (\(Sub g) -> interp g) (simplifiedTerm result)
        expect "fold preserves the meaning" 41 (interpreted 40)
    , testProperty "default simplification splits left feedback over a tensor" P.$ do
        let increment = emb (Sub Succ) :: Free (EMB (SUB IntTy) :: FREE LeftTracedStructures RewriteTest) (EMB (SUB IntTy))
            feedback = Nil @(Unit ** EMB (SUB (D BoolTy')))
            source = leftTrace @Free (feedback ** increment)
        result <- P.either testFailed P.pure (simplifyFreeDefault source)
        expect "normal form" NormalForm (simplificationStatus result)
        check "splitting should expose a unit trace to simplify" (simplificationRewrites result P.>= 2)
        let interpreted = fold @LeftTracedStructures @RewriteInterp (\(Sub g) -> interp g) (simplifiedTerm result)
        expect "fold preserves the meaning" 41 (interpreted 40)
    , testProperty "product law rewriting rebuilds and folds a typed term" P.$ do
        let input = Nil @RewriteString
            parse = emb (Sub Read)
            increment = emb (Sub Succ)
            format = emb (Sub Show)
            source = input &&& ((increment . parse) &&& (format . parse))
        rules <- P.either testFailed P.pure (compileFreeLaws @'[HasBinaryProducts])
        stopped <- P.either testFailed P.pure (simplifyFree (RewriteLimits (P.Just 0) P.Nothing) rules rewriteKey source)
        expect "zero budget" RewriteLimitReached (simplificationStatus stopped)
        expect "zero budget leaves both parses" (rewriteGenerators source) (rewriteGenerators (simplifiedTerm stopped))
        simplified <- P.either testFailed P.pure (simplifyFree (RewriteLimits (P.Just 1) P.Nothing) rules rewriteKey source)
        expect "normal form" NormalForm (simplificationStatus simplified)
        expect
          "natural pairing shares the parse"
          [SomeGenerator Read, SomeGenerator Succ, SomeGenerator Show]
          (rewriteGenerators (simplifiedTerm simplified))
        let result = rewriteFold (simplifiedTerm simplified)
        expect "fold preserves the meaning" ("123", (124, "123")) (result "123")
    , testProperty "a schematic replacement can introduce a fresh product wire" P.$ do
        let f = namedArrow "f" :: ObjectVariable @SchematicStructures "a" ~> ObjectVariable @SchematicStructures "b"
            source = emb (Sub Read) :: Free RewriteString RewriteInt
        rule <- P.either testFailed P.pure (freeTermRule @RewriteStructures f (fst . (f &&& f)))
        compiled <- P.either testFailed P.pure (compileRules [("expand product", rule)])
        result <- P.either testFailed P.pure (simplifyFree (RewriteLimits (P.Just 1) P.Nothing) compiled rewriteKey source)
        expect "one expansion" 1 (simplificationRewrites result)
        expect
          "both children are rebuilt"
          [SomeGenerator Read, SomeGenerator Read]
          (rewriteGenerators (simplifiedTerm result))
        expect "fold preserves the meaning" 123 (rewriteFold (simplifiedTerm result) "123")
    , testProperty "coproduct law rewriting shares a suffix and folds both branches" P.$ do
        let parse = emb (Sub Read) :: Free RewriteString RewriteInt
            format = emb (Sub Show) :: Free RewriteInt RewriteString
            source = (format . parse) ||| (format . emb (Sub Succ))
        rules <- P.either testFailed P.pure (compileFreeLaws @'[HasBinaryCoproducts])
        simplified <- P.either testFailed P.pure (simplifyFree (RewriteLimits (P.Just 1) P.Nothing) rules rewriteKey source)
        expect "normal form" NormalForm (simplificationStatus simplified)
        expect
          "natural copairing shares the format"
          [SomeGenerator Read, SomeGenerator Succ, SomeGenerator Show]
          (rewriteGenerators (simplifiedTerm simplified))
        let result = rewriteFold (simplifiedTerm simplified)
        expect "fold preserves both branches" ("123", "124") (result (P.Left "123"), result (P.Right 123))
    , testProperty "rewriting rebuilds initial and terminal maps" P.$ do
        let increment = emb (Sub Succ) :: Free RewriteInt RewriteInt
            toTerminal = terminate . increment
            fromInitial = increment . initiate
            limit = RewriteLimits (P.Just 1) P.Nothing
        terminal <- P.either testFailed P.pure (compileFreeLaws @'[HasTerminalObject])
        initial <- P.either testFailed P.pure (compileFreeLaws @'[HasInitialObject])
        to <- P.either testFailed P.pure (simplifyFree limit terminal rewriteKey toTerminal)
        from <- P.either testFailed P.pure (simplifyFree limit initial rewriteKey fromInitial)
        expect "both are normal forms" [NormalForm, NormalForm] [simplificationStatus to, simplificationStatus from]
        expect
          "both discard the generator"
          [[], []]
          [rewriteGenerators (simplifiedTerm to), rewriteGenerators (simplifiedTerm from)]
    , testProperty "curry naturality rebuilds a tensor with independent input types" P.$ do
        let format = emb (Sub Show) :: Free RewriteInt RewriteString
            parse = emb (Sub Read) :: Free RewriteString RewriteInt
            discard = termToUnit . terminate :: Free RewriteBool (Unit :: RewriteSyntax)
            body = leftUnitor @RewriteSyntax @RewriteString
            source = (parse ^^^ format) . curry @RewriteSyntax @Unit @RewriteString body . discard
        rules <- P.either testFailed P.pure (compileFreeLaws @ClosedStructures)
        simplified <- P.either testFailed P.pure (simplifyFree (RewriteLimits (P.Just 1) P.Nothing) rules rewriteKey source)
        expect "one naturality step" 1 (simplificationRewrites simplified)
        expect "normal form" NormalForm (simplificationStatus simplified)
        let result = rewriteFold (simplifiedTerm simplified)
        expect "fold preserves the meaning" (rewriteFold source P.True 456) (result P.True 456)
    , testProperty "trace laws simplify and rebuild feedback in typed terms" P.$ do
        let increment = emb (Sub Succ) :: Free RewriteInt RewriteInt
            format = emb (Sub Show) :: Free RewriteInt RewriteString
            ident = Nil @RewriteInt
            exchange = swap @RewriteSyntax @RewriteInt @RewriteInt
            body = exchange . (increment ** ident)
            yank = rightTrace @Free @RewriteInt @RewriteInt @RewriteInt exchange
            naturality =
              rightTrace @Free @RewriteInt @RewriteInt @RewriteString ((format ** ident) . body . (increment ** ident))
            sliding = rightTrace @Free @RewriteInt @RewriteInt @RewriteInt (exchange . (ident ** increment))
            overUnit = rightTrace @Free @Unit @RewriteInt @RewriteInt (increment ** Nil @Unit)
            overTensor =
              rightTrace @Free @(RewriteBool ** Unit) @RewriteInt @RewriteInt (increment ** Nil @(RewriteBool ** Unit))
            superposing =
              rightTrace @Free @RewriteBool @((Unit :: RewriteSyntax) ** RewriteInt) @((Unit :: RewriteSyntax) ** RewriteInt)
                ( associatorInv @RewriteSyntax @Unit @RewriteInt @RewriteBool
                    . (Nil @Unit ** (increment ** Nil @RewriteBool))
                    . associator @RewriteSyntax @Unit @RewriteInt @RewriteBool
                )
            limit = RewriteLimits (P.Just 1) P.Nothing
        rules <- P.either testFailed P.pure (compileFreeLaws @TracedStructures)
        yanked <- P.either testFailed P.pure (simplifyFree limit rules rewriteKey yank)
        expect "yanking removes the trace" P.True P.$ case simplifiedTerm yanked of
          Nil -> P.True
          _ -> P.False
        let viaSwap = trace @Free @RewriteInt @RewriteInt @RewriteInt exchange
        coherent <- P.either testFailed P.pure (simplifyFree (RewriteLimits (P.Just 2) P.Nothing) rules rewriteKey viaSwap)
        expect "coherence exposes yanking" P.True P.$ case simplifiedTerm coherent of
          Nil -> P.True
          _ -> P.False
        hoisted <- P.either testFailed P.pure (simplifyFree limit rules rewriteKey naturality)
        expect "naturality hoists the output generator" P.True P.$ case simplifiedTerm hoisted of
          Emb (Sub Show) _ -> P.True
          _ -> P.False
        expect "the rebuilt loop folds with both increments" "42" (rewriteFold (simplifiedTerm hoisted) 40)
        slid <- P.either testFailed P.pure (simplifyFree limit rules rewriteKey sliding)
        expect "sliding takes one step" 1 (simplificationRewrites slid)
        expect "sliding preserves the result" 41 (rewriteFold (simplifiedTerm slid) 40)
        vanished <- P.either testFailed P.pure (simplifyFree limit rules rewriteKey overUnit)
        expect "vanishing over unit takes one step" 1 (simplificationRewrites vanished)
        expect "the trace over unit is gone" NormalForm (simplificationStatus vanished)
        expect "the body still folds to increment" 41 (rewriteFold (simplifiedTerm vanished) 40)
        split <- P.either testFailed P.pure (simplifyFree limit rules rewriteKey overTensor)
        expect "vanishing over a tensor takes one step" 1 (simplificationRewrites split)
        expect "the split exposes a trace over unit" RewriteLimitReached (simplificationStatus split)
        expect "the nested traces preserve the result" 41 (rewriteFold (simplifiedTerm split) 40)
        superposed <- P.either testFailed P.pure (simplifyFree limit rules rewriteKey superposing)
        expect "superposing takes one step" 1 (simplificationRewrites superposed)
        expect "superposing preserves the result" ((), 41) (rewriteFold (simplifiedTerm superposed) ((), 40))
    , testProperty "distributivity and curry naturality simplify a tensor over a coproduct" P.$ do
        let format = emb (Sub Show) :: Free RewriteInt RewriteString
            parse = emb (Sub Read) :: Free RewriteString RewriteInt
            distribute = distL @RewriteSyntax @Unit @RewriteInt @RewriteString
            collect = distLInv @Unit @RewriteInt @RewriteString
            choose = (format ||| Nil @RewriteString) . leftUnitor @RewriteSyntax
            discard = termToUnit . terminate
            body = leftUnitor @RewriteSyntax @RewriteString
            source = (parse ^^^ choose) . curry @RewriteSyntax @Unit @RewriteString body . discard . collect . distribute
            limit = RewriteLimits (P.Just 1) P.Nothing
        distributive <- P.either testFailed P.pure (compileFreeLaws @DistributiveStructures)
        cancelled <- P.either testFailed P.pure (simplifyFree limit distributive rewriteKey source)
        expect "one distributive cancellation" 1 (simplificationRewrites cancelled)
        expect "no more distributive rewrites" NormalForm (simplificationStatus cancelled)
        closed <- P.either testFailed P.pure (compileFreeLaws @ClosedStructures)
        -- Naturality tensors two copies of the input, each a tensor over a coproduct.
        simplified <- P.either testFailed P.pure (simplifyFree limit closed rewriteKey (simplifiedTerm cancelled))
        expect "one naturality step" 1 (simplificationRewrites simplified)
        expect "normal form" NormalForm (simplificationStatus simplified)
        let result = rewriteFold (simplifiedTerm simplified)
        expect
          "fold preserves both branches"
          (4, 45)
          (result ((), P.Left 3) ((), P.Left 4), result ((), P.Left 3) ((), P.Right "45"))
    , testProperty "the full distributive completion simplifies typed terms" P.$ do
        coproduct <- P.either testFailed P.pure (freeTermRules @'[HasBinaryCoproducts])
        initial <- P.either testFailed P.pure (freeTermRules @'[HasInitialObject])
        distributive <- P.either testFailed P.pure (freeTermRules @DistributiveStructures)
        absorption <-
          P.either testFailed P.pure P.$
            canonicalAbsorptionRulesWith @SchematicStructures
              (freeTermRule @RewriteStructures)
              (\s -> sameSort s (freeObjectSort @RewriteZero) P.|| sameSort s (freeObjectSort @SchematicZero))
              ( \s ->
                  sameSort s (freeObjectSort @(RewriteZero ** RewriteZero))
                    P.|| sameSort s (freeObjectSort @(SchematicZero ** SchematicZero))
              )
        let seeds = P.map P.snd (coproduct P.++ initial P.++ distributive) P.++ absorption
            distributeLeft = distL @RewriteSyntax @RewriteString @RewriteInt @RewriteBool
            distributeRight = distR @RewriteSyntax @RewriteInt @RewriteBool @RewriteString
            injectLeft = lft @RewriteSyntax @RewriteInt @RewriteBool
            injectRight = rgt @RewriteSyntax @RewriteInt @RewriteBool
            identity = Nil @RewriteString
        completed <- P.either testFailed P.pure (completeSubgraphs (freeCompletionOptions @RewriteStructures 9 2) seeds)
        case completed of
          SubgraphComplete rules compiled -> do
            expect "nine extra rules learned" 9 (P.length rules P.- P.length seeds)
            let checkInjection
                  :: (Ob a, Ob b, P.Eq (Lower RewriteInterp b), P.Show (Lower RewriteInterp b))
                  => P.String -> Free (a :: RewriteSyntax) b -> Lower RewriteInterp a -> Lower RewriteInterp b -> Property ()
                checkInjection name source input expected = do
                  let limit = RewriteLimits (P.Just 1) P.Nothing
                  result <- P.either (testFailed P.. ((name P.++ ": ") P.++)) P.pure (simplifyFree limit compiled rewriteKey source)
                  expect (name P.++ " takes one step") 1 (simplificationRewrites result)
                  expect (name P.++ " reaches normal form") NormalForm (simplificationStatus result)
                  expect (name P.++ " is a single structure operation") P.True P.$ case simplifiedTerm result of
                    St _ Nil -> P.True
                    _ -> P.False
                  expect (name P.++ " folds to the expected injection") expected (rewriteFold (simplifiedTerm result) input)
            -- In each source, the unused branch appears only inside a compound type.
            checkInjection "distL with lft" (distributeLeft . (identity ** injectLeft)) ("x", 4) (P.Left ("x", 4))
            checkInjection "distL with rgt" (distributeLeft . (identity ** injectRight)) ("x", P.True) (P.Right ("x", P.True))
            checkInjection "distR with lft" (distributeRight . (injectLeft ** identity)) (4, "x") (P.Left (4, "x"))
            checkInjection "distR with rgt" (distributeRight . (injectRight ** identity)) (P.True, "x") (P.Right (P.True, "x"))
            let right = leftUnitor @RewriteSyntax @RewriteZero
                distribute = distL @RewriteSyntax @Unit @RewriteInt @RewriteZero
                input =
                  (distribute . (Nil @Unit ** lft @RewriteSyntax @RewriteInt @RewriteZero) . (Nil @Unit ** emb (Sub Succ)))
                    ||| (distribute . (Nil @Unit ** rgt @RewriteSyntax @RewriteInt @RewriteZero))
                source =
                  ( lft @RewriteSyntax @(Unit ** RewriteInt) @RewriteBool
                      ||| ( initiate @RewriteSyntax @((Unit ** RewriteInt) || RewriteBool)
                              . right
                              . (Nil @Unit ** initiate @RewriteSyntax @RewriteZero)
                          )
                  )
                    . input
            result <-
              P.either
                testFailed
                P.pure
                (simplifyFree (RewriteLimits (P.Just 12) P.Nothing) compiled rewriteKey source)
            expect "the mixed expression reaches normal form" NormalForm (simplificationStatus result)
            expect "the inhabited branch preserves the increment before injection" (P.Left ((), 5)) P.$
              rewriteFold (simplifiedTerm result) (P.Left ((), 4))
          _ -> testFailed "expected distributive completion to finish"
    ]
