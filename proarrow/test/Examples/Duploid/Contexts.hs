{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}

-- | How much of ordinary SMC can we recover by choosing an adjunction?
module Examples.Duploid.Contexts where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Examples.Duploid.Adjunction qualified as Free
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal)
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.Strength (Freyd)
import Proarrow.Core (CAT, CategoryOf (..))
import Proarrow.Profunctor.Instance.Costar (unCostar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted (Plain)
import Proarrow.Profunctor.Representable (Representable)
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.Writer (Writer (..))
import Proarrow.Testing (expect)
import Proarrow.Tools.SMC (SYN (..), Up, (-$), (-<), type F, type G)
import Proarrow.Tools.SMC qualified as S
import Proarrow.Tools.SMC.Examples (Bit, BitState, flipBit)
import Proarrow.Tools.SMC.Internal.Sequent (Expr, reindexTerm)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude (Bool (..), Either, String, const, not, snd, ($))

type Suspended = S.Thunk Bit
type Input = '[ '(0, Suspended)]

-- The same context over Hask and Hask, with two different interpretations.
plain :: S.Env (Input :: S.Context (Plain (->))) :~: Bool
plain = Refl

state :: S.Env (Input :: S.Context (Plain BitState)) :~: (Bool -> (Bool, Bool))
state = Refl

-- Down after up stores the computation returned by the chosen adjunction.
freeShift :: S.V @(Plain (Free.Command s)) (Shift (Shift (F a))) :~: Free.Thunk (Free.Return a)
freeShift = Refl

-- State keeps the ordinary Hask connectives on the negative side.
stateWith :: S.C @(Plain BitState) (Atom a :&& Atom b) :~: (a, b)
stateWith = Refl

statePlus :: S.C @(Plain BitState) (Atom a :|| Atom b) :~: Either a b
statePlus = Refl

stateFunction :: S.C @(Plain BitState) (G a :-> G b) :~: (a -> b)
stateFunction = Refl

statePar :: S.C @(Plain BitState) (G a :** S.Bottom) :~: (a, ())
statePar = Refl

-- Even the context of a dialogue term can contain an explicit negation.
dialogue :: forall {k} (a :: k). S.Env @(Plain Pole) '[ '(0, Negate (Negate (F a)))] :~: a
dialogue = Refl

carryPure
  :: forall {k} (a :: k) b c
   . (SymMonoidal k, Ob a, Ob b, Ob c) => (a ~> b) -> (b ~> a) -> a ** c ~> a ** c
carryPure f g = S.toSMC @(F a :** F c) @(F a :** F c) \(x, z) -> S.do
  y <- f -$ x
  w <- g -$ y
  (w, z)

type ReadBit = Reader (OP Bool) :: CAT Type

-- Both the feedback path and the result keep their thunk formulas.
-- Only the continuation forces the returned computation.
throughFeedback :: Bool -> Bool
throughFeedback = S.procId @Bit @Bit \x -> S.do
  rec (answer, later) <- S.give @(S.ViaForget Id) @(Suspended :** Suspended) (later, S.thunk (S.give x))
  S.force answer

-- Even with a computation category, a positive result is a pure arrow.
swapBits :: (Bool, Bool) -> (Bool, Bool)
swapBits = unId $ S.runExpr @(S.ViaForget ReadBit) @(Bit :** Bit) \(x, y) -> (y, x)

-- A variable of thunk type is a function from the reader environment.
resume :: S.Restricted (S.ViaForget ReadBit) (Bool -> Bool) Bool
resume = S.runExpr @(S.ViaForget ReadBit) @Suspended S.force

resumeProc :: ReadBit (Bool -> Bool) Bool
resumeProc = S.proc @Suspended @Bit S.force

-- Passing a thunk to a wire exposes its underlying reader function.
applyReader :: ReadBit (Bool -> Bool) Bool
applyReader = S.proc @Suspended @Bit \k -> Reader (\(b, f) -> f b) S.-< k

-- Quantify only the use depth. The binder id and formula stay fixed.
newtype Variable n a = Variable (forall d. Expr d (S.Local n a) a)

variable :: Expr d (S.Local n a) a -> Variable n a
variable k = Variable (reindexTerm k)

pattern Var :: (forall d. Expr d (S.Local n a) a) -> Expr depth (S.Local n a) a
pattern Var k <- (variable -> Variable k)
{-# COMPLETE Var #-}

-- State has the same category on both sides of the adjunction.
exchangeBit :: BitState Bool (Bool, Bool)
exchangeBit = S.unPlain $ S.runExpr @(Plain BitState) @Bit @(Up Bit) \x -> S.liftExpr @(Up Bit) (S.plain swapState) x
  where
    swapState :: BitState Bool (Bool, Bool)
    swapState = Costar \(s, b) -> (b, s)

-- The inner block still gets its starting depth from thunk.
storeTwice :: (Bool -> (Bool, Bool)) -> Bool -> (Bool, (Bool, Bool))
storeTwice = unId $ S.runExpr @(Plain BitState) @Suspended \(Var k) ->
  S.thunk
    ( S.do
        x <- S.force k
        y <- S.force k
        (x, y)
    )

-- The same suspended input occurs in both contexts of the tensor.
copyThunk :: S.Restricted (S.ViaForget ReadBit) (Bool -> Bool) (Bool, Bool)
copyThunk = S.runExpr @(S.ViaForget ReadBit) @Suspended \k -> S.do
  (f, g) <- (k, k)
  x <- S.force f
  y <- S.force g
  (x, y)

-- Use an open variable across an effectful bind, then return a tensor.
keep :: S.Expr @(S.ViaForget ReadBit) 2 (S.Local 0 Bit) Bit -> S.TermP ReadBit 1 (S.Local 0 Bit) (Bit :** Bit)
keep x = S.do
  y <- ask
  (x, y)

ask :: S.TermP ReadBit d '[] Bit
ask = S.operation (S.ViaForget readBit)

readBit :: ReadBit () Bool
readBit = Reader \(b, ()) -> b

ordinary :: ReadBit Bool (Bool, Bool)
ordinary = S.proc @Bit @(Bit :** Bit) \x -> S.do
  y <- readBit
  (y, x)

native :: ReadBit Bool (Bool, Bool)
native = S.proc @Bit @(Bit :** Bit) \x -> S.do
  y <- ask
  z <- (Reader snd :: ReadBit Bool Bool) -< x
  (y, z)

-- Finish a constant bind with an explicit return.
mixed :: ReadBit Bool (Bool, Bool)
mixed = S.proc @Bit @(F (Bool, Bool)) \x -> S.do
  y <- readBit
  S.give (y, x)

-- The tensor remains visible to the pattern, even though its two
-- components have the same object interpretation as an embedded pair.
exchange :: S.Restricted (S.ViaForget ReadBit) Bool (Bool, Bool)
exchange = S.runExpr @(S.ViaForget ReadBit) @Bit \input -> S.do
  (x, y) <- keep input
  (y, x)

type Log = Writer [String]
type Inputs = ((Bool, Bool), ((), Bool))

tick :: String -> Log Bool Bool
tick label = Writer (\b -> ([label], not b))

finish :: Log Inputs Inputs
finish = Writer (["finish"],)

right :: Log () Bool
right = Writer (\() -> (["right"], True))

rightT :: S.TermP Log d '[] Bit
rightT = right -< ()

bareOrder, nativeOrder :: Log Bool Inputs
bareOrder = S.proc @Bit @(F Inputs) \x -> S.do
  r <- right
  l <- tick "left" -< x
  finish -< ((l, x), ((), r))
nativeOrder = S.proc @Bit @(F Inputs) \x -> S.do
  r <- rightT
  l <- tick "left" -< x
  finish -< ((l, x), ((), r))

type Triple = ((Bool, Bool), Bool)

bareTriple, nativeTriple, nativeTuple :: Log Bool Triple
bareTriple = S.proc @Bit @(Bit :** Bit :** Bit) \x -> S.do
  z <- tick "last" -< x
  y <- right
  (y, x, z)
nativeTriple = S.proc @Bit @(Bit :** Bit :** Bit) \x -> S.do
  z <- tick "last" -< x
  y <- rightT
  (y, x, z)
nativeTuple = S.proc @Bit @(F Triple) \x -> S.do
  z <- tick "last" -< x
  y <- right
  S.give (y, x, z)

-- Strength suffices to pair the computations. Representability lets us
-- suspend the pair, which also needs evidence for the tensor object.
suspendedPair
  :: forall (p :: CAT Type)
   . (Freyd p, Representable p)
  => p Bool Bool -> p Bool Bool -> p Bool (Bool, Bool)
suspendedPair f g = S.proc @Bit @(Bit :** Bit) \x -> S.do
  m <- S.thunk (S.assemble (f -< x, g -< x))
  (y, z) <- S.force m
  (z, y)

test :: TestTree
test =
  testGroup
    "Contexts over an adjunction"
    [ testProperty "hom actions compose and carry a free input" $
        expect "carried bit" (False, True) (carryPure @Bool @Bool @Bool (const True) not (False, True))
    , testProperty "recursive feedback preserves suspended computations" $
        expect "force after feedback" [False, True] [throughFeedback False, throughFeedback True]
    , testProperty "bare constants and explicit actions sequence effects before applying a pure tuple" $
        case (bareOrder, nativeOrder) of
          (Writer f, Writer g) -> do
            expect "bind order" (["right", "left", "finish"], ((False, True), ((), True))) (g True)
            expect "same as a bare constant" (f False) (g False)
    , testProperty "Kleisli arguments and results share tuple construction" $
        case (bareTriple, nativeTriple, nativeTuple) of
          (Writer f, Writer g, Writer h) -> do
            expect "body" (f True) (g True)
            expect "argument" (f False) (h False)
    , testProperty "binding a computation once shares its result" $ do
        let once, twice :: Log () (Bool, Bool)
            once = S.proc @I @(Bit :** Bit) \() -> S.do
              x <- right
              (x, x)
            twice = S.proc @I @(F (Bool, Bool)) \() -> S.do
              x <- right
              y <- right
              S.give (x, y)
        case (once, twice) of
          (Writer f, Writer g) -> do
            expect "once" (["right"], (True, True)) (f ())
            expect "twice" (["right", "right"], (True, True)) (g ())
    , testProperty "an argument can include a pure constant and six components" $ do
        let six :: Log Bool (((((Bool, Bool), ()), Bool), Bool), Bool)
            six = S.proc @Bit @(F (((((Bool, Bool), ()), Bool), Bool), Bool)) \x -> S.do
              z <- tick "last" -< x
              y <- right
              S.give (x, y, (), (\() -> False) :: () -> Bool, z, x)
        case six of
          Writer f -> expect "six" (["last", "right"], (((((True, True), ()), False), False), True)) (f True)
    , testProperty "a suspended tuple runs left to right even when its results are swapped" $
        case suspendedPair (tick "left") (Writer (["right"],)) of
          Writer f -> expect "order and result" (["left", "right"], (False, True)) (f False)
    , testProperty "an explicit tensor runs before the continuation" $ do
        let program :: Log Bool (Bool, Bool)
            program = S.proc @Bit @(Bit :** Bit) \x -> S.do
              (y, z) <- (tick "left" -< x) S.** (right -< ())
              w <- tick "after" -< y
              (z, w)
        case program of
          Writer f -> expect "order and result" (["left", "right", "after"], (True, False)) (f False)
    , testProperty "a value used as an argument survives a bind" $ do
        let program :: Log Bool ((Bool, Bool), (Bool, Bool))
            program = S.proc @Bit @((Bit :** Bit) :** F (Bool, Bool)) \x -> S.do
              y <- tick "first" -< x
              r <- right
              z <- S.give (x, r)
              w <- tick "second" -< x
              (w, y, z)
        case program of
          Writer f -> expect "reuse" (["first", "right", "second"], ((False, False), (True, True))) (f True)
    , testProperty "a positive tensor result compiles to a pure arrow" $
        expect "swap" (True, False) (swapBits (False, True))
    , testProperty "an embedded negative result needs no Up shift" $
        case S.runExpr @(S.ViaForget ReadBit) @I @(G Bool) (\() -> S.operation (S.ViaForget readBit)) of
          S.ViaForget (Reader f) -> expect "read" True (f (True, ()))
    , testProperty "a suspended computation in the context reads the environment" $
        case (resume, resumeProc, applyReader) of
          (S.ViaForget (Reader f), Reader g, Reader h) -> do
            expect "force" False (f (True, not))
            expect "wire application" (f (True, not)) (h (True, not))
            expect "proc interprets the thunk in the reader" (f (False, not)) (g (False, not))
    , testProperty "adjunction application can exchange the state with an input" $
        expect "swap" (True, False) (unCostar exchangeBit (False, True))
    , testProperty "a bare arrow binds at the shifted unit of the state model" $ do
        let flipState :: (Bool, ()) -> (Bool, Bool)
            flipState (s, ()) = (not s, s)
            run = S.unPlain $ S.runExpr @(Plain BitState) @I @(Up (Bit :** Bit)) \() -> S.do
              x <- Id flipState
              y <- Id flipState
              (x, y)
        expect "observe both states" (False, (False, True)) (unCostar run (False, ()))
    , testProperty "a variable can be forced at successive depths inside a thunk" $
        expect "flip twice" (False, (False, True)) (storeTwice (S.runClosed flipBit ()) False)
    , testProperty "merging contexts copies the suspended reader" $
        case copyThunk of
          S.ViaForget (Reader f) -> expect "copy" (False, False) (f (True, not))
    , testProperty "a Kleisli bind carries the free input across an action" $
        case S.runExpr @(S.ViaForget ReadBit) @Bit keep of
          S.ViaForget (Reader f) -> expect "pair" (False, True) (f (True, False))
    , testProperty "a Kleisli tensor can be matched before returning" $
        case exchange of
          S.ViaForget (Reader f) -> expect "exchange" (True, False) (f (True, False))
    , testProperty "the Kleisli and ordinary programs agree on every input" $
        case (exchange, ordinary, mixed, native) of
          (S.ViaForget (Reader f), Reader g, Reader h, Reader i) -> do
            let table k = [k (r, x) | r <- [False, True], x <- [False, True]]
            expect "truth table" (table g) (table f)
            expect "mixed" (table g) (table h)
            expect "native" (table g) (table i)
    ]
