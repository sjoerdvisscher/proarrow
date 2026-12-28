{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | How much of ordinary Sequent can we recover by choosing an adjunction?
module Examples.Duploid.Contexts where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Examples.Duploid.Adjunction qualified as Free
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..), KleisliForget (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal)
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.Strength (Freyd)
import Proarrow.Core (CAT, CategoryOf (..))
import Proarrow.Profunctor.Instance.Costar (unCostar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Representable (Representable)
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.Writer (Writer (..))
import Proarrow.Testing (expect)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent (SYN (..), (-$), (-<), type F, type G, type (:&&))
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples (Bit, BitState, flipBit)
import Proarrow.Tools.Sequent.Internal.Sequent (Expr, reindexTerm)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude (Bool (..), Either, String, const, not, snd, ($))

type Suspended = Sqt.Thunk Bit
type Input = '[ '(0, Suspended)]

-- The same context over Hask and Hask, with two different interpretations.
plain :: Sqt.Env (Input :: Sqt.Context (->)) :~: Bool
plain = Refl

state :: Sqt.Env (Input :: Sqt.Context BitState) :~: (Bool -> (Bool, Bool))
state = Refl

-- Down after up stores the computation returned by the chosen adjunction.
freeShift :: Sqt.V @(Free.Command s) (Dn (Up (F a))) :~: Free.Thunk (Free.Return a)
freeShift = Refl

-- State keeps the ordinary Hask connectives on the negative side.
stateWith :: Sqt.C @BitState (Atom a :&& Atom b) :~: (a, b)
stateWith = Refl

statePlus :: Sqt.C @BitState (Atom a :|| Atom b) :~: Either a b
statePlus = Refl

stateFunction :: Sqt.C @BitState (G a :-> G b) :~: (a -> b)
stateFunction = Refl

statePar :: Sqt.C @BitState (G a :** I) :~: (a, ())
statePar = Refl

-- Even the context of a dialogue term can contain an explicit negation.
dialogue :: forall {k} (a :: k). Sqt.Env @Pole '[ '(0, CoNeg (Neg (F a)))] :~: a
dialogue = Refl

carryPure
  :: forall {k} (a :: k) b c
   . (SymMonoidal k, Ob a, Ob b, Ob c) => (a ~> b) -> (b ~> a) -> a ** c ~> a ** c
carryPure f g = Sqt.runSqt @(F a :** F c) @(F a :** F c) \(x, z) -> Sqt.do
  y <- f -$ x
  w <- g -$ y
  (w, z)

type ReadBit = Reader (OP Bool) :: CAT Type

-- Both the feedback path and the result keep their thunk formulas.
-- Only the continuation forces the returned computation.
throughFeedback :: Bool -> Bool
throughFeedback = Sqt.procId @Bit @Bit \x -> Sqt.do
  rec (answer, later) <- Sqt.give @Id @(Suspended :** Suspended) (later, Sqt.thunk (Sqt.give x))
  Sqt.force answer

-- Even with a computation category, a positive result is a pure arrow.
swapBits :: (Bool, Bool) -> (Bool, Bool)
swapBits = Sqt.runExpr @(KleisliForget ReadBit) @(Bit :** Bit) \(x, y) -> (y, x)

-- A variable of thunk type is a function from the reader environment.
resume :: KleisliForget ReadBit (Bool -> Bool) (KL Bool)
resume = Sqt.runExpr @(KleisliForget ReadBit) @Suspended Sqt.force

resumeProc :: ReadBit (Bool -> Bool) Bool
resumeProc = KP.proc @Suspended @Bit Sqt.force

-- Passing a thunk to a wire exposes its underlying reader function.
applyReader :: ReadBit (Bool -> Bool) Bool
applyReader = KP.proc @Suspended @Bit \k -> Kleisli (Reader (\(b, f) -> f b)) Sqt.-< k

-- Quantify only the use depth. The binder id and formula stay fixed.
newtype Variable sc n a = Variable (forall d. Expr sc d (Sqt.Local n a) a)

variable :: Expr sc d (Sqt.Local n a) a -> Variable sc n a
variable k = Variable (reindexTerm k)

pattern Var :: (forall d. Expr sc d (Sqt.Local n a) a) -> Expr sc depth (Sqt.Local n a) a
pattern Var k <- (variable -> Variable k)
{-# COMPLETE Var #-}

-- State has the same category on both sides of the adjunction.
exchangeBit :: BitState Bool (Bool, Bool)
exchangeBit = Sqt.runExpr @BitState @Bit @(Up Bit) \x -> Sqt.liftExpr @(Up Bit) swapState x
  where
    swapState :: BitState Bool (Bool, Bool)
    swapState = Costar \(s, b) -> (b, s)

-- The inner block still gets its starting depth from thunk.
storeTwice :: (Bool -> (Bool, Bool)) -> Bool -> (Bool, (Bool, Bool))
storeTwice = Sqt.runExpr @BitState @Suspended \(Var k) ->
  Sqt.thunk
    ( Sqt.do
        x <- Sqt.force k
        y <- Sqt.force k
        (x, y)
    )

-- The same suspended input occurs in both contexts of the tensor.
copyThunk :: KleisliForget ReadBit (Bool -> Bool) (KL (Bool, Bool))
copyThunk = Sqt.runExpr @(KleisliForget ReadBit) @Suspended \k -> Sqt.do
  (f, g) <- (k, k)
  x <- Sqt.force f
  y <- Sqt.force g
  (x, y)

-- Use an open variable across an effectful bind, then return a tensor.
keep
  :: Sqt.Expr @(KleisliForget ReadBit) sc 2 (Sqt.Local 0 Bit) Bit -> KP.TermP ReadBit sc 1 (Sqt.Local 0 Bit) (Bit :** Bit)
keep x = Sqt.do
  y <- ask
  (x, y)

ask :: KP.TermP ReadBit sc d '[] Bit
ask = Sqt.operation (KleisliForget readBit)

readBit :: ReadBit () Bool
readBit = Reader \(b, ()) -> b

ordinary :: ReadBit Bool (Bool, Bool)
ordinary = KP.proc @Bit @(Bit :** Bit) \x -> Sqt.do
  y <- Kleisli readBit
  (y, x)

native :: ReadBit Bool (Bool, Bool)
native = KP.proc @Bit @(Bit :** Bit) \x -> Sqt.do
  y <- ask
  z <- Kleisli (Reader snd :: ReadBit Bool Bool) -< x
  (y, z)

-- Finish a constant bind with an explicit return.
mixed :: ReadBit Bool (Bool, Bool)
mixed = KP.proc @Bit @(F (Bool, Bool)) \x -> Sqt.do
  y <- Kleisli readBit
  Sqt.give (y, x)

-- The tensor remains visible to the pattern, even though its two
-- components have the same object interpretation as an embedded pair.
exchange :: KleisliForget ReadBit Bool (KL (Bool, Bool))
exchange = Sqt.runExpr @(KleisliForget ReadBit) @Bit \input -> Sqt.do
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

rightT :: KP.TermP Log sc d '[] Bit
rightT = Kleisli right -< ()

bareOrder, nativeOrder :: Log Bool Inputs
bareOrder = KP.proc @Bit @(F Inputs) \x -> Sqt.do
  r <- Kleisli right
  l <- Kleisli (tick "left") -< x
  Kleisli finish -< ((l, x), ((), r))
nativeOrder = KP.proc @Bit @(F Inputs) \x -> Sqt.do
  r <- rightT
  l <- Kleisli (tick "left") -< x
  Kleisli finish -< ((l, x), ((), r))

type Triple = ((Bool, Bool), Bool)

bareTriple, nativeTriple, nativeTuple :: Log Bool Triple
bareTriple = KP.proc @Bit @(Bit :** Bit :** Bit) \x -> Sqt.do
  z <- Kleisli (tick "last") -< x
  y <- Kleisli right
  (y, x, z)
nativeTriple = KP.proc @Bit @(Bit :** Bit :** Bit) \x -> Sqt.do
  z <- Kleisli (tick "last") -< x
  y <- rightT
  (y, x, z)
nativeTuple = KP.proc @Bit @(F Triple) \x -> Sqt.do
  z <- Kleisli (tick "last") -< x
  y <- Kleisli right
  Sqt.give (y, x, z)

-- Strength suffices to pair the computations. Representability lets us
-- suspend the pair, which also needs evidence for the tensor object.
suspendedPair
  :: forall (p :: CAT Type)
   . (Freyd p, Representable p)
  => p Bool Bool -> p Bool Bool -> p Bool (Bool, Bool)
suspendedPair f g = KP.proc @Bit @(Bit :** Bit) \ @sc x -> Sqt.do
  m <-
    Sqt.thunk (reindexTerm ((Kleisli f -< x) Sqt.** (Kleisli g -< x)) :: KP.TermP p sc 1 (Sqt.Local 0 Bit) (Bit :** Bit))
  (y, z) <- Sqt.force m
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
            once = KP.proc @I @(Bit :** Bit) \() -> Sqt.do
              x <- Kleisli right
              (x, x)
            twice = KP.proc @I @(F (Bool, Bool)) \() -> Sqt.do
              x <- Kleisli right
              y <- Kleisli right
              Sqt.give (x, y)
        case (once, twice) of
          (Writer f, Writer g) -> do
            expect "once" (["right"], (True, True)) (f ())
            expect "twice" (["right", "right"], (True, True)) (g ())
    , testProperty "an argument can include a pure constant and six components" $ do
        let six :: Log Bool (((((Bool, Bool), ()), Bool), Bool), Bool)
            six = KP.proc @Bit @(F (((((Bool, Bool), ()), Bool), Bool), Bool)) \x -> Sqt.do
              z <- Kleisli (tick "last") -< x
              y <- Kleisli right
              Sqt.give (x, y, (), (\() -> False) :: () -> Bool, z, x)
        case six of
          Writer f -> expect "six" (["last", "right"], (((((True, True), ()), False), False), True)) (f True)
    , testProperty "a suspended tuple runs left to right even when its results are swapped" $
        case suspendedPair (tick "left") (Writer (["right"],)) of
          Writer f -> expect "order and result" (["left", "right"], (False, True)) (f False)
    , testProperty "an explicit tensor runs before the continuation" $ do
        let program :: Log Bool (Bool, Bool)
            program = KP.proc @Bit @(Bit :** Bit) \x -> Sqt.do
              (y, z) <- (Kleisli (tick "left") -< x) Sqt.** (Kleisli right -< ())
              w <- Kleisli (tick "after") -< y
              (z, w)
        case program of
          Writer f -> expect "order and result" (["left", "right", "after"], (True, False)) (f False)
    , testProperty "a value used as an argument survives a bind" $ do
        let program :: Log Bool ((Bool, Bool), (Bool, Bool))
            program = KP.proc @Bit @((Bit :** Bit) :** F (Bool, Bool)) \x -> Sqt.do
              y <- Kleisli (tick "first") -< x
              r <- Kleisli right
              z <- Sqt.give (x, r)
              w <- Kleisli (tick "second") -< x
              (w, y, z)
        case program of
          Writer f -> expect "reuse" (["first", "right", "second"], ((False, False), (True, True))) (f True)
    , testProperty "a positive tensor result compiles to a pure arrow" $
        expect "swap" (True, False) (swapBits (False, True))
    , testProperty "an embedded negative result needs no Up shift" $
        case Sqt.runExpr @(KleisliForget ReadBit) @I @(G (KL Bool)) (\() -> Sqt.operation (KleisliForget readBit)) of
          KleisliForget (Reader f) -> expect "read" True (f (True, ()))
    , testProperty "a suspended computation in the context reads the environment" $
        case (resume, resumeProc, applyReader) of
          (KleisliForget (Reader f), Reader g, Reader h) -> do
            expect "force" False (f (True, not))
            expect "wire application" (f (True, not)) (h (True, not))
            expect "proc interprets the thunk in the reader" (f (False, not)) (g (False, not))
    , testProperty "adjunction application can exchange the state with an input" $
        expect "swap" (True, False) (unCostar exchangeBit (False, True))
    , testProperty "a bare arrow binds at the shifted unit of the state model" $ do
        let flipState :: (Bool, ()) -> (Bool, Bool)
            flipState (s, ()) = (not s, s)
            run = Sqt.runExpr @BitState @I @(Up (Bit :** Bit)) \() -> Sqt.do
              x <- flipState
              y <- flipState
              (x, y)
        expect "observe both states" (False, (False, True)) (unCostar run (False, ()))
    , testProperty "a variable can be forced at successive depths inside a thunk" $
        expect "flip twice" (False, (False, True)) (storeTwice (Sqt.runClosed flipBit ()) False)
    , testProperty "merging contexts copies the suspended reader" $
        case copyThunk of
          KleisliForget (Reader f) -> expect "copy" (False, False) (f (True, not))
    , testProperty "a Kleisli bind carries the free input across an action" $
        case Sqt.runExpr @(KleisliForget ReadBit) @Bit keep of
          KleisliForget (Reader f) -> expect "pair" (False, True) (f (True, False))
    , testProperty "a Kleisli tensor can be matched before returning" $
        case exchange of
          KleisliForget (Reader f) -> expect "exchange" (True, False) (f (True, False))
    , testProperty "the Kleisli and ordinary programs agree on every input" $
        case (exchange, ordinary, mixed, native) of
          (KleisliForget (Reader f), Reader g, Reader h, Reader i) -> do
            let table k = [k (r, x) | r <- [False, True], x <- [False, True]]
            expect "truth table" (table g) (table f)
            expect "mixed" (table g) (table h)
            expect "native" (table g) (table i)
    ]
