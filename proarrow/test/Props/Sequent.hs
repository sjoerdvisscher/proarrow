{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Binding, effects and index notation in "Proarrow.Tools.Sequent".
module Props.Sequent (test) where

import Data.Bool (bool)
import Data.Type.Nat (Nat (..), Nat2, Nat3)
import Data.Vec.Lazy (Vec (..))
import Proarrow.Category.Instance.Kleisli (Kleisli (..))
import Props.Sequent.Dual qualified as Dual
import Props.Sequent.Effects qualified as Effects
import Props.Sequent.Feedback qualified as Feedback
import Props.Sequent.Ports qualified as Ports
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, mappend, mempty, (**), (.))
import Prelude qualified as P

import Proarrow.Category.Enriched.Dagger (DaggerProfunctor (..))
import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.FinRel (FINREL (..))
import Proarrow.Category.Instance.Mat (Mat (..), MatK (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal, MonoidalProfunctor (..), Premonoidal (..))
import Proarrow.Category.Monoidal.Closed qualified as Closed
import Proarrow.Category.Monoidal.Dialogue (Dialogue (doubleNegInv), Pole (..), dualityCounitSA)
import Proarrow.Category.Monoidal.Hypergraph (cap, cup)
import Proarrow.Core (CAT, CategoryOf (..), Promonad (..), obj)
import Proarrow.Monoid (Comonoid (..), Monoid (..))
import Proarrow.Profunctor.Instance.HaskValue (HaskValue (..))
import Proarrow.Profunctor.Instance.Pairing (fromPole, toPole)
import Proarrow.Profunctor.Instance.Product ((:*:) (..))
import Proarrow.Profunctor.Representable (Representable (index))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Testing (check, expect, genNamed)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent
  ( Dn
  , SYN (..)
  , delta
  , runSqt
  , runSqt1
  , sumOver
  , (*^)
  , (-$)
  , (-<)
  , (^*)
  , type F
  , type G
  )
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples (hadamardT, matMulT, traceIdxT)
import Proarrow.Tools.Sequent.Internal.Sequent (Judgement (..))
import Props.FinRel ()
import Props.Mat ()

type F2 = FR (S (S Z))
type F3 = FR (S (S (S Z)))
type F4 = FR (S (S (S (S Z))))

type M2 = M Nat2 :: MatK Int
type M3 = M Nat3 :: MatK Int

-- | The transpose in index notation: the entry at @j@ and @i@ is the entry of @f@ at @i@ and @j@.
transposeT :: Mat M2 M3 -> Mat M3 M2
transposeT f = Sqt.runSqt1 \j -> sumOver @(F M2) \i -> delta (Sqt.liftExpr f i) j *^ i

-- Constants need no copying structure, even when used more than once.
constantPairT :: forall {k} (b :: k). (Monoidal k, Ob b) => (Unit ~> b) -> Unit ~> b ** b
constantPairT c = runSqt @I @(F b :** F b) \() -> Sqt.assemble @_ @Sqt.P (c, c)

constantResultT :: forall {k} (b :: k). (Monoidal k, Ob b) => (Unit ~> b) -> Unit ~> b
constantResultT c = runSqt @I @(F b) \() -> Sqt.assemble @_ @Sqt.P c

type NumV = F (C Int :: CPS Int)

type Logged = (HaskValue [String] :*: Cps) :: CAT (CPS Int)

runLogged :: (Sqt.Env g ~ C a) => Sqt.Expr @Logged sc d g (G (C (() -> Int))) -> a -> ([String], Int)
runLogged (Sequent m) x = case m of HaskValue events :*: f -> (events, unCps f x ())

-- Keep the effect and feedback examples in separate compilation units.
-- Compiling them together can exhaust GHC 9.10's heap in CI.
test :: TestTree
test = testGroup "Sequent" ([Dual.test, Ports.test] ++ bindings ++ Effects.tests ++ Feedback.tests ++ applications)

-- Keep the ignored input visible in the unit pattern test.
{- HLINT ignore bindings "Use const" -}
bindings :: [TestTree]
bindings =
  [ testProperty "nested runners allocate independent ports at the same depths" $ do
      let program = runSqt @(F Bool) @(F Bool :** F Bool) \x -> Sqt.do
            y <- not -< x
            let inner = runSqt1 @Bool @Bool \z -> Sqt.do
                  w <- not -< z
                  Sqt.recast @(F Bool) @(F Bool) w
            (y, inner -< y)
      expect "inner input comes from the explicit application" (True, False) (program False)
  , testProperty "ordinary Sequent interprets both shifts by identity" $ do
      let suspend = runSqt @(F Int) @(Sqt.Thunk (F Int)) \x -> Sqt.thunk (Sqt.give x)
          resume = runSqt @(Sqt.Thunk (F Int)) @(Sqt.Thunk (F Int)) \m -> Sqt.thunk Sqt.do
            x <- Sqt.force m
            Sqt.give ((+ 1) -< x)
      expect "suspend" 42 (suspend 42)
      expect "resume" 43 (resume 42)
  , testProperty "explicit unit binds run in written order" $ do
      let run = Sqt.toPole @(Sqt.Thunk I :** Sqt.Thunk I :** Dn I) @(Dn (I :: Sqt.DialogueForm (CPS Int) Sqt.N)) \((m, n), k) -> Sqt.thunk Sqt.do
            () <- Sqt.force m
            () <- Sqt.force n
            Sqt.force k
          first k = k () + 1
          second k = k () * 2
      expect "first wraps second" 7 (unCps run ((first, second), const 3) ())
      expect "first can skip the rest" 9 (unCps run ((const 9, second), const 3) ())
  , testProperty "computation abstraction preserves a captured value and a negative output" $ do
      let p :: Pole @(CPS Int) (C (Int, (Int, Int))) (OP (C Int))
          p = Pole (Cps (\((x, (y, z)), k) () -> x - y + z * k))
          fun = Sqt.runExpr @NumV @(Sqt.Consumer (NumV :** NumV) :** Sqt.Consumer NumV) \x ->
            Sqt.lamC @(NumV :** NumV) \(y, z) -> Sqt.liftExpr @(Sqt.Consumer NumV) p (x, (y, z))
          app = Sqt.runExpr @(NumV :** (NumV :** NumV)) @(Sqt.Consumer NumV) \(x, (y, z)) ->
            Sqt.applyC (Sqt.liftExpr @(Sqt.Consumer (NumV :** NumV) :** Sqt.Consumer NumV) fun x) (y, z)
      input@(x, yz) <- genNamed @(Int, (Int, Int)) "input"
      k <- genNamed @Int "output"
      let expected = unCps (index p) input k
      expect "move the pair" expected (unCps (index fun) x (yz, k))
      expect "supply the pair" expected (unCps (index app) input k)
  , testProperty "giving a value is the universal element of the pole" $ do
      let wire :: Pole @(CPS Int) (C Int) (OP (C (Int -> Int)))
          wire = Sqt.runExpr @(F (C Int)) Sqt.give
          applied = Sqt.runExpr @NumV \x -> Sqt.liftExpr @(Up NumV) wire x
          viaTerm = Sqt.toPole @(F (C Int :: CPS Int)) @(Sqt.Thunk (F (C Int))) \n -> Sqt.thunk (Sqt.give n)
          viaProc :: Reader (OP (C Bool :: CPS Int)) (C Int) (C ((Int -> Int) -> Int))
          viaProc = KP.proc @(F (C Int)) @(F (C ((Int -> Int) -> Int))) \n -> Sqt.liftExpr @(F _) viaTerm n
      x <- genNamed @Int "input"
      expect "dialogue wire" (unCps (index wire) x (+ 1)) (unCps viaTerm x (+ 1))
      case viaProc of
        Reader f -> expect "pure embedding" (x + 1) (unCps f (False, x) (+ 1))
      expect "command application" (unCps (index wire) x (+ 1)) (unCps (index applied) x (+ 1))
      expect "identity wire" (x + 1) (unCps (index wire) x (+ 1))
      expect "pairing round trip" (x + 1) (unCps (index (toPole (fromPole wire))) x (+ 1))
  , testProperty "a pole computation can finish a reader action" $ do
      let bump :: Reader (OP (C Bool :: CPS Int)) (C Int) (C Int)
          bump = Reader (Cps (\(flag, n) -> bool n (n + 1) flag))
          mixed :: Reader (OP (C Bool :: CPS Int)) (C Int) (C ((Int -> Int) -> Int))
          mixed = KP.proc @(F (C Int)) @(F (C ((Int -> Int) -> Int))) \n -> Sqt.do
            m <- Kleisli bump -$ n
            Sqt.liftExpr @(F (C ((Int -> Int) -> Int))) (doubleNegInv @_ @(C Int)) m
      x <- genNamed @Int "input"
      case mixed of
        Reader f -> do
          expect "unchanged" (2 * x) (unCps f (False, x) (* 2))
          expect "incremented" (2 * (x + 1)) (unCps f (True, x) (* 2))
  , testProperty "tensoring the consumer first preserves the log order" $ do
      let t :: Sqt.Expr @Logged () 2 '[ '(0, F (C Int))] (G (C Int))
          t = Sequent (HaskValue ["term"] :*: Cps (+ 1))
          k :: Sqt.Expr @Logged () 2 '[ '(1, F (C Int))] (G (C (Int -> Int)))
          k = Sequent (HaskValue ["coterm"] :*: Cps (\y x -> x - y))
      x <- genNamed @Int "x"
      y <- genNamed @Int "y"
      expect
        "consumer first"
        (["coterm", "term"], x + 1 - y)
        (runLogged (Sqt.liftExpr @(G _) (dualityCounitSA @(C Int)) (k Sqt.** t)) (x, y))
  , testProperty "a suspended computation cuts against its continuation" $ do
      let t :: Sqt.Expr @Logged () 1 '[ '(0, F (C Int))] (G (C ((Int -> Int) -> Int)))
          t = Sequent (HaskValue ["computation"] :*: Cps (\x reply -> reply (x + 1)))
          k :: Sqt.Expr @Logged () 1 '[] (G (C (Int -> Int)))
          k = Sequent (HaskValue ["continuation"] :*: Cps (\() n -> 2 * n))
      x <- genNamed @Int "x"
      let stored :: Sqt.Expr @Pole () 1 (Sqt.Local 0 (F (C Int :: CPS Int))) (Sqt.Thunk (F (C Int)))
          stored = Sequent (Cps (\n k1 -> k1 (n + 1)))
          reply :: Sqt.Expr @Pole () 1 '[] (Sqt.Covalue (Up (F (C Int :: CPS Int))))
          reply = Sequent (Cps (\() n -> 2 * n))
          command :: Sqt.Expr @Pole () 1 (Sqt.Local 0 (F (C Int :: CPS Int))) (I :: Sqt.DialogueForm (CPS Int) Sqt.N)
          command = Sqt.cutN (Sqt.force stored) reply
      case command of
        Sequent f -> expect "stored wire" (2 * (x + 1)) (unCps (index f) x ())
      expect
        "apply"
        (["computation", "continuation"], 2 * (x + 1))
        (runLogged (Sqt.liftExpr @(G _) (dualityCounitSA @(C (Int -> Int))) (t Sqt.** k)) x)
  , testProperty "expressions and coexpressions compose the same three arrows" $ do
      let forward = Sqt.runExpr @(F Int) @(G Int) \x ->
            Sqt.liftExpr @(G Int) (subtract 3) $
              Sqt.liftExpr @(G Int) (* 2) $
                Sqt.liftExpr @(F Int) (+ 1) x
          backward = Sqt.runCoexpr @(F Int) @(G Int) \k ->
            Sqt.liftCoexpr @(F Int) (+ 1) $
              Sqt.liftCoexpr @(F Int) (* 2) $
                Sqt.liftCoexpr @(G Int) (subtract 3) k
      x <- genNamed @Int "x"
      expect "forward" ((x + 1) * 2 - 3) (forward x)
      expect "backward" (forward x) (backward x)
  , testProperty "polarised patterns exchange values and handle unit boundaries" $ do
      let exchange :: (Int, Bool) -> (Bool, Int)
          exchange = Sqt.runExpr @(F Int :** F Bool) \(n, b) -> (b, n)
          source :: () -> Int
          source = Sqt.runExpr @I @_ @(->) \() -> Sqt.liftExpr @(F Int) (const 42) ()
          sink :: Int -> ()
          sink = Sqt.runExpr @(F Int) \_ -> ()
      expect "exchange" (True, 7) (exchange (7, True))
      expect "unit input" 42 (source ())
      expect "unit output" () (sink 7)
  , testProperty "polarised patterns support nesting and structural weakening" $ do
      let nested :: ((Int, Char), Bool) -> (Bool, (Char, Int))
          nested = Sqt.runExpr @((F Int :** F Char) :** F Bool) \((n, c), b) ->
            (b, (c, n))
          weaken :: (Int, Bool) -> Int
          weaken = Sqt.runExpr @(F Int :** F Bool) P.fst
      expect "nested" (True, ('x', 7)) (nested ((7, 'x'), True))
      expect "discard input" 7 (weaken (7, True))
  ]

-- An unused summed index tests the counit.
{- HLINT ignore applications "Use const" -}
applications :: [TestTree]
applications =
  [ testGroup
      "FinRel"
      [ testProperty "application of a lifted exponential agrees with uncurrying" $ do
          f <- genNamed @((F2 ** F3) ~> F4) "f"
          let curried = Closed.curry @_ @F2 @F3 @F4 f
              actual = Sqt.runSqt @(F F2 :** F F3) @(F F4) \(x, y) -> (curried -< x) Sqt.! y
          expect "apply lifted function" f actual
      , testProperty "computation functions agree with the star-autonomous exponential" $ do
          f <- genNamed @((F2 ** F3) ~> F4) "f"
          let fun = Sqt.runExpr @(F F2) @(Sqt.Consumer (F F3) :** Up (F F4)) @Pole \x ->
                Sqt.lamC @(F F3) \y -> Sqt.give (Sqt.liftExpr @(F F4) f (x, y))
              app = Sqt.runExpr @(F F2 :** F F3) @(Up (F F4)) \(x, y) ->
                Sqt.applyC (Sqt.liftExpr @(Sqt.Consumer (F F3) :** Up (F F4)) fun x) y
          expect "currySA" (Closed.curry @_ @F2 @F3 @F4 f) (index fun)
          expect "application" (doubleNegInv @_ @F4 . f) (index app)
      , testProperty "arrow application assembles tensor inputs" $ do
          f <- genNamed @(F2 ~> F3) "f"
          g <- genNamed @(F3 ~> F4) "g"
          let actual = runSqt @(F F2 :** F F3) @(F (F3 ** F4)) \(x, y) ->
                (f ** g) -< (x, y)
          expect "tensor application" (f ** g) actual
          expect "term application" f (runSqt1 (\x -> f -< x))
          expect "computation application" f (runSqt1 (\x -> f -$ x))
          let pipeline = runSqt1 \x -> Sqt.do
                y <- f -< x
                g -< y
          expect "inferred intermediate result" (g . f) pipeline
      , testProperty "arrow application accepts the empty tuple as the unit" $ do
          f <- genNamed @(Unit @FINREL ~> F2) "f"
          scalar <- genNamed @(Unit @FINREL ~> Unit @FINREL) "scalar"
          expect "empty tuple input" f (runSqt @I @(F F2) (\() -> f -$ ()))
          expect "scalar input" scalar (runSqt @I @(F (Unit @FINREL)) (\() -> scalar -$ ()))
      , testProperty "tuple bodies recursively convert their components" $ do
          c <- genNamed @(Unit @FINREL ~> F3) "c"
          expect "empty tuple body" (obj @(Unit @FINREL)) (runSqt @I @I (\() -> ()))
          expect
            "nested tuple body"
            ((obj @F2 ** (rightUnitorInv . c)) . rightUnitorInv)
            (runSqt @(F F2) @(F F2 :** (F F3 :** I)) (,(c, ())))
      , testProperty "constant arrows mix with variables without unit applications" $ do
          c <- genNamed @(Unit @FINREL ~> F3) "c"
          f <- genNamed @((F2 ** F3) ~> F4) "f"
          expect
            "constant argument"
            (f . (obj @F2 ** c) . rightUnitorInv)
            (runSqt1 @F2 @F4 (\x -> f -< (x, c)))
          expect "constant body" c (constantResultT c)
          expect "independent constant tensor" ((c ** c) . leftUnitorInv) (constantPairT c)
          expect
            "tuple with constant"
            ((obj @F2 ** c) . rightUnitorInv)
            (runSqt @(F F2) @(F F2 :** F F3) (,c))
      , testProperty "arrow application accepts empty tuples nested with variables" $ do
          f <- genNamed @(((Unit @FINREL ** F2) ** Unit @FINREL) ~> F3) "f"
          let actual = runSqt @(F F2) @(F F3) \x -> f -< (((), x), ())
          expect "nested unit inputs" (f . rightUnitorInv . leftUnitorInv) actual
      , testProperty "arrow application binds tensor results" $ do
          f <- genNamed @(F2 ~> (F2 ** F3)) "f"
          g <- genNamed @(F2 ~> F4) "g"
          h <- genNamed @(F3 ~> F2) "h"
          let actual = runSqt @(F F2) \z -> Sqt.do
                (x, y) <- f -< z
                u <- g -< x
                v <- h -< y
                (u, v)
          expect "process both components" ((g ** h) . f) actual
      , testProperty "matrix multiplication is composition (2, 3, 4)" $ do
          f <- genNamed @(F2 ~> F3) "f"
          g <- genNamed @(F3 ~> F4) "g"
          check "differs from g . f" (matMulT f g == g . f)
      , testProperty "the trace is the cap after the cup (3)" $ do
          f <- genNamed @(F3 ~> F3) "f"
          check "differs" (traceIdxT f == cap @F3 . (f ** obj @F3) . cup @F3)
      , testProperty "the entrywise product is mappend after the two after comult (2, 3)" $ do
          f <- genNamed @(F2 ~> F3) "f"
          g <- genNamed @(F2 ~> F3) "g"
          check "differs" (hadamardT f g == mappend @F3 . (f ** g) . comult @F2)
      , testProperty "an index used twice from a sum is the cup (3)" $
          check "differs from cup" (Sqt.runSqt @I @(F F3 :** F F3) (\() -> sumOver @(F F3) \j -> j Sqt.** j) == cup @F3)
      , testProperty "an unused summed index is the counit after the unit (3)" $
          check "differs" (Sqt.runSqt @I @I (\() -> sumOver @(F F3) \_ -> ()) == counit @F3 . mempty @F3)
      ]
  , testGroup
      "Mat Int"
      [ testProperty "embedded unit results act as scalars on either side" $ do
          s <- genNamed @((Unit :: MatK Int) ~> Unit) "scalar"
          f <- genNamed @(M2 ~> M3) "f"
          let left = Sqt.runSqt1 \x -> s *^ Sqt.liftExpr @(F _) f x
              right = Sqt.runSqt1 \x -> Sqt.liftExpr @(F _) f x ^* s
          expect "left scalar" (unMat (leftUnitor . (s ** f) . leftUnitorInv)) (unMat left)
          expect "right scalar" (unMat (rightUnitor . (f ** s) . rightUnitorInv)) (unMat right)
      , testProperty "matrix multiplication is composition (2, 3, 2)" $ do
          f <- genNamed @(M2 ~> M3) "f"
          g <- genNamed @(M3 ~> M2) "g"
          check "differs from g . f" (unMat (matMulT f g) == unMat (g . f))
      , testProperty "the trace is the sum of the diagonal (3)" $ do
          f <- genNamed @(M3 ~> M3) "f"
          check "differs from cap . (f ** id) . cup" (unMat (traceIdxT f) == unMat (cap @M3 . (f ** obj @M3) . cup @M3))
      , testProperty "the trace of the identity is the dimension (3)" $
          check "not 3" (unMat (traceIdxT (obj @M3)) == ((3 ::: VNil) ::: VNil))
      , testProperty "the transpose is the dagger (2, 3)" $ do
          f <- genNamed @(M2 ~> M3) "f"
          check "differs from dagger" (unMat (transposeT f) == unMat (dagger f))
      , testProperty "the entrywise product is mappend after the two after comult (2, 3)" $ do
          f <- genNamed @(M2 ~> M3) "f"
          g <- genNamed @(M2 ~> M3) "g"
          check "differs" (unMat (hadamardT f g) == unMat (mappend @M3 . (f ** g) . comult @M2))
      ]
  ]
