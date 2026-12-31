{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | Binding, effects and index notation in "Proarrow.Tools.Sequent".
module Props.Sequent (test) where

import Control.Arrow qualified as A
import Control.Monad.Fix (MonadFix)
import Data.Bifunctor qualified as B
import Data.Bool (bool)
import Data.Kind (Type)
import Data.Type.Nat (Nat (..), Nat2, Nat3)
import Data.Vec.Lazy (Vec (..))
import Proarrow.Category.Instance.Kleisli (Kleisli (..), KleisliForget (..))
import Props.Sequent.Dual qualified as Dual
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
import Proarrow.Core (CAT, CategoryOf (..), Profunctor, Promonad (..), obj)
import Proarrow.Functor (Prelude (..))
import Proarrow.Monoid (Comonoid (..), Monoid (..))
import Proarrow.Profunctor.Instance.Arrow (Arr (..))
import Proarrow.Profunctor.Instance.HaskValue (HaskValue (..))
import Proarrow.Profunctor.Instance.Pairing (fromPole, toPole)
import Proarrow.Profunctor.Instance.Product ((:*:) (..))
import Proarrow.Profunctor.Instance.Star (unStar, pattern Star)
import Proarrow.Profunctor.Representable (Representable (index))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Testing (check, expect, genNamed)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent
  ( Dn
  , SYN (..)
  , delta
  , ifThenElse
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

-- The target promonad can remain abstract when lifting a base-category constant.
pureConstantT
  :: forall {sc} {k} (p :: CAT k) (b :: k) d
   . (Promonad p) => (Unit ~> b) -> KP.TermP p sc d '[] (F b)
pureConstantT = Sqt.give

-- Reuse both the input and a bound value across later binds, then mix all their depths.
reuseAcrossBindsT
  :: (A.Arrow arr)
  => arr Int Int
  -> arr Int Int
  -> arr (Int, Int) Int
  -> arr Int ((Int, Int), (Int, Int))
reuseAcrossBindsT first second combine = unArr $ KP.proc @(F Int) @(F ((Int, Int), (Int, Int))) \n -> Sqt.do
  x <- Kleisli (Arr first) -$ n
  y <- Kleisli (Arr second) -$ x
  z <- Kleisli (Arr combine) -$ (x, n)
  ((n, x), (y, z))

injectLeftT :: (A.Arrow arr) => arr Int Int -> arr Int (Either Int Bool)
injectLeftT f = unArr $ KP.proc @(F Int) @(F Int :|| F Bool) \x -> Sqt.do
  y <- Kleisli (Arr f) -$ x
  Sqt.inl @_ @(F Bool) y

injectRightT :: (A.Arrow arr) => arr Bool Bool -> arr Bool (Either Int Bool)
injectRightT f = unArr $ KP.proc @(F Bool) @(F Int :|| F Bool) \x -> Sqt.do
  y <- Kleisli (Arr f) -$ x
  Sqt.inr @(F Int) y

-- The signature checks that feedback needs ArrowLoop without ArrowApply or ArrowChoice.
arrowLoopT
  :: (A.ArrowLoop arr)
  => arr Int Int
  -> arr (Int, [Int]) (Int, [Int])
  -> arr Int Int
  -> arr Int Int
arrowLoopT before body after = unArr $ KP.proc @(F Int) @(F Int) \n -> Sqt.do
  x <- Kleisli (Arr before) -$ n
  y <- Sqt.loop @(F [Int]) @(F Int) \u -> Kleisli (Arr body) -$ (x, u)
  Kleisli (Arr after) -$ y

arrowRecT
  :: (A.ArrowLoop arr)
  => arr Int Int
  -> arr (Int, [Int]) (Int, [Int])
  -> arr Int Int
  -> arr Int Int
arrowRecT before body after = unArr $ KP.proc @(F Int) @(F Int) \n -> Sqt.do
  x <- Kleisli (Arr before) -$ n
  rec (y, u) <- Kleisli (Arr body) -$ (x, u)
  Kleisli (Arr after) -$ y

arrowRecCopyT :: (A.ArrowLoop arr) => arr (Int, [Int]) ([Int], [Int]) -> arr Int ([Int], [Int])
arrowRecCopyT body = unArr $ KP.proc @(F Int) @(F ([Int], [Int])) \n -> Sqt.do
  rec (ys, u) <- Kleisli (Arr body) -$ (n, u)
  B.second (take 3) -< (ys, u)

arrowRecDropT :: (A.ArrowLoop arr) => arr (Int, [Int]) (Int, [Int]) -> arr Int [Int]
arrowRecDropT body = unArr $ KP.proc @(F Int) @(F [Int]) \n -> Sqt.do
  rec (_ignored, u) <- Kleisli (Arr body) -$ (n, u)
  take 3 -< u

arrowRecDiscardT :: (A.ArrowLoop arr) => arr Int Int -> arr Int () -> arr Int ()
arrowRecDiscardT body after = unArr $ KP.proc @(F Int) @(F ()) \n -> Sqt.do
  rec _ignored <- Kleisli (Arr body) -$ n
  Kleisli (Arr after) -$ n

starLoopT
  :: (MonadFix m)
  => (Int -> m Int)
  -> ((Int, [Int]) -> m (Int, [Int]))
  -> (Int -> m Int)
  -> Int
  -> m Int
starLoopT before body after =
  unPrelude
    . unStar
      ( KP.proc @(F Int) @(F Int) \n -> Sqt.do
          x <- Kleisli (Star (Prelude . before)) -$ n
          y <- Sqt.loop @(F [Int]) @(F Int) \u -> Kleisli (Star (Prelude . body)) -$ (x, u)
          Kleisli (Star (Prelude . after)) -$ y
      )

starRecT
  :: (MonadFix m)
  => (Int -> m Int)
  -> ((Int, [Int]) -> m (Int, [Int]))
  -> (Int -> m Int)
  -> Int
  -> m Int
starRecT before body after =
  unPrelude
    . unStar
      ( KP.proc @(F Int) @(F Int) \n -> Sqt.do
          x <- Kleisli (Star (Prelude . before)) -$ n
          rec (y, u) <- Kleisli (Star (Prelude . body)) -$ (x, u)
          Kleisli (Star (Prelude . after)) -$ y
      )

type NumV = F (C Int :: CPS Int)

type Logged = (HaskValue [String] :*: Cps) :: CAT (CPS Int)

runLogged :: (Sqt.Env g ~ C a) => Sqt.Expr @Logged sc d g (G (C (() -> Int))) -> a -> ([String], Int)
runLogged (Sequent m) x = case m of HaskValue events :*: f -> (events, unCps f x ())

closed :: p Unit b -> KP.TermP p sc d '[] (F b)
closed f = Sqt.operation (KleisliForget f)

-- `\_ -> ()` binds a summed index that is not used, which is what is tested.
{- HLINT ignore test "Use const" -}
test :: TestTree
test =
  testGroup
    "Sequent"
    [ Dual.test
    , Ports.test
    , testProperty "nested runners allocate independent ports at the same depths" $ do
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
            fun = Sqt.runExpr @Pole @NumV @(Sqt.Consumer (NumV :** NumV) :** Sqt.Consumer NumV) \x ->
              Sqt.lamC @(NumV :** NumV) \(y, z) -> Sqt.liftExpr @(Sqt.Consumer NumV) p (x, (y, z))
            app = Sqt.runExpr @Pole @(NumV :** (NumV :** NumV)) @(Sqt.Consumer NumV) \(x, (y, z)) ->
              Sqt.applyC (Sqt.liftExpr @(Sqt.Consumer (NumV :** NumV) :** Sqt.Consumer NumV) fun x) (y, z)
        input@(x, yz) <- genNamed @(Int, (Int, Int)) "input"
        k <- genNamed @Int "output"
        let expected = unCps (index p) input k
        expect "move the pair" expected (unCps (index fun) x (yz, k))
        expect "supply the pair" expected (unCps (index app) input k)
    , testProperty "giving a value is the universal element of the pole" $ do
        let wire :: Pole @(CPS Int) (C Int) (OP (C (Int -> Int)))
            wire = Sqt.runExpr @Pole @(F (C Int)) Sqt.give
            applied = Sqt.runExpr @Pole @NumV \x -> Sqt.liftExpr @(Up NumV) wire x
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
        let forward = Sqt.runExpr @(->) @(F Int) @(G Int) \x ->
              Sqt.liftExpr @(G Int) (subtract 3) $
                Sqt.liftExpr @(G Int) (* 2) $
                  Sqt.liftExpr @(F Int) (+ 1) x
            backward = Sqt.runCoexpr @(->) @(F Int) @(G Int) \k ->
              Sqt.liftCoexpr @(F Int) (+ 1) $
                Sqt.liftCoexpr @(F Int) (* 2) $
                  Sqt.liftCoexpr @(G Int) (subtract 3) k
        x <- genNamed @Int "x"
        expect "forward" ((x + 1) * 2 - 3) (forward x)
        expect "backward" (forward x) (backward x)
    , testProperty "polarised patterns exchange values and handle unit boundaries" $ do
        let exchange :: (Int, Bool) -> (Bool, Int)
            exchange = Sqt.runExpr @(->) @(F Int :** F Bool) \(n, b) -> (b, n)
            source :: () -> Int
            source = Sqt.runExpr @(->) @I \() -> Sqt.liftExpr @(F Int) (const 42) ()
            sink :: Int -> ()
            sink = Sqt.runExpr @(->) @(F Int) \_ -> ()
        expect "exchange" (True, 7) (exchange (7, True))
        expect "unit input" 42 (source ())
        expect "unit output" () (sink 7)
    , testProperty "polarised patterns support nesting and structural weakening" $ do
        let nested :: ((Int, Char), Bool) -> (Bool, (Char, Int))
            nested = Sqt.runExpr @(->) @((F Int :** F Char) :** F Bool) \((n, c), b) ->
              (b, (c, n))
            weaken :: (Int, Bool) -> Int
            weaken = Sqt.runExpr @(->) @(F Int :** F Bool) P.fst
        expect "nested" (True, ('x', 7)) (nested ((7, 'x'), True))
        expect "discard input" 7 (weaken (7, True))
    , testProperty "reuse across binds preserves variable identities and runs each effect once" $ do
        n <- genNamed @Int "input"
        let first = A.Kleisli (\x -> (["first"], x + 1))
            second = A.Kleisli (\x -> (["second"], x * 2))
            combine = A.Kleisli (\(x, input) -> (["combine"], x - input))
            run :: Int -> ([String], ((Int, Int), (Int, Int)))
            run = A.runKleisli (reuseAcrossBindsT first second combine)
        expect "values and effects" (["first", "second", "combine"], ((n, n + 1), (2 * (n + 1), 1))) (run n)
    , testProperty "inputs and bound wires stay pure in an effectful proc" $ do
        let step :: (Profunctor p) => Sqt.Expr @(p :: Sqt.Model c Type) sc d g (F Int) -> Sqt.Expr @p sc d g (F Int)
            step x = (+ 1) Sqt.-< x
            action = Arr (A.Kleisli (\x -> (["run"], (x, x + 10))))
            run :: Int -> ([String], (Int, Int))
            run = A.runKleisli $ unArr $ KP.proc @(F Int) @(F (Int, Int)) \input -> Sqt.do
              (x, y) <- Kleisli action -$ step input
              z <- step x
              Kleisli (Arr (A.Kleisli (["finish"],))) -$ (step z, step y)
        expect "values and effects" (["run", "finish"], (4, 13)) (run 1)
    , testProperty "constant occurrences run independently and a bound constant runs once" $ do
        let c = Arr (A.Kleisli (\() -> (["constant"], 7 :: Int)))
            lastConstant = Arr (A.Kleisli (\() -> (["last"], 9 :: Int)))
            independent :: () -> ([String], (Int, Int))
            independent = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> (Kleisli c -$ ()) Sqt.** (Kleisli c -$ ())
            ordered :: Int -> ([String], ((Int, Int), Int))
            ordered = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), Int)) \x -> Sqt.do
              y <- Kleisli c
              z <- Kleisli lastConstant
              Sqt.give ((y, x), z)
            tupleBody :: Int -> ([String], (((Int, (Int, Int)), ()), Int))
            tupleBody = A.runKleisli $
              unArr $
                KP.proc @(F Int) @(((F Int :** (F Int :** F Int)) :** I) :** F Int) \input -> Sqt.do
                  next <- (+ 1) -< input
                  y <- Kleisli c
                  z <- Kleisli lastConstant
                  ((y, (input, next)), (), z)
            tensor :: () -> ([String], (Int, Int))
            tensor = A.runKleisli $ unArr $ KP.proc @I @(F Int :** F Int) \() -> Sqt.do
              x <- Kleisli c
              y <- Kleisli c
              x Sqt.** y
            bindTensor :: Int -> ([String], ((Int, Int), Int))
            bindTensor = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), Int)) \input -> Sqt.do
              (x, y) <- closed c Sqt.** closed lastConstant
              ((y, input), x)
            recursive :: () -> ([String], (Int, Int))
            recursive = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
              rec x <- Kleisli c
              Sqt.give (x, x)
            shared :: () -> ([String], (Int, Int))
            shared = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
              x <- Kleisli c
              Sqt.give (x, x)
            final :: () -> ([String], Int)
            final = A.runKleisli $ unArr $ KP.proc @I @(F Int) \() -> Sqt.do
              Kleisli c
              Kleisli lastConstant -$ ()
        expect "independent occurrences" (["constant", "constant"], (7, 7)) (independent ())
        expect "binds run in written order" (["constant", "last"], ((7, 3), 9)) (ordered 3)
        expect
          "tuple body combines bound values and units"
          (["constant", "last"], (((7, (3, 4)), ()), 9))
          (tupleBody 3)
        expect "independent tensor" (["constant", "constant"], (7, 7)) (tensor ())
        expect "tensor bind preserves effect order and the outer variable" (["constant", "last"], ((9, 3), 7)) (bindTensor 3)
        expect "recursive constant bind" (["constant"], (7, 7)) (recursive ())
        expect "shared value" (["constant"], (7, 7)) (shared ())
        expect "constant final statement" (["constant", "last"], 9) (final ())
    , testProperty "pure constants lift into promonad terms without adding effects" $ do
        let pureConstant :: () -> Int
            pureConstant () = 7
            effect = Arr (A.Kleisli (\() -> (["effect"], 9 :: Int)))
            before = Arr (A.Kleisli (\n -> (["before"], n + 1 :: Int)))
            wire = Sqt.runSqt @I @(F Int) (\() -> pureConstant -< ())
            pureBody :: () -> ([String], Int)
            pureBody = A.runKleisli $ unArr $ KP.proc @I @(F Int) \() -> pureConstant
            abstractBody :: () -> ([String], Int)
            abstractBody = A.runKleisli $ unArr $ KP.proc @I @(F Int) \() -> pureConstantT pureConstant
            starBody :: () -> ([String], Int)
            starBody = unPrelude . unStar (KP.proc @I @(F Int) (\() -> pureConstant))
            mixed :: Int -> ([String], ((Int, Int), (Int, Int)))
            mixed = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), (Int, Int))) \input -> Sqt.do
              x <- Kleisli before -$ input
              y <- Sqt.assemble @_ @Sqt.P pureConstant
              z <- Kleisli effect
              Sqt.give ((x, y), (pureConstant, z))
            tupleBind :: () -> ([String], (Int, Int))
            tupleBind = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
              z <- Kleisli effect
              (x, y) <- (z, pureConstant)
              Sqt.give (x, y)
            leadingConstant :: () -> ([String], (Int, Int))
            leadingConstant = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
              z <- Kleisli effect
              (x, y) <- (pureConstant, z)
              (x, y)
        expect "empty input respects the value model" 7 (wire ())
        expect "pure result" ([], 7) (pureBody ())
        expect "abstract target" ([], 7) (abstractBody ())
        expect "Star target" ([], 7) (starBody ())
        expect "pure constant alongside a bound result" (["before", "effect"], ((4, 7), (7, 9))) (mixed 3)
        expect "pure component in a tuple bind" (["effect"], (9, 7)) (tupleBind ())
        expect "leading constant keeps the Kleisli interpretation" (["effect"], (7, 9)) (leadingConstant ())
    , testProperty "explicit tensors sequence effects and tuples share bound values" $ do
        let first = Arr (A.Kleisli (\n -> (["first"], n + 1 :: Int)))
            second = Arr (A.Kleisli (\n -> (["second"], n * 2 :: Int)))
            constant = Arr (A.Kleisli (\() -> (["constant"], 7 :: Int)))
            run :: Int -> ([String], ((Int, Int), (Int, Int)))
            run = A.runKleisli $ unArr $ KP.proc @(F Int) @(F ((Int, Int), (Int, Int))) \n -> Sqt.do
              x <- Kleisli first -$ n
              (y, z) <- (Kleisli second -$ n) Sqt.** (Kleisli constant -$ ())
              ((x, x), (y, z))
            afterUnits :: () -> ([String], (Int, Int))
            afterUnits = A.runKleisli $ unArr $ KP.proc @I @(F (Int, Int)) \() -> Sqt.do
              v <- closed constant Sqt.** closed constant
              (((), ()), (x, y)) <- (((), ()), v)
              (x, y)
            six :: () -> ([String], (((((Int, Int), ()), Int), Int), Int))
            six = A.runKleisli $ unArr $ KP.proc @I @(F (((((Int, Int), ()), Int), Int), Int)) \() -> Sqt.do
              v <- Kleisli constant
              values <- (v, v, (), v, v, v)
              (a, b, (), c, d, e) <- values
              Sqt.give (a, b, (), c, d, e)
        expect "effects and shared input" (["first", "second", "constant"], ((4, 4), (6, 7))) (run 3)
        expect "nested units before a value" (["constant", "constant"], (7, 7)) (afterUnits ())
        expect "six components" (["constant"], (((((7, 7), ()), 7), 7), 7)) (six ())
    , testProperty "an explicit tensor preserves mutual feedback and effect order" $ do
        n <- genNamed @Int "input"
        let left = Arr (A.Kleisli (\(x, v) -> (["left"], (take 3 v, x : v))))
            right = Arr (A.Kleisli (\(x, u) -> (["right"], (take 3 u, (x + 1) : u))))
            run :: Int -> ([String], ([Int], [Int]))
            run = A.runKleisli $ unArr $ KP.proc @(F Int) @(F [Int] :** F [Int]) \input -> Sqt.do
              rec ((a, u), (b, v)) <-
                    (Kleisli left -$ (input, v))
                      Sqt.** (Kleisli right -$ (input, u))
              (a, b)
        expect "feedback values and effects" (["left", "right"], ([n + 1, n, n + 1], [n, n + 1, n])) (run n)
    , testGroup
        "Additives"
        [ testProperty "only the selected branch runs with its captured variable" $ do
            let select = Star (Prelude . (["select"],))
                left = Star (\(x, n) -> Prelude (["left"], x + n))
                right = Star (\(b, m) -> Prelude (["right"], bool (negate m) m b))
                run :: ((Either Int Bool, Int), Int) -> ([String], Int)
                run =
                  unPrelude
                    . unStar
                      ( KP.proc @((F (Either Int Bool) :** F Int) :** F Int) @(F Int) \((tag, n), m) -> Sqt.do
                          s <- Kleisli select -$ tag
                          if s
                            then \x -> Kleisli left -$ (x, n)
                            else \b -> Kleisli right -$ (b, m)
                      )
            expect "left context" (["select", "left"], 13) (run ((Left 3, 10), 100))
            expect "right context" (["select", "right"], 100) (run ((Right True, 10), 100))
            expect "right payload" (["select", "right"], -100) (run ((Right False, 10), 100))
        , testProperty "pure injections preserve the preceding effect" $ do
            let left :: Int -> ([String], Either Int Bool)
                left = A.runKleisli (injectLeftT (A.Kleisli (["left input"],)))
                right :: Bool -> ([String], Either Int Bool)
                right = A.runKleisli (injectRightT (A.Kleisli (["right input"],)))
            expect "left injection" (["left input"], Left 3) (left 3)
            expect "right injection" (["right input"], Right True) (right True)
        ]
    , testProperty "loop and rec tie feedback in the plain function model" $ do
        n <- genNamed @Int "input"
        let body :: (Int, [Int]) -> (Int, [Int])
            body (x, u) = (sum (take 3 u), x : u)
            explicit = Sqt.runExpr @(->) @(F Int) @(Up (F Int)) \x ->
              Sqt.loop @(F [Int]) @(F Int) \u ->
                Sqt.liftExpr @(Up (F Int :** F [Int])) body (x, u)
            recursive = Sqt.runExpr @(->) @(F Int) @(G Int) \x -> Sqt.do
              rec (y, u) <- Sqt.liftExpr @(Up (F Int :** F [Int])) body (x, u)
              Sqt.liftExpr @(G Int) (uncurry (+)) (x, y)
        expect "loop" (3 * n) (explicit n)
        expect "rec with captured input" (4 * n) (recursive n)
    , testProperty "a recursive variable can be used at different depths inside and after the block" $ do
        -- The input and feedback reserve ids 0 and 1. Binding x advances
        -- the body to depth 3, while the continuation starts at depth 2.
        let atDepth3 :: Sqt.Expr @p sc 3 g (a :: Sqt.Form p s) -> Sqt.Expr @p sc 3 g a
            atDepth3 = P.id
            stream :: Int -> [Int]
            stream = unArr $ KP.proc @(F Int) @(F [Int]) \n -> Sqt.do
              rec xs <- Sqt.do
                    x <- Kleisli (Arr (succ @Int)) -$ n
                    Kleisli (Arr (uncurry ((:) @Int))) -$ (x, atDepth3 xs)
              xs
            pureStream = runSqt1 @Int @[Int] \n -> Sqt.do
              rec xs <- Sqt.do
                    x <- succ @Int -< n
                    uncurry ((:) @Int) -< (x, atDepth3 xs)
              xs
        expect "feedback" [5, 5, 5] (take 3 (stream 4))
        expect "value feedback" [5, 5, 5] (take 3 (pureStream 4))
    , testGroup
        "ArrowLoop"
        [ testProperty "lazy feedback preserves surrounding effects and runs the body once" $ do
            n <- genNamed @Int "input"
            let before = A.Kleisli (\x -> (["before"], x + 1))
                body = A.Kleisli (\(x, u) -> (["loop"], (sum (take 3 u), x : u)))
                after = A.Kleisli (\x -> (["after"], x - 2))
                run :: Int -> ([String], Int)
                run = A.runKleisli (arrowLoopT before body after)
            expect "feedback and effects" (["before", "loop", "after"], 3 * (n + 1) - 2) (run n)
        , testProperty "recursive do preserves surrounding effects and runs the body once" $ do
            n <- genNamed @Int "input"
            let before = A.Kleisli (\x -> (["before"], x + 1))
                body = A.Kleisli (\(x, u) -> (["rec"], (sum (take 3 u), x : u)))
                after = A.Kleisli (\x -> (["after"], x - 2))
                run :: Int -> ([String], Int)
                run = A.runKleisli (arrowRecT before body after)
            expect "recursive feedback and effects" (["before", "rec", "after"], 3 * (n + 1) - 2) (run n)
        , testProperty "recursive do copies feedback values and discards unused outputs" $ do
            n <- genNamed @Int "input"
            let copyBody = A.Kleisli (\(x, u) -> (["copy"], (take 2 u, x : u)))
                dropBody = A.Kleisli (\(x, u) -> (["discard"], (x, x : u)))
                runCopy :: Int -> ([String], ([Int], [Int]))
                runCopy = A.runKleisli (arrowRecCopyT copyBody)
                runDrop :: Int -> ([String], [Int])
                runDrop = A.runKleisli (arrowRecDropT dropBody)
                runDiscard :: Int -> ([String], ())
                runDiscard = A.runKleisli (arrowRecDiscardT (A.Kleisli (["unused"],)) (A.Kleisli (\x -> ([show x], ()))))
            expect "feedback also used afterwards" (["copy"], (replicate 2 n, replicate 3 n)) (runCopy n)
            expect "unused output" (["discard"], replicate 3 n) (runDrop n)
            expect "no feedback or used outputs" (["unused", show n], ()) (runDiscard n)
        ]
    , testGroup
        "Star MonadFix"
        [ testProperty "loop and recursive do tie lazy feedback and preserve effect order" $ do
            n <- genNamed @Int "input"
            let before x = (["before"], x + 1)
                body (x, u) = (["body"], (sum (take 3 u), x : u))
                after x = (["after"], x - 2)
                runLoop, runRec :: Int -> ([String], Int)
                runLoop = starLoopT before body after
                runRec = starRecT before body after
                expected = (["before", "body", "after"], 3 * (n + 1) - 2)
            expect "Star loop" expected (runLoop n)
            expect "Star recursive do" expected (runRec n)
        ]
    , testGroup
        "FinRel"
        [ testProperty "application of a lifted exponential agrees with uncurrying" $ do
            f <- genNamed @((F2 ** F3) ~> F4) "f"
            let curried = Closed.curry @_ @F2 @F3 @F4 f
                actual = Sqt.runSqt @(F F2 :** F F3) @(F F4) \(x, y) -> (curried -< x) Sqt.! y
            expect "apply lifted function" f actual
        , testProperty "computation functions agree with the star-autonomous exponential" $ do
            f <- genNamed @((F2 ** F3) ~> F4) "f"
            let fun = Sqt.runExpr @Pole @(F F2) @(Sqt.Consumer (F F3) :** Up (F F4)) \x ->
                  Sqt.lamC @(F F3) \y -> Sqt.give (Sqt.liftExpr @(F F4) f (x, y))
                app = Sqt.runExpr @Pole @(F F2 :** F F3) @(Up (F F4)) \(x, y) ->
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
