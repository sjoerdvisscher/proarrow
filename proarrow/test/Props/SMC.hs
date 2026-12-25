{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE RecursiveDo #-}

-- | Binding, effects and index notation in "Proarrow.Tools.SMC".
module Props.SMC (test) where

import Control.Arrow qualified as A
import Control.Monad.Fix (MonadFix)
import Data.Bifunctor qualified as B
import Data.Bool (bool)
import Data.Type.Nat (Nat (..), Nat2, Nat3)
import Data.Vec.Lazy (Vec (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Props.SMC.Dual qualified as Dual
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, mappend, mempty, (**), (.))
import Prelude qualified as P

import Proarrow.Category.Enriched.Dagger (DaggerProfunctor (..))
import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.FinRel (FINREL (..))
import Proarrow.Category.Instance.Mat (Mat (..), MatK (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..))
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
import Proarrow.Profunctor.Instance.Restricted (Plain)
import Proarrow.Profunctor.Instance.Star (unStar, pattern Star)
import Proarrow.Profunctor.Representable (Representable (index))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Testing (check, expect, genNamed)
import Proarrow.Tools.SMC
  ( Dn
  , Neg
  , SYN (..)
  , Up
  , delta
  , ifThenElse
  , returnA
  , sumOver
  , toSMC
  , toSMC1
  , (*^)
  , (-$)
  , (-<)
  , (^*)
  , type F
  , type G
  , type (:##)
  )
import Proarrow.Tools.SMC qualified as SMC
import Proarrow.Tools.SMC.Examples (hadamardT, matMulT, traceIdxT)
import Proarrow.Tools.SMC.Internal.Sequent (Judgement (..))
import Props.FinRel ()
import Props.Mat ()

type F2 = FR (S (S Z))
type F3 = FR (S (S (S Z)))
type F4 = FR (S (S (S (S Z))))

type M2 = M Nat2 :: MatK Int
type M3 = M Nat3 :: MatK Int

-- | The transpose in index notation: the entry at @j@ and @i@ is the entry of @f@ at @i@ and @j@.
transposeT :: Mat M2 M3 -> Mat M3 M2
transposeT f = SMC.toSMC1 \j -> sumOver @(F M2) \i -> delta (SMC.liftExpr f i) j *^ i

-- Constants need no copying structure, even when used more than once.
constantPairT :: forall {k} (b :: k). (Monoidal k, Ob b) => (Unit ~> b) -> Unit ~> b ** b
constantPairT c = toSMC @I @(F b :** F b) \() -> (c, c)

constantResultT :: forall {k} (b :: k). (Monoidal k, Ob b) => (Unit ~> b) -> Unit ~> b
constantResultT c = toSMC @I @(F b) \() -> c

-- The target promonad can remain abstract when lifting a base-category constant.
pureConstantT
  :: forall {k} (p :: CAT k) (b :: k) d
   . (Promonad p) => (Unit ~> b) -> SMC.TermP p d '[] (F b)
pureConstantT = SMC.give

-- Reuse both the input and a bound value across later binds, then mix all their depths.
reuseAcrossBindsT
  :: (A.Arrow arr)
  => arr Int Int
  -> arr Int Int
  -> arr (Int, Int) Int
  -> arr Int ((Int, Int), (Int, Int))
reuseAcrossBindsT first second combine = unArr $ SMC.proc @(F Int) @(F ((Int, Int), (Int, Int))) \n -> SMC.do
  x <- Arr first -< n
  y <- Arr second -< x
  z <- Arr combine -< (x, n)
  ((n, x), (y, z))

injectLeftT :: (A.Arrow arr) => arr Int Int -> arr Int (Either Int Bool)
injectLeftT f = unArr $ SMC.proc @(F Int) @(F Int :|| F Bool) \x -> SMC.do
  y <- Arr f -< x
  SMC.inl @_ @(F Bool) y

injectRightT :: (A.Arrow arr) => arr Bool Bool -> arr Bool (Either Int Bool)
injectRightT f = unArr $ SMC.proc @(F Bool) @(F Int :|| F Bool) \x -> SMC.do
  y <- Arr f -< x
  SMC.inr @(F Int) y

-- The signature checks that feedback needs ArrowLoop without ArrowApply or ArrowChoice.
arrowLoopT
  :: (A.ArrowLoop arr)
  => arr Int Int
  -> arr (Int, [Int]) (Int, [Int])
  -> arr Int Int
  -> arr Int Int
arrowLoopT before body after = unArr $ SMC.proc @(F Int) @(F Int) \n -> SMC.do
  x <- Arr before -< n
  y <- SMC.loop @(F [Int]) @(F Int) \u -> Arr body -< (x, u)
  Arr after -< y

arrowRecT
  :: (A.ArrowLoop arr)
  => arr Int Int
  -> arr (Int, [Int]) (Int, [Int])
  -> arr Int Int
  -> arr Int Int
arrowRecT before body after = unArr $ SMC.proc @(F Int) @(F Int) \n -> SMC.do
  x <- Arr before -< n
  rec (y, u) <- Arr body -< (x, u)
  Arr after -< y

arrowRecCopyT :: (A.ArrowLoop arr) => arr (Int, [Int]) ([Int], [Int]) -> arr Int ([Int], [Int])
arrowRecCopyT body = unArr $ SMC.proc @(F Int) @(F ([Int], [Int])) \n -> SMC.do
  rec (ys, u) <- Arr body -< (n, u)
  B.second (take 3) -< (ys, u)

arrowRecDropT :: (A.ArrowLoop arr) => arr (Int, [Int]) (Int, [Int]) -> arr Int [Int]
arrowRecDropT body = unArr $ SMC.proc @(F Int) @(F [Int]) \n -> SMC.do
  rec (_ignored, u) <- Arr body -< (n, u)
  take 3 -< u

arrowRecDiscardT :: (A.ArrowLoop arr) => arr Int Int -> arr Int () -> arr Int ()
arrowRecDiscardT body after = unArr $ SMC.proc @(F Int) @(F ()) \n -> SMC.do
  rec _ignored <- Arr body -< n
  Arr after -< n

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
      ( SMC.proc @(F Int) @(F Int) \n -> SMC.do
          x <- Star (Prelude . before) -< n
          y <- SMC.loop @(F [Int]) @(F Int) \u -> Star (Prelude . body) -< (x, u)
          Star (Prelude . after) -< y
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
      ( SMC.proc @(F Int) @(F Int) \n -> SMC.do
          x <- Star (Prelude . before) -< n
          rec (y, u) <- Star (Prelude . body) -< (x, u)
          Star (Prelude . after) -< y
      )

type NumV = F (C Int :: CPS Int)

type Logged = (HaskValue [String] :*: Cps) :: CAT (CPS Int)

closed :: p Unit b -> SMC.TermP p d '[] (F b)
closed f = SMC.operation (SMC.ViaForget f)

-- `\_ -> ()` binds a summed index that is not used, which is what is tested.
{- HLINT ignore test "Use const" -}
test :: TestTree
test =
  testGroup
    "SMC"
    [ Dual.test
    , testProperty "ordinary SMC interprets both shifts by identity" $ do
        let suspend = toSMC @(F Int) @(SMC.Thunk (F Int)) \x -> SMC.thunk (SMC.give x)
            resume = toSMC @(SMC.Thunk (F Int)) @(SMC.Thunk (F Int)) \m -> SMC.thunk SMC.do
              x <- SMC.force m
              SMC.give ((+ 1) -$ x)
        expect "suspend" 42 (suspend 42)
        expect "resume" 43 (resume 42)
    , testProperty "explicit unit binds run in written order" $ do
        let run = SMC.toPole @(SMC.Thunk I :** SMC.Thunk I :** Dn SMC.Bottom) @(Dn (SMC.Bottom :: SMC.DialogueForm (CPS Int) SMC.N)) \(m, n, k) -> SMC.thunk SMC.do
              () <- SMC.force m
              () <- SMC.force n
              SMC.force k
            first k = k () + 1
            second k = k () * 2
        expect "first wraps second" 7 (unCps run ((first, second), const 3) ())
        expect "first can skip the rest" 9 (unCps run ((const 9, second), const 3) ())
    , testProperty "computation abstraction preserves a captured value and a negative output" $ do
        let p :: Pole @(CPS Int) (C (Int, (Int, Int))) (OP (C Int))
            p = Pole (Cps (\((x, (y, z)), k) () -> x - y + z * k))
            fun = SMC.runExpr @(Plain Pole) @NumV @(Neg (NumV :** NumV) :## Neg NumV) \x ->
              SMC.lamC @(NumV :** NumV) \(y, z) -> SMC.liftExpr @(Neg NumV) (SMC.plain p) (x, (y, z))
            app = SMC.runExpr @(Plain Pole) @(NumV :** (NumV :** NumV)) @(Neg NumV) \(x, (y, z)) ->
              SMC.applyC (SMC.liftExpr @(Neg (NumV :** NumV) :## Neg NumV) fun x) (y, z)
        input@(x, yz) <- genNamed @(Int, (Int, Int)) "input"
        k <- genNamed @Int "output"
        let expected = unCps (index p) input k
        expect "move the pair" expected (unCps (index (SMC.unPlain fun)) x (yz, k))
        expect "supply the pair" expected (unCps (index (SMC.unPlain app)) input k)
    , testProperty "giving a value is the universal element of the pole" $ do
        let wire :: Pole @(CPS Int) (C Int) (OP (C (Int -> Int)))
            wire = SMC.unPlain $ SMC.runExpr @(Plain Pole) @(F (C Int)) SMC.give
            applied = SMC.runExpr @(Plain Pole) @NumV \x -> SMC.liftExpr @(Up NumV) (SMC.plain wire) x
            viaTerm = SMC.toPole @(F (C Int :: CPS Int)) @(SMC.Thunk (F (C Int))) \n -> SMC.thunk (SMC.give n)
            viaProc :: Reader (OP (C Bool :: CPS Int)) (C Int) (C ((Int -> Int) -> Int))
            viaProc = SMC.proc @(F (C Int)) @(F (C ((Int -> Int) -> Int))) \n -> SMC.liftExpr @(F _) viaTerm n
        x <- genNamed @Int "input"
        expect "dialogue wire" (unCps (index wire) x (+ 1)) (unCps viaTerm x (+ 1))
        case viaProc of
          Reader f -> expect "pure embedding" (x + 1) (unCps f (False, x) (+ 1))
        expect "command application" (unCps (index wire) x (+ 1)) (unCps (index (SMC.unPlain applied)) x (+ 1))
        expect "identity wire" (x + 1) (unCps (index wire) x (+ 1))
        expect "pairing round trip" (x + 1) (unCps (index (toPole (fromPole wire))) x (+ 1))
    , testProperty "a pole computation can finish a reader action" $ do
        let bump :: Reader (OP (C Bool :: CPS Int)) (C Int) (C Int)
            bump = Reader (Cps (\(flag, n) -> bool n (n + 1) flag))
            mixed :: Reader (OP (C Bool :: CPS Int)) (C Int) (C ((Int -> Int) -> Int))
            mixed = SMC.proc @(F (C Int)) @(F (C ((Int -> Int) -> Int))) \n -> SMC.do
              m <- bump -< n
              SMC.liftExpr @(F (C ((Int -> Int) -> Int))) (doubleNegInv @_ @(C Int)) m
        x <- genNamed @Int "input"
        case mixed of
          Reader f -> do
            expect "unchanged" (2 * x) (unCps f (False, x) (* 2))
            expect "incremented" (2 * (x + 1)) (unCps f (True, x) (* 2))
    , testProperty "tensoring the consumer first preserves the log order" $ do
        let t :: SMC.Expr @(Plain Logged) 2 '[ '(0, F (C Int))] (G (C Int))
            t = Sequent (SMC.plain (HaskValue ["term"] :*: Cps (+ 1)))
            k :: SMC.Expr @(Plain Logged) 2 '[ '(1, F (C Int))] (G (C (Int -> Int)))
            k = Sequent (SMC.plain (HaskValue ["coterm"] :*: Cps (\y x -> x - y)))
            run (Sequent m) xy = case SMC.unPlain m of HaskValue events :*: f -> (events, unCps f xy ())
        x <- genNamed @Int "x"
        y <- genNamed @Int "y"
        expect
          "consumer first"
          (["coterm", "term"], x + 1 - y)
          (run (SMC.liftExpr @(G _) (dualityCounitSA @(C Int)) (k SMC.** t)) (x, y))
    , testProperty "a suspended computation cuts against its continuation" $ do
        let t :: SMC.Expr @(Plain Logged) 1 '[ '(0, F (C Int))] (G (C ((Int -> Int) -> Int)))
            t = Sequent (SMC.plain (HaskValue ["computation"] :*: Cps (\x reply -> reply (x + 1))))
            k :: SMC.Expr @(Plain Logged) 1 '[] (G (C (Int -> Int)))
            k = Sequent (SMC.plain (HaskValue ["continuation"] :*: Cps (\() n -> 2 * n)))
            run (Sequent m) n = case SMC.unPlain m of HaskValue events :*: f -> (events, unCps f n ())
        x <- genNamed @Int "x"
        let stored :: SMC.Expr @(Plain Pole) 1 (SMC.Local 0 (F (C Int :: CPS Int))) (SMC.Thunk (F (C Int)))
            stored = Sequent (Id (Cps (\n k1 -> k1 (n + 1))))
            reply :: SMC.Expr @(Plain Pole) 1 '[] (SMC.CoNeg (Up (F (C Int :: CPS Int))))
            reply = Sequent (Id (Cps (\() n -> 2 * n)))
            command :: SMC.Expr @(Plain Pole) 1 (SMC.Local 0 (F (C Int :: CPS Int))) SMC.Bottom
            command = SMC.cutN (SMC.force stored) reply
        case command of
          Sequent f -> expect "stored wire" (2 * (x + 1)) (unCps (index (SMC.unPlain f)) x ())
        expect
          "apply"
          (["computation", "continuation"], 2 * (x + 1))
          (run (SMC.liftExpr @(G _) (dualityCounitSA @(C (Int -> Int))) (t SMC.** k)) x)
    , testProperty "expressions and coexpressions compose the same three arrows" $ do
        let forward = SMC.unPlain $ SMC.runExpr @(Plain (->)) @(F Int) @(G Int) \x ->
              SMC.liftExpr @(G Int) (subtract 3) $
                SMC.liftExpr @(G Int) (SMC.plain (* 2)) $
                  SMC.liftExpr @(F Int) (+ 1) x
            backward = SMC.unPlain $ SMC.runCoexpr @(Plain (->)) @(F Int) @(G Int) \k ->
              SMC.liftCoexpr @(F Int) (+ 1) $
                SMC.liftCoexpr @(F Int) (SMC.plain (* 2)) $
                  SMC.liftCoexpr @(G Int) (subtract 3) k
        x <- genNamed @Int "x"
        expect "forward" ((x + 1) * 2 - 3) (forward x)
        expect "backward" (forward x) (backward x)
    , testProperty "polarised patterns exchange values and handle unit boundaries" $ do
        let exchange :: (Int, Bool) -> (Bool, Int)
            exchange = unId $ SMC.runExpr @(Plain (->)) @(F Int :** F Bool) \(n, b) -> (b, n)
            source :: () -> Int
            source = unId $ SMC.runExpr @(Plain (->)) @I \() -> SMC.liftExpr @(F Int) (const 42) ()
            sink :: Int -> ()
            sink = unId $ SMC.runExpr @(Plain (->)) @(F Int) \_ -> ()
        expect "exchange" (True, 7) (exchange (7, True))
        expect "unit input" 42 (source ())
        expect "unit output" () (sink 7)
    , testProperty "polarised patterns support nesting and structural weakening" $ do
        let nested :: ((Int, Char), Bool) -> (Bool, (Char, Int))
            nested = unId $ SMC.runExpr @(Plain (->)) @((F Int :** F Char) :** F Bool) \((n, c), b) ->
              (b, (c, n))
            weaken :: (Int, Bool) -> Int
            weaken = unId $ SMC.runExpr @(Plain (->)) @(F Int :** F Bool) P.fst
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
        let step :: (Profunctor p) => SMC.Expr @(p :: SMC.Model cc Id) d g (F Int) -> SMC.Expr @p d g (F Int)
            step = SMC.liftExpr @(F Int) (+ 1)
            action = Arr (A.Kleisli (\x -> (["run"], (x, x + 10))))
            run :: Int -> ([String], (Int, Int))
            run = A.runKleisli $ unArr $ SMC.proc @(F Int) @(F (Int, Int)) \input -> SMC.do
              (x, y) <- action -< step input
              z <- step x
              Arr (A.Kleisli (["finish"],)) -< (step z, step y)
        expect "values and effects" (["run", "finish"], (4, 13)) (run 1)
    , testProperty "constant occurrences run independently and a bound constant runs once" $ do
        let c = Arr (A.Kleisli (\() -> (["constant"], 7 :: Int)))
            lastConstant = Arr (A.Kleisli (\() -> (["last"], 9 :: Int)))
            independent :: () -> ([String], (Int, Int))
            independent = A.runKleisli $ unArr $ SMC.proc @I @(F (Int, Int)) \() -> (c -< ()) SMC.** (c -< ())
            ordered :: Int -> ([String], ((Int, Int), Int))
            ordered = A.runKleisli $ unArr $ SMC.proc @(F Int) @(F ((Int, Int), Int)) \x -> SMC.do
              y <- c
              z <- lastConstant
              returnA -< ((y, x), z)
            tupleBody :: Int -> ([String], (((Int, (Int, Int)), ()), Int))
            tupleBody = A.runKleisli $
              unArr $
                SMC.proc @(F Int) @(((F Int :** (F Int :** F Int)) :** I) :** F Int) \input -> SMC.do
                  next <- (+ 1) -< input
                  y <- c
                  z <- lastConstant
                  ((y, (input, next)), (), z)
            tensor :: () -> ([String], (Int, Int))
            tensor = A.runKleisli $ unArr $ SMC.proc @I @(F Int :** F Int) \() -> SMC.do
              x <- c
              y <- c
              x SMC.** y
            bindTensor :: Int -> ([String], ((Int, Int), Int))
            bindTensor = A.runKleisli $ unArr $ SMC.proc @(F Int) @(F ((Int, Int), Int)) \input -> SMC.do
              (x, y) <- closed c SMC.** closed lastConstant
              ((y, input), x)
            recursive :: () -> ([String], (Int, Int))
            recursive = A.runKleisli $ unArr $ SMC.proc @I @(F (Int, Int)) \() -> SMC.do
              rec x <- c
              P.id -< (x, x)
            shared :: () -> ([String], (Int, Int))
            shared = A.runKleisli $ unArr $ SMC.proc @I @(F (Int, Int)) \() -> SMC.do
              x <- c
              P.id -< (x, x)
            final :: () -> ([String], Int)
            final = A.runKleisli $ unArr $ SMC.proc @I @(F Int) \() -> SMC.do
              c
              lastConstant -< ()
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
            wire = SMC.toSMC @I @(F Int) (\() -> pureConstant -$ ())
            pureBody :: () -> ([String], Int)
            pureBody = A.runKleisli $ unArr $ SMC.proc @I @(F Int) \() -> pureConstant
            abstractBody :: () -> ([String], Int)
            abstractBody = A.runKleisli $ unArr $ SMC.proc @I @(F Int) \() -> pureConstantT pureConstant
            starBody :: () -> ([String], Int)
            starBody = unPrelude . unStar (SMC.proc @I @(F Int) (\() -> pureConstant))
            mixed :: Int -> ([String], ((Int, Int), (Int, Int)))
            mixed = A.runKleisli $ unArr $ SMC.proc @(F Int) @(F ((Int, Int), (Int, Int))) \input -> SMC.do
              x <- before -< input
              y <- SMC.assemble @_ @SMC.P pureConstant
              z <- effect
              returnA -< ((x, y), (pureConstant, z))
            tupleBind :: () -> ([String], (Int, Int))
            tupleBind = A.runKleisli $ unArr $ SMC.proc @I @(F (Int, Int)) \() -> SMC.do
              z <- effect
              (x, y) <- (z, pureConstant)
              returnA -< (x, y)
            leadingConstant :: () -> ([String], (Int, Int))
            leadingConstant = A.runKleisli $ unArr $ SMC.proc @I @(F (Int, Int)) \() -> SMC.do
              z <- effect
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
            run = A.runKleisli $ unArr $ SMC.proc @(F Int) @(F ((Int, Int), (Int, Int))) \n -> SMC.do
              x <- first -< n
              (y, z) <- (second -< n) SMC.** (constant -< ())
              ((x, x), (y, z))
            afterUnits :: () -> ([String], (Int, Int))
            afterUnits = A.runKleisli $ unArr $ SMC.proc @I @(F (Int, Int)) \() -> SMC.do
              v <- closed constant SMC.** closed constant
              (((), ()), (x, y)) <- (((), ()), v)
              (x, y)
            six :: () -> ([String], (((((Int, Int), ()), Int), Int), Int))
            six = A.runKleisli $ unArr $ SMC.proc @I @(F (((((Int, Int), ()), Int), Int), Int)) \() -> SMC.do
              v <- constant
              values <- (v, v, (), v, v, v)
              (a, b, (), c, d, e) <- values
              returnA -< (a, b, (), c, d, e)
        expect "effects and shared input" (["first", "second", "constant"], ((4, 4), (6, 7))) (run 3)
        expect "nested units before a value" (["constant", "constant"], (7, 7)) (afterUnits ())
        expect "six components" (["constant"], (((((7, 7), ()), 7), 7), 7)) (six ())
    , testProperty "an explicit tensor preserves mutual feedback and effect order" $ do
        n <- genNamed @Int "input"
        let left = Arr (A.Kleisli (\(x, v) -> (["left"], (take 3 v, x : v))))
            right = Arr (A.Kleisli (\(x, u) -> (["right"], (take 3 u, (x + 1) : u))))
            run :: Int -> ([String], ([Int], [Int]))
            run = A.runKleisli $ unArr $ SMC.proc @(F Int) @(F [Int] :** F [Int]) \input -> SMC.do
              rec ((a, u), (b, v)) <-
                    (left -< (input, v))
                      SMC.** (right -< (input, u))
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
                      ( SMC.proc @((F (Either Int Bool) :** F Int) :** F Int) @(F Int) \((tag, n), m) -> SMC.do
                          s <- select -< tag
                          if s
                            then \x -> left -< (x, n)
                            else \b -> right -< (b, m)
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
            explicit = SMC.unPlain $ SMC.runExpr @(Plain (->)) @(F Int) @(Up (F Int)) \x ->
              SMC.loop @(F [Int]) @(F Int) \u ->
                SMC.liftExpr @(Up (F Int :** F [Int])) (SMC.plain body) (x, u)
            recursive = SMC.unPlain $ SMC.runExpr @(Plain (->)) @(F Int) @(G Int) \x -> SMC.do
              rec (y, u) <- SMC.liftExpr @(Up (F Int :** F [Int])) (SMC.plain body) (x, u)
              SMC.liftExpr @(G Int) (SMC.plain (uncurry (+))) (x, y)
        expect "loop" (3 * n) (explicit n)
        expect "rec with captured input" (4 * n) (recursive n)
    , testProperty "a recursive variable can be used at different depths inside and after the block" $ do
        -- The input and feedback reserve ids 0 and 1. Binding x advances
        -- the body to depth 3, while the continuation starts at depth 2.
        let atDepth3 :: SMC.Expr @p 3 g a -> SMC.Expr @p 3 g a
            atDepth3 = P.id
            stream :: Int -> [Int]
            stream = unArr $ SMC.proc @(F Int) @(F [Int]) \n -> SMC.do
              rec xs <- SMC.do
                    x <- Arr (succ @Int) -< n
                    Arr (uncurry ((:) @Int)) -< (x, atDepth3 xs)
              xs
        expect "feedback" [5, 5, 5] (take 3 (stream 4))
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
                actual = SMC.toSMC @(F F2 :** F F3) @(F F4) \(x, y) -> (curried -$ x) SMC.! y
            expect "apply lifted function" f actual
        , testProperty "computation functions agree with the star-autonomous exponential" $ do
            f <- genNamed @((F2 ** F3) ~> F4) "f"
            let fun = SMC.runExpr @(Plain Pole) @(F F2) @(Neg (F F3) :## Up (F F4)) \x ->
                  SMC.lamC @(F F3) \y -> SMC.give (SMC.liftExpr @(F F4) f (x, y))
                app = SMC.runExpr @(Plain Pole) @(F F2 :** F F3) @(Up (F F4)) \(x, y) ->
                  SMC.applyC (SMC.liftExpr @(Neg (F F3) :## Up (F F4)) fun x) y
            expect "currySA" (Closed.curry @_ @F2 @F3 @F4 f) (index (SMC.unPlain fun))
            expect "application" (doubleNegInv @_ @F4 . f) (index (SMC.unPlain app))
        , testProperty "arrow application assembles tensor inputs" $ do
            f <- genNamed @(F2 ~> F3) "f"
            g <- genNamed @(F3 ~> F4) "g"
            let actual = toSMC @(F F2 :** F F3) @(F (F3 ** F4)) \(x, y) ->
                  (f ** g) -$ (x, y)
            expect "tensor application" (f ** g) actual
            expect "term application" f (toSMC1 (\x -> f -$ x))
            let pipeline = toSMC1 \x -> SMC.do
                  y <- f -$ x
                  g -$ y
            expect "inferred intermediate result" (g . f) pipeline
        , testProperty "arrow application accepts the empty tuple as the unit" $ do
            f <- genNamed @(Unit @FINREL ~> F2) "f"
            scalar <- genNamed @(Unit @FINREL ~> Unit @FINREL) "scalar"
            expect "empty tuple input" f (SMC.procId @I @(F F2) (\() -> f -< ()))
            expect "scalar input" scalar (SMC.procId @I @(F (Unit @FINREL)) (\() -> scalar -< ()))
        , testProperty "tuple bodies recursively convert their components" $ do
            c <- genNamed @(Unit @FINREL ~> F3) "c"
            expect "empty tuple body" (obj @(Unit @FINREL)) (toSMC @I @I (\() -> ()))
            expect
              "nested tuple body"
              ((obj @F2 ** (rightUnitorInv . c)) . rightUnitorInv)
              (toSMC @(F F2) @(F F2 :** (F F3 :** I)) (,(c, ())))
        , testProperty "constant arrows mix with variables without unit applications" $ do
            c <- genNamed @(Unit @FINREL ~> F3) "c"
            f <- genNamed @((F2 ** F3) ~> F4) "f"
            expect
              "constant argument"
              (f . (obj @F2 ** c) . rightUnitorInv)
              (toSMC1 @F2 @F4 (\x -> f -$ (x, c)))
            expect "constant body" c (constantResultT c)
            expect "independent constant tensor" ((c ** c) . leftUnitorInv) (constantPairT c)
            expect
              "tuple with constant"
              ((obj @F2 ** c) . rightUnitorInv)
              (toSMC @(F F2) @(F F2 :** F F3) (,c))
        , testProperty "arrow application accepts empty tuples nested with variables" $ do
            f <- genNamed @(((Unit @FINREL ** F2) ** Unit @FINREL) ~> F3) "f"
            let actual = toSMC @(F F2) @(F F3) \x -> f -$ (((), x), ())
            expect "nested unit inputs" (f . rightUnitorInv . leftUnitorInv) actual
        , testProperty "arrow application binds tensor results" $ do
            f <- genNamed @(F2 ~> (F2 ** F3)) "f"
            g <- genNamed @(F2 ~> F4) "g"
            h <- genNamed @(F3 ~> F2) "h"
            let actual = toSMC @(F F2) \z -> SMC.do
                  (x, y) <- f -$ z
                  u <- g -$ x
                  v <- h -$ y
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
            check "differs from cup" (SMC.toSMC @I @(F F3 :** F F3) (\() -> sumOver @(F F3) \j -> j SMC.** j) == cup @F3)
        , testProperty "an unused summed index is the counit after the unit (3)" $
            check "differs" (SMC.toSMC @I @I (\() -> sumOver @(F F3) \_ -> ()) == counit @F3 . mempty @F3)
        ]
    , testGroup
        "Mat Int"
        [ testProperty "embedded unit results act as scalars on either side" $ do
            s <- genNamed @((Unit :: MatK Int) ~> Unit) "scalar"
            f <- genNamed @(M2 ~> M3) "f"
            let left = SMC.toSMC1 \x -> s *^ SMC.liftExpr @(F _) f x
                right = SMC.toSMC1 \x -> SMC.liftExpr @(F _) f x ^* s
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
