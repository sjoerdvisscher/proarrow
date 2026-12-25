{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}

module Props.SMC.Dual (test) where

import Data.Bifunctor (second)
import Data.Functor.Compose (Compose (..))
import Data.Functor.Identity (Identity (..))
import Data.Kind (Type)
import Data.Void (absurd)
import Proarrow.Adjunction (Proadjunction)
import Proarrow.Adjunction qualified as Adj
import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), Kleisli (..), KleisliFree (..))
import Proarrow.Category.Instance.Nat (Nat (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Monoidal (Monoidal, Tensor, type (**))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..), uncurryL)
import Proarrow.Category.Monoidal.Coclosed (LeftCoclosed (..), RightCoclosed)
import Proarrow.Category.Monoidal.Cut (NegativeCut (..), PositiveCut (..))
import Proarrow.Category.Monoidal.Distributive (distRClosed)
import Proarrow.Category.Monoidal.Rev (REV (..), Rev (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..), PremonoidalProfunctor, Strong, first', second')
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts)
import Proarrow.Core (CAT, CategoryOf (Ob), Profunctor (..), Promonad (..), arr, obj, rmap, (//))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts, pairP)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Instance.Restricted
  ( Plain
  , Restricted (..)
  , ViaForget
  , ViaFree
  , pattern ViaForget
  , pattern ViaFree
  )
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.State (State, pattern State)
import Proarrow.Promonad.Writer (Writer (..))
import Proarrow.Testing (expect)
import Proarrow.Tools.SMC (Mirrored, OpModel, OpSyn, copair, opSequent, withOpSyn)
import Proarrow.Tools.SMC qualified as S
import Proarrow.Tools.SMC.Examples (BitState)
import Proarrow.Tools.SMC.Internal.Additive (exl, with)
import Proarrow.Tools.SMC.Internal.Context hiding (Mirrored)
import Proarrow.Tools.SMC.Internal.Pattern (Match (..), Next, boundCosequent, mu, muTilde)
import Proarrow.Tools.SMC.Internal.Sequent hiding (opSequent)
import Proarrow.Tools.SMC.Internal.Syntax hiding (OpModel, OpSyn, withOpSyn)
import Proarrow.Tools.SMC.Internal.Term
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude (Bool (..), Either (..), Int, either, map, uncurry, ($), (*), (+), (-), (==))

-- The stack duals of thunk and force. The output context stays open.
stackThunk :: (Corepresentable p) => Coexpr @p d delta a -> Coexpr d delta (Up a)
stackThunk (Sequent (Restricted k)) = case coindex k of Kleisli f -> Sequent f

stackForce
  :: forall {c} {v} {cc} {vv} (p :: Model @c @v cc vv) a d delta e
   . (Corepresentable p, KnownObj a) => Coexpr @p e delta (Up a) -> Coexpr d delta a
stackForce (Sequent k) =
  withSynOb @p @a (withObCorep @p @(KL (V a)) (Sequent (Restricted (cotabulate @p @(KL (V a)) (Kleisli k)))))

-- A stack in the original model becomes a value in the opposite model.
opStack
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} {d :: CoContext p} {a :: SYN p N} {depth}
   . (KnownCtx d, KnownObj a) => Coexpr depth d a -> Expr depth (Mirrored d) (OpSyn a)
opStack (Sequent f) = withMirror @p @d (Sequent (Rev (Op f)))

-- Derive precomposition with the left injection from expression projection.
onLeft
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} {d :: CoContext p} {a :: SYN p N} {b} {depth}
   . (KnownCtx d, KnownObj a, KnownObj b, Profunctor cc, HasBinaryCoproducts c)
  => Coexpr depth d (a :|| b) -> Coexpr depth d a
onLeft k = withOpSyn @p @a $ withOpSyn @p @b $ withMirror @p @d (Sequent (unRotArrow (unSequent (exl (opStack k)))))

type Counter = ViaForget (State Int)
type Counters = '[ '(1, G Int), '(0, G Int)] :: CoContext Counter
type Function = F Int :-> F Bool :: SYN Counter P
type Difference = OpSyn Function

-- Composition of endofunctors has no symmetry. These two rotations
-- respectively use the left coexponential and the left internal hom.
type Endos = Plain (Nat :: CAT (Type -> Type))
type RanFormula = F Identity :-> F [] :: SYN Endos P
type LanFormula = F [] :<- F Identity :: SYN Endos P

command :: Sequent Counter 3 '[ '(2, F Int), '(0, F Bool)] (Local 1 (Up (F Int)))
command = Sequent (ViaForget (State \(s, (flag, n)) -> (s + n, if flag then s - n else n)))

-- Both alternatives report the old counter. Only the private lists need units.
numbers :: Coexpr @Counter 3 '[ '(2, G [Int]), '(0, G Int)] (G Int)
numbers = Sequent (State \(s, n) -> (s + n, ([n], s)))

flags :: Coexpr @Counter 3 '[ '(1, G [Bool]), '(0, G Int)] (G Bool)
flags = Sequent (State \(s, flag) -> (s * 2, ([flag], s)))

route :: Coexpr @Counter 3 '[ '(2, G [Int]), '(1, G [Bool]), '(0, G Int)] (G Int :|| G Bool)
route = copair numbers flags

-- The opposite of Hask makes sharing observable as copying. The two
-- branches interleave their private ports and both use output 3.
type Replies = Plain (Op (->))
type NumPort = G (OP Int) :: SYN Replies N
type Flag = G (OP Bool) :: SYN Replies N
type First = '[ '(3, G (OP Bool)), '(1, G (OP Int))] :: CoContext Replies
type Second = '[ '(3, G (OP Bool)), '(2, G (OP Int)), '(0, G (OP Int))] :: CoContext Replies

-- On Kleisli endpoints the opposite action is ordinary (-<).
-- The assembled stack already contains the wiring of delta, so expose
-- its whole output as a single input in the opposite category.
viaApply
  :: forall {c} (p :: CAT c) a b d delta
   . (Promonad p)
  => Coexpr @(ViaFree p) d delta (G b) -> p a b -> Coexpr @(ViaFree p) d delta (Dn (G a))
viaApply (Sequent (Id k)) f =
  let x :: Expr @(ViaForget (Op p)) d (Local 0 (F (OP (Env delta)))) (F (OP b))
      x = Sequent (Id (Op k))
      result :: Expr @(ViaForget (Op p)) d (Local 0 (F (OP (Env delta)))) (Up (F (OP a)))
      result = Op f S.-< x
  in case unSequent result of ViaForget (Op g) -> Sequent (ViaFree g)

-- For arbitrary endpoints, rotate the shifted lift itself.
viaLiftUp
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {b :: SYN p N} {a :: SYN p P} d delta
   . (Promonad cc, Promonad vv, Representable p, KnownObj a, KnownObj b, KnownCtx delta)
  => Coexpr d delta b -> vv (V a) (V (Dn b)) -> Coexpr d delta a
viaLiftUp k f =
  withMirror @p @delta $
    let result :: Expr @(OpModel p) d (Mirrored delta) (OpSyn a)
        result = liftUp (Rev (Op f)) (opStack k)
    in Sequent (unrotate (unSequent result))

viaRotatedApply
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {b :: SYN p N} a d delta
   . (Promonad cc, Promonad vv, Representable p, KnownObj b, KnownCtx delta)
  => Coexpr d delta b -> vv (V (Dn (G a :: SYN p N))) (V (Dn b)) -> Coexpr d delta (Dn (G a :: SYN p N))
viaRotatedApply k f =
  withMirror @p @delta $
    let result :: Expr @(OpModel p) d (Mirrored delta) (Up (F (Rot a)))
        result = Rev (Op f) S.-< opStack k
    in Sequent (unrotate (unSequent result))

test :: TestTree
test =
  testGroup
    "dual model"
    [ testProperty "right feedback threads the last wire through coinduced commands" $ do
        let body :: (Bool, Int) -> (Int, Int)
            body (flag, u) = (2 * u, if flag then 6 else 3)
            feedback :: forall p. (Costrong RightTensor p) => p (Bool, Int) (Int, Int) -> p Bool Int
            feedback = coact @RightTensor @p @(R Int)
            Coinduced run = feedback (Coinduced @(Bool, Int) body)
            Coinduced (KleisliFree runFree) = feedback (Coinduced @(Bool, Int) (KleisliFree body))
        expect "functions" [12, 6] (map (feedback body) [True, False])
        expect "plain coinduction" [12, 6] (map run [True, False])
        expect "free coinduction" [12, 6] (map runFree [True, False])
    , testProperty "base arrows lift on both sides without changing state" $ do
        let f :: Int -> Int
            f n = 2 * n
            k :: Coexpr @(ViaFree (State Int)) 1 (Local 0 (G Int)) (G Int)
            k = Sequent (Id (+ 1))
            x :: Expr @(ViaForget (State Int)) 1 (Local 0 (F Int)) (F Int)
            x = Sequent (Id (+ 1))
            Id pureV = unSequent (f S.-$ x)
            Id pureC = unSequent (k $- f)
            ViaForget (State runV) = unSequent (f S.-< x)
            ViaFree (State runC) = unSequent (k >- f)
        expect "pure value" 6 (pureV 2)
        expect "pure stack" 5 (pureC 2)
        expect "shifted value" (7, 6) (runV (7, 2))
        expect "shifted stack" (7, 5) (runC (7, 2))
    , testProperty "cut and endpoint strengths agree on both sides" $ do
        let viaP
              :: forall {c} {v} {cc} {vv} (p :: Model @c @v cc vv) z a b
               . (PositiveCut (Restricted p), Promonad vv, Promonad cc, Corepresentable p, Ob z)
              => Restricted (Induced p) a b -> Restricted (Induced p) (z ** a) (z ** b)
            viaP = second' @z
            viaN
              :: forall {c} {v} {cc} {vv} (p :: Model @c @v cc vv) y a b
               . (NegativeCut (Restricted p), Promonad vv, Promonad cc, Representable p, Ob y)
              => Restricted (Coinduced p) a b -> Restricted (Coinduced p) (a ** y) (b ** y)
            viaN = first' @y
            f :: State Int Int Int
            f = State \(s, x) -> (s + x, s - x)
            pos = Restricted (Induced @(KL Int) (unRestricted (ViaForget f)))
            neg = Restricted (Coinduced @(KL Int) (unRestricted (ViaFree f)))
            runP :: Restricted (Induced Counter) (Bool, Int) (Bool, Int) -> (Int, (Bool, Int))
            runP (Restricted (Induced m)) = case Restricted m of ViaForget (State run) -> run (5, (True, 2))
            runN :: Restricted (Coinduced (ViaFree (State Int))) (Int, Bool) (Int, Bool) -> (Int, (Int, Bool))
            runN (Restricted (Coinduced m)) = case Restricted m of ViaFree (State run) -> run (5, (2, True))
        expect "positive" (runP (second' @Bool pos)) (runP (viaP @Counter @Bool pos))
        expect "negative" (runN (first' @Bool neg)) (runN (viaN @(ViaFree (State Int)) @Bool neg))
    , testProperty "bind agrees with positive cut at an empty cocontext" $ do
        let f :: State Int Int Int
            f = State \(s, x) -> (s + x, s - x)
            g :: State Int (Int, Int) Int
            g = State \(s, (z, a)) -> (s * 2, z - a + s)
            byAction :: State Int (Int, Int) Int
            byAction = S.proc @(F Int :** F Int) @(F Int) \(z, x) -> S.do
              a <- f S.-< x
              g S.-< (z, a)
            State byBind = byAction
            ViaForget (State byCut) =
              rmap M.rightUnitor $
                cutP @(Restricted Counter) @Int @Int @() @Int @Int
                  (rmap M.rightUnitorInv (ViaForget f))
                  (ViaForget g)
        expect "effect order and capture" (14, 15) (byBind (5, (11, 2)))
        expect "cut" (byBind (5, (11, 2))) (byCut (5, (11, 2)))
    , testProperty "bind carries a free input through a rotated cut" $ do
        let f :: State Int Int Int
            f = State \(s, n) -> (s + n, s - n)
            action = S.runExpr @(OpModel (ViaFree (State Int)))
              @(F (Rot Int) :** F (Rot Bool))
              @(Up (F (Rot Int) :** F (Rot Bool)))
              \(x, flag) -> S.do
                y <- Rev (Op f) S.-< x
                (y, flag)
        case unrotate action of
          ViaFree (State run) -> expect "state and captured input" (7, (True, 3)) (run (5, (True, 2)))
    , testProperty "stack application agrees with opposite arrow application and rotated liftUp" $ do
        let k :: Coexpr @(ViaFree (State Int)) 1 (Local 0 (G Int)) (G Int)
            k = Sequent (Id (\n -> 2 * n))
            f :: State Int Int Int
            f = State \(s, n) -> (s + n, s - n)
            run :: Coexpr @(ViaFree (State Int)) 1 (Local 0 (G Int)) (Dn (G Int)) -> (Int, Int)
            run (Sequent (ViaFree (State h))) = h (5, 2)
            direct = run (k >- f)
        expect "update before the stack" (7, 6) direct
        expect "opposite (-<)" direct (run (viaApply k f))
        expect "rotated (-<)" direct (run (viaRotatedApply k f))
        expect "rotated liftUp" direct (run (viaLiftUp k f))
    , testProperty "rotated application shifts both endpoints of a state query" $ do
        let k :: Coexpr @(Plain BitState) 1 (Local 0 (G Int)) (G Int)
            k = Sequent (Id (+ 1))
            f :: Id (Bool -> Int) (Bool -> Int)
            f = Id (\readAt s -> 2 * readAt s)
            run :: Coexpr @(Plain BitState) 1 (Local 0 (G Int)) (Dn (G Int)) -> [Int]
            run h = case S.unPlain (unSequent h) of
              Costar g -> [g (s, \flag -> if flag then 3 else 5) | s <- [True, False]]
        expect "shifted value arrow" [7, 11] (run (k >- f))
        expect "rotated stack arrow" [7, 11] (run (viaRotatedApply k f))
    , testProperty "a rotated function is a coexponential with reversed arguments" $ do
        let rotateFunction :: V Function -> Int -> Bool
            rotateFunction = withSynOb @(OpModel Counter) @Difference (unRotArrow (obj @(C Difference)))
            evalRot = unRotArrow (coevalL @_ @(Rot Bool) @(Rot Int))
            subtractFrom = unRotArrow (coevalUnivL @_ @(Rot Int) @(Rot Int) (Rev (Op (uncurry (-)))))
        expect "evaluation" True (evalRot (rotateFunction (== 3), 3))
        expect "argument order" 7 (subtractFrom 10 3)
        case (curry @_ @(R Int) @(R Int) (Rev (uncurry (-))), apply @_ @(R Int) @(R Int)) of
          (Rev f, Rev eval) -> expect "reversed tensor" 7 (eval (10, f 3))
    , testProperty "currying Reader uses Writer strength, and conversely for cocurrying" $ do
        let body :: Reader (OP Int) (Int, Int) Int
            body = Reader \(r, (x, a)) -> r + x - a
            curried = curryP @(Writer Int) @Int @Int @Int body
            Reader f = curried
            Reader g = uncurryP @Int @Int curried
            stack :: Writer (OP Int) (OP Int) (OP (Int, Int))
            stack = Writer (Op (\(r, (a, x)) -> r + x - a))
            abstracted = cocurryP @(Reader (OP (OP Int))) @(OP Int) @(OP Int) @(OP Int) stack
            Writer (Op h) = abstracted
            Writer (Op k) = uncocurryP @(OP Int) @(OP Int) abstracted
        expect "curried" 11 (f (10, 4) 3)
        expect "uncurried" 11 (g (10, (4, 3)))
        expect "cocurried" 11 (h (10, 4) 3)
        expect "uncocurried" 11 (k (10, (3, 4)))
    , testProperty "stack abstraction captures one output and application supplies another" $ do
        let outer :: Coexpr @LogStacks 2 (Local 0 Reply) Reply
            outer = Sequent (Rev (Op (Writer (\n -> ([n], n + 1)))))
            arg :: Coexpr @LogStacks 1 (Local 1 Reply) Reply
            arg = Sequent (Rev (Op (Writer (\n -> ([], n * 2)))))
            f :: Coexpr @LogStacks 1 (Local 0 Reply) (OpSyn (F Int :-> F Int :: SYN (ViaFree (Writer [Int])) P))
            f = colam @Reply \(k :: Coexpr @LogStacks 2 (Local 1 Reply) Reply) ->
              liftCoexpr @Reply @(Reply :** Reply) (Rev (Op (uncurry (-)))) (k ** outer)
            applied :: Coexpr @LogStacks 1 '[ '(1, Reply), '(0, Reply)] Reply
            applied = coapply arg f
            Writer abstracted = unRotArrow (unSequent f)
            Writer run = unRotArrow (unSequent applied)
            (log, call) = abstracted 9
        expect "abstraction is pure" [] log
        expect "captured output" ([9], 7) (call 3)
        expect "argument first" ([8], 7) (run (8, 1))
    , testProperty "rotating Kan extensions needs no symmetry" $ do
        let remove :: Nat (Compose [] Identity) []
            remove = Nat \(Compose ys) -> map runIdentity ys
            insert :: Nat [] (Compose [] Identity)
            insert = Nat \ys -> Compose (map Identity ys)
            xs = [1, 2] :: [Int]
            wrapped = Compose (map Identity xs)
        withSynOb @(OpModel Endos) @(OpSyn RanFormula) $
          case uncurryL @(R Identity) @(R []) (curryL @_ @(R []) @(R Identity) (Rev remove)) of
            Rev (Nat run) -> expect "left closure" xs (run wrapped)
        withSynOb @(OpModel Endos) @(OpSyn LanFormula) $
          case (coevalL @_ @(R []) @(R Identity), coevalUnivL @_ @(R Identity) @(R []) (Rev insert)) of
            (Rev (Nat introduce), Rev (Nat factor)) -> expect "left coclosure" (getCompose wrapped) (factor (getCompose (introduce xs)))
    , testProperty "rotation reverses tensor but keeps additive branches in order" $ do
        let source :: Sequent Counter 2 (Local 0 (Top :** (Zero :|| F Int))) (Local 1 (Up (F Int)))
            source = Sequent (ViaForget (State \(s, ((), x)) -> either absurd (\n -> (s + n, n)) x))
            rotated :: Sequent (OpModel Counter) 2 (Local 1 (Dn (G (Rot Int)))) (Local 0 ((Top :&& G (Rot Int)) :** Zero))
            rotated = opSequent source
        case unrotate (unSequent rotated) of
          ViaForget (State run) -> expect "port and state" (7, 2) (run (5, ((), Right 2)))
    , testProperty "joining outputs interleaves private ports and combines shared ports" $ do
        let join = unOp (unmerge @Replies @First @Second)
            ports = (True, (2, (1, 0)))
        expect "shared and private ports" ((True, 1), (True, (2, 0))) (join ports)
    , testProperty "empty contexts join on either side of an abstract context" $ do
        let inputs :: forall (g :: Context Counter). (KnownCtx g) => Env g -> (Env g, Env g)
            inputs x = (unmerge @Counter @'[] @g ((), x), unmerge @Counter @g @'[] (x, ()))
            outputs :: forall (g :: CoContext Counter). (KnownCtx g) => Env g -> (Env g, Env g)
            outputs x = (unmerge @Counter @'[] @g ((), x), unmerge @Counter @g @'[] (x, ()))
        expect "inputs" ((True, 2), (True, 2)) (inputs @'[ '(1, F Int), '(0, F Bool)] (True, 2))
        expect "outputs" ((2, True), (2, True)) (outputs @'[ '(1, G Int), '(0, G Bool)] (2, True))
    , testProperty "rotating either ordered cut preserves port and effect order" $ do
        let f :: State Int Bool (Int, Bool)
            f = State \(s, flag) -> (s + 1, (s, flag))
            g :: State Int (Int, Int) Int
            g = State \(s, (z, a)) -> (s * 2, a - z)
            neg =
              cutN @(Restricted (OpModel Counter)) @(Rot Int) @(Rot Int) @(Rot Int) @(Rot Bool) @(Rot Bool)
                (rotate (ViaForget g))
                (rotate (ViaForget f))
            pos =
              cutP @(Restricted (OpModel (ViaFree (State Int)))) @(Rot Int) @(Rot Int) @(Rot Int) @(Rot Bool) @(Rot Bool)
                (rotate (ViaFree g))
                (rotate (ViaFree f))
        case unrotate neg of
          ViaForget (State run) -> expect "negative" (12, (3, True)) (run (5, (2, True)))
        case unrotate pos of
          ViaFree (State run) -> expect "positive" (12, (3, True)) (run (5, (2, True)))
    , testProperty "exl in the opposite model selects the left branch of a stack" $
        case (unSequent (onLeft route), unSequent (liftCoexpr @(G Int) Left route)) of
          (State f, State direct) -> do
            expect "left branch" (7, ([2], ([], 5))) (f (5, 2))
            expect "precompose with injection" (f (5, 2)) (direct (5, 2))
    , testProperty "a product stack chooses a branch with a captured output" $ do
        let choice :: Coexpr 2 (Local 0 Flag) (NumPort :&& NumPort)
            choice = Sequent (Id (Op (\b -> if b then Left 3 else Right 5)))
            extra :: Coexpr 3 (Local 1 NumPort) NumPort
            extra = Sequent (Id (Op id))
            branch :: (Int -> Int -> Int) -> Coexpr 3 (Local 2 NumPort) NumPort -> Coexpr 3 '[ '(2, NumPort), '(1, NumPort)] NumPort
            branch op k = liftCoexpr @NumPort @(NumPort :** NumPort) (Op (\(n, m) -> op m n)) (k ** extra)
            result :: Coexpr 2 '[ '(1, NumPort), '(0, Flag)] NumPort
            result = coCase choice (branch (+)) (branch (-))
            run = unOp (unId (unSequent result))
            toCommand = liftCoexpr @(F (OP Int)) @NumPort (S.plain (Op id))
            crossed :: Coexpr @Replies 2 '[ '(1, NumPort), '(0, Flag)] (F (OP Int))
            crossed = coCase choice (\k -> toCommand (branch (+) k)) (\k -> toCommand (branch (-) k))
            runCommand = unOp (S.unPlain (unSequent crossed))
        expect "both command branches" [13, 5] [runCommand (10, b) | b <- [True, False]]
        expect "left uses the captured output" 13 (run (10, True))
        expect "right uses the captured output" 5 (run (10, False))
    , testProperty "project a computation product and inject either result" $ do
        let n :: Expr @(Plain (->)) 1 (Local 0 (F Int)) (G Int)
            n = Sequent (S.plain (+ 1))
            flag :: Expr @(Plain (->)) 1 (Local 0 (F Int)) (G Bool)
            flag = Sequent (S.plain (== 0))
            pair = with n flag
            l = S.unPlain (unSequent (S.inl @_ @(G Bool) (S.exl pair)))
            r = S.unPlain (unSequent (S.inr @(G Int) (S.exr pair)))
        expect "left" (Left 4) (l 3)
        expect "right" (Right True) (r 0)
    , testProperty "mapping a computation to Top preserves its effects" $ do
        let step :: Expr @Counter 0 '[] (G Int)
            step = Sequent (ViaForget (State \(s, ()) -> (s + 1, s)))
            ViaForget (State run) = unSequent (S.absorb step)
        expect "state" (6, ()) (run (5, ()))
    , testProperty "copair agrees with rotated with and fills only the missing output" $
        case (unSequent route, unRotArrow (unSequent (with (opStack numbers) (opStack flags)))) of
          (State run, State rotated) -> do
            expect "number" (7, ([2], ([], 5))) (run (5, Left 2))
            expect "flag" (10, ([], ([True], 5))) (run (5, Right True))
            expect "rotate number" (run (5, Left 2)) (rotated (5, Left 2))
            expect "rotate flag" (run (5, Right True)) (rotated (5, Right True))
    , testProperty "copair also accepts commands with a positive input" $ do
        let send :: Coexpr @(ViaFree (State Int)) 1 (Local 0 (G [Int])) (F Int)
            send = Sequent (ViaFree (State \(s, n) -> (s + n, [n])))
            skip :: Coexpr @(ViaFree (State Int)) 1 '[] (F Bool)
            skip = Sequent (ViaFree (State \(s, _) -> (s * 2, ())))
        case unSequent (copair send skip) of
          ViaFree (State run) -> do
            expect "send" (7, [2]) (run (5, Left 2))
            expect "skip" (10, []) (run (5, Right True))
    , testProperty "stack shifts preserve the command and its open outputs" $ do
        let k :: Coexpr @Counter 3 Counters (F Bool)
            k = Sequent (ViaForget (State \(s, b) -> (s + 1, (s, if b then s else 0))))
            rotated :: Expr @(OpModel Counter) 3 (Mirrored Counters) (G (Rot Bool))
            rotated = Sequent (rotate (unSequent k))
            stack = stackThunk k
            State byThunk = unRotArrow (unSequent (thunk rotated))
            ViaForget (State byForce) = unrotate (unSequent (force (opStack stack)))
            State run = unSequent stack
            ViaForget (State restored) = unSequent (stackForce @Counter stack)
            ViaForget (State original) = unSequent k
            State again = unSequent (stackThunk (stackForce @Counter stack))
        expect "both outputs" (6, (5, 0)) (run (5, False))
        expect "rotated thunk" (run (5, False)) (byThunk (5, False))
        expect "rotated force" (restored (5, False)) (byForce (5, False))
        expect "command round trip" (original (5, False)) (restored (5, False))
        expect "stack round trip" (run (5, True)) (again (5, True))
    , testProperty "indexing the dual command coindexes the original" $ do
        let rotated :: Sequent (OpModel Counter) 3 (Local 1 (Dn (G (Rot Int)))) '[ '(2, G (Rot Int)), '(0, G (Rot Bool))]
            rotated = opSequent command
        case unSequent rotated of
          Restricted f -> case index f of
            Kleisli (Rev (Op (State run))) -> expect "ports and state" (7, 3) (run (5, (True, 2)))
    , testProperty "mu at the opposite model agrees with muTilde with a captured input" $ do
        let body :: Body Counter Int Bool
            body (Sequent (Id f)) = Sequent (lmap (second f) (unSequent command))
            run :: Bound Counter Int Bool -> (Int, Int)
            run (Sequent (ViaForget (State f))) = f (5, (True, 2))
        expect "focused input last" (7, 3) (run (viaMu body))
        expect "direct abstraction" (run (muTilde @(F Int) body)) (run (viaMu body))
    ]

-- Bind port 2 while keeping input 0 and output 1.
type Body p a x =
  Expr @p 3 (Local 2 (F a)) (F a)
  -> Sequent p 3 '[ '(2, F a), '(0, F x)] (Local 1 (Up (F a)))
type Bound p a x = In p 2 (Local 0 (F x)) (Local 1 (Up (F a))) (F a)

viaMu
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} {a :: v} {x :: v}
   . (Monoidal v, Promonad vv, Promonad cc, Corepresentable p, Ob a, Ob x)
  => Body p a x -> Bound p a x
viaMu body =
  let dual :: Out (OpModel p) 2 (Local 1 (Dn (G (Rot a)))) (Local 0 (G (Rot x))) (G (Rot a))
      dual = mu @(G (Rot a)) \(k :: Coexpr @(OpModel p) 3 (Local 2 (G (Rot a))) (G (Rot a))) ->
        opSequent (body (Sequent (unRotArrow (unSequent k))))
  in Sequent (unrotate (unSequent dual))

-- Right coclosure supplies the inverse product comparison for tensoring
-- on the right. The common output of the branches feeds the product
-- stack while carrying the other outputs alongside it.
coCase
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s} (a :: SYN p N) b (z :: SYN p s) d g r l t u i j
   . ( RightCoclosed c
     , HasBinaryProducts c
     , Strong RightTensor cc
     , Profunctor p
     , Corepresentable (Arrow p s N)
     , KnownObj a
     , KnownObj b
     , Match d a t i r
     , Match d b u j l
     , Thin (Union r l) r
     , Thin (Union r l) l
     , Unmerge g (Union r l)
     )
  => Coexpr d g (a :&& b)
  -> (t -> Coexpr (Next d t) i z)
  -> (u -> Coexpr (Next d u) j z)
  -> Coexpr d (Union g (Union r l)) z
coCase (Sequent x) f h =
  withCtxOb @p @(Union r l) $
    withSynOb @p @a $
      withSynOb @p @b $
        let left = rmap (obj @(C a) M.** thin @p @(Union r l) @r) (boundCosequent @p @d @r @a f)
            right = rmap (obj @(C b) M.** thin @p @(Union r l) @l) (boundCosequent @p @d @l @b h)
            dist = unOp (distRClosed @(OP (C a)) @(OP (C b)) @(OP (Env (Union r l))))
            select = rmap dist (pairP left right)
        in Judged (compose select (Stack (rmap (unmerge @p @g @(Union r l)) (first' @(Env (Union r l)) x))))

type LogStacks = OpModel (ViaFree (Writer [Int]))
type Reply = G (Rot Int) :: SYN LogStacks N

-- The dual of lam abstracts the leftmost output.
colam
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p N) b d r t h
   . ( LeftCoclosed c
     , Corepresentable cc
     , Promonad cc
     , KnownCtx r
     , KnownObj a
     , Match d a t h r
     )
  => (t -> Coexpr (Next d t) h b) -> Coexpr d r (b :<<- a)
colam body =
  withCtxOb @p @r $
    withSynOb @p @a $
      let (k, wiring) = patternWiring @p @d @a @t @h @r
      in Sequent (arr (coevalUnivL @c @(C a) @(Env r) (coindex (rmap wiring (unSequent (body k))))))

coapply
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p N) b d g h
   . (LeftCoclosed c, Promonad cc, Corepresentable cc, PremonoidalProfunctor cc, KnownObj a, KnownObj b, Unmerge g h)
  => Coexpr d g a -> Coexpr d h (b :<<- a) -> Coexpr d (Union g h) b
coapply x f =
  withSynOb @p @a $
    withSynOb @p @b $
      withObCorep @cc @(C b) $
        Sequent (unSequent (x ** f) . cotabulate @cc @(C b) (coevalL @c @(cc %% C b) @(C a)))

-- Inverse pairs when the proadjunction unit and counit respect the action.
curryP
  :: forall {v} q (a :: v) x b {p :: CAT v}
   . (RightClosed v, Proadjunction q p, Strong RightTensor q, Ob x, Ob a)
  => p (x ** a) b -> p x (a ~~> b)
curryP f = case Adj.unit @q @p @x of
  u :.: v -> u // rmap (curry @_ @_ @a (Adj.counit (first' @a v :.: f))) u

uncurryP
  :: forall {v} (a :: v) b {x} {p :: CAT v}
   . (RightClosed v, Strong RightTensor p, Ob a, Ob b)
  => p x (a ~~> b) -> p (x ** a) b
uncurryP f = rmap (apply @v @a @b) (first' @a f)

cocurryP
  :: forall {c} q (a :: c) x b {p :: CAT c}
   . (LeftCoclosed c, Proadjunction p q, Strong Tensor q, Ob x, Ob a)
  => p b (a ** x) -> p (b <<~ a) x
cocurryP f = case Adj.unit @p @q @x of
  v :.: u -> u // lmap (coevalUnivL @_ @a @_ (Adj.counit (f :.: second' @a v))) u

uncocurryP
  :: forall {c} (a :: c) b {x} {p :: CAT c}
   . (LeftCoclosed c, Strong Tensor p, Ob a, Ob b)
  => p (b <<~ a) x -> p b (a ** x)
uncocurryP f = lmap (coevalL @c @b @a) (second' @a f)
