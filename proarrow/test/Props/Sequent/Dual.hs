{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# OPTIONS_GHC -O0 #-}

module Props.Sequent.Dual (test) where

import Data.Bifunctor (second)
import Data.Functor.Compose (Compose (..))
import Data.Functor.Identity (Identity (..))
import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Nat (Nat1)
import Data.Void (absurd)
import GHC.TypeNats (type (+))
import Proarrow.Adjunction (AdjComonad (..), Proadjunction, bindP)
import Proarrow.Adjunction qualified as Adj
import Proarrow.Category.Instance.FinRel (FINREL (FR), FinRel)
import Proarrow.Category.Instance.Kleisli (Kleisli (..), KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Instance.Kleisli qualified as K
import Proarrow.Category.Instance.Nat (Nat (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Monoidal (Monoidal, Tensor, type (**))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..), uncurryL)
import Proarrow.Category.Monoidal.Coclosed (LeftCoclosed (..))
import Proarrow.Category.Monoidal.Cut qualified as Cut
import Proarrow.Category.Monoidal.Rev (REV (..), Rev (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..), Strong, first', second')
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts)
import Proarrow.Colimit.Initial (HasInitialObject (initiate))
import Proarrow.Core (CAT, CategoryOf (Ob), Hom, Profunctor (..), Promonad (..), obj, rmap, (//))
import Proarrow.Limit.Terminal (HasTerminalObject (terminate))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (pattern Costar)
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.State (State, pattern State)
import Proarrow.Promonad.Writer (Writer (..))
import Proarrow.Testing (expect)
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent (Flip, Mirrored, OpModel, OpSyn, copair, withOpSyn)
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples (BitState)
import Proarrow.Tools.Sequent.Internal.Additive (exl, with)
import Proarrow.Tools.Sequent.Internal.Context hiding (Mirrored)
import Proarrow.Tools.Sequent.Internal.Pattern (mu, muTilde)
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax hiding (Flip, OpModel, OpSyn, withOpSyn)
import Proarrow.Tools.Sequent.Internal.Term
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude (Bool (..), Either (..), Int, either, map, uncurry, ($), (*), (+), (-), (==))

-- Derive precomposition with the left injection from expression projection.
viaExl
  :: forall {sc} {c} {v} {p :: Model c v} {d :: CoContext p} {a :: Form p N} {b} {depth}
   . (Profunctor p, KnownCtx d, KnownObj a, KnownObj b, HasBinaryCoproducts c)
  => Coexpr sc depth d (a :|| b) -> Coexpr sc depth d a
viaExl k =
  withOpSyn @p @(ToOp a) $
    withOpSyn @p @(ToOp b) $
      withMirror @p @d $
        let productPort :: Expr @(OpModel p) sc depth (Mirrored d) (OpSyn (ToOp a) :&& OpSyn (ToOp b))
            productPort = reindexTerm (Sqt.opJudgement k)
        in Sqt.unopJudgement (exl productPort)

type Counter = KleisliForget (State Int)
type Counters = '[ '(1, Up (F Int)), '(0, Up (F Int))] :: CoContext Counter
type Function = F Int :-> F Bool :: Form Counter P
type Difference = OpSyn (ToOp Function)

-- Keep the entire tensor in the opposite category until the outer boundary.
type OppositeTensor = ToOp (F Int) :** (ToOp (F Bool) :|| Zero) :: SYN Opposite Counter P

-- Composition of endofunctors has no symmetry. These two rotations
-- respectively use the left coexponential and the left internal hom.
type Endos = (Nat :: CAT (Type -> Type))
type RanFormula = F Identity :-> F [] :: Form Endos P
type LanFormula = F [] :<- F Identity :: Form Endos P

command :: Sequent Counter () 3 '[ '(2, F Int), '(0, F Bool)] (Local 1 (Up (F Int)))
command = Sequent (KleisliForget (State \(s, (flag, n)) -> (s + n, if flag then s - n else n)))

-- Each branch supplies its private port and the shared output.
numbers :: Coexpr @(->) () 3 '[ '(2, G [Int]), '(0, G Int)] (G Int)
numbers = Sequent (\n -> ([n], n))
flags :: Coexpr @(->) () 3 '[ '(1, G [Bool]), '(0, G Int)] (G Bool)
flags = Sequent (\flag -> ([flag], if flag then 1 else 0))
route :: Coexpr @(->) () 3 '[ '(2, G [Int]), '(1, G [Bool]), '(0, G Int)] (G Int :|| G Bool)
route = copair numbers flags

-- The opposite of Hask makes sharing observable as copying. The two
-- branches interleave their private ports and both use output 3.
type RelPort = G (OP (FR Nat1)) :: Form (Op FinRel) N
type Replies = (Op (->))
type NumPort = G (OP Int) :: Form Replies N
type RotNum = OpSyn (ToOp NumPort)
type Flag = G (OP Bool) :: Form Replies N
type First = '[ '(3, G (OP Bool)), '(1, G (OP Int))] :: CoContext Replies
type Second = '[ '(3, G (OP Bool)), '(2, G (OP Int)), '(0, G (OP Int))] :: CoContext Replies

-- On Kleisli endpoints the opposite action is ordinary (-$).
-- The assembled stack already contains the wiring of delta, so expose
-- its whole output as a single input in the opposite category.
viaApply
  :: forall {sc} {c} (p :: CAT c) a b d delta
   . (Promonad p)
  => Coexpr @(KleisliFree p) sc d delta (G b) -> p a b -> Coexpr @(KleisliFree p) sc d delta (Dn (G a))
viaApply (Sequent k) f =
  let x :: Expr @(KleisliForget (Op p)) sc d (Local 0 (F (OP (Env delta)))) (F (OP b))
      x = Sequent (Op k)
      result :: Expr @(KleisliForget (Op p)) sc d (Local 0 (F (OP (Env delta)))) (Up (F (OP a)))
      result = Kleisli (Op f) Sqt.-$ x
  in case unSequent result of KleisliForget (Op g) -> Sequent (KleisliFree g)

-- For arbitrary endpoints, rotate the shifted lift itself.
viaLiftUp
  :: forall {sc} {v} {c} {p :: Model c v} {b :: Form p N} {a :: Form p P} d delta
   . (Representable p, KnownObj a, KnownObj b, KnownCtx delta)
  => Coexpr sc d delta b -> (Hom v) (V a) (V (Dn b)) -> Coexpr sc d delta a
viaLiftUp k f = Sqt.unopJudgement (liftUp @(OpSyn (ToOp a)) (Rev (Op f)) (Sqt.opJudgement k))

viaRotatedApply
  :: forall {sc} {v} {c} {p :: Model c v} {b :: Form p N} a d delta
   . (Representable p, KnownObj b, KnownCtx delta)
  => Coexpr sc d delta b -> (Hom v) (V (Dn (G a :: Form p N))) (V (Dn b)) -> Coexpr sc d delta (Dn (G a :: Form p N))
viaRotatedApply k f =
  let result :: Expr @(OpModel p) sc d (Mirrored delta) (Up (F (Rot a)))
      result = Rev (Op f) Sqt.-$ Sqt.opJudgement k
  in Sqt.unopJudgement (reindexTerm result)

test :: TestTree
test =
  testGroup
    "dual model"
    [ testProperty "right feedback threads the last wire through coinduced commands" $ do
        let body :: (Bool, Int) -> (Int, Int)
            body (flag, u) = (2 * u, if flag then 6 else 3)
            feedback :: forall p. (Costrong RightTensor p) => p (Bool, Int) (Int, Int) -> p Bool Int
            feedback = coact @RightTensor @p @(R Int)
            AdjComonad run = feedback (AdjComonad @(Bool, Int) body)
            AdjComonad (KleisliFree runFree) = feedback (AdjComonad @(Bool, Int) (KleisliFree body))
        expect "functions" [12, 6] (map (feedback body) [True, False])
        expect "coinduction" [12, 6] (map run [True, False])
        expect "free coinduction" [12, 6] (map runFree [True, False])
    , testProperty "tuple binding reorders stacks just like explicit tensor" $ do
        let left :: Coexpr @(->) () 2 (Local 0 (G Int)) (G Int)
            left = Sequent (+ 1)
            right :: Coexpr @(->) () 2 (Local 1 (G Int)) (G Int)
            right = Sequent (* 2)
            paired, explicit :: Coexpr @(->) () 2 '[ '(1, G Int), '(0, G Int)] (G Int :** G Int)
            paired = Sqt.do
              (x, y) <- (left, right)
              (y, x)
            explicit = Sqt.do
              (x, y) <- left ** right
              (y, x)
            discard :: Int -> ()
            discard _ = ()
            mixed :: Coexpr @(->) () 2 (Local 0 (G Int)) (G Int :** G Int :** G Int)
            mixed = Sqt.do
              (x, y, z) <- (discard, left, discard)
              (z, y, x)
            mixedRun = unSequent mixed
            f = unSequent paired
            h = unSequent explicit
        expect "stack between constants" 5 (mixedRun ((3, 4), 7))
        expect "output order" (6, 8) (f (3, 7))
        expect "explicit tensor" (h (3, 7)) (f (3, 7))
    , testProperty "bare statements discard values and supply empty stacks without taking a port" $ do
        let stepV :: Expr @(->) () 1 (Local 0 (F Int)) (F Int)
            stepV = Sequent (+ 1)
            stack :: Coexpr @(->) () 1 (Local 0 (G [Int])) (G [Int])
            stack = Sequent (7 :)
            end :: Coexpr @(->) () 1 '[] (G ())
            end = Sequent id
            values :: Expr @(->) () 1 (Local 0 (F Int)) (F Int)
            values = Sqt.do
              stepV
              stepV
            stacks :: Coexpr @(->) () 1 (Local 0 (G [Int])) (G ())
            stacks = Sqt.do
              stack
              end
            f = unSequent values
            k = unSequent stacks
        expect "discard" 6 (f 5)
        expect "empty stack" [7] (k ())
    , testProperty "the result selects the side for tuples of constants" $ do
        let number :: Int -> () -> Int
            number n () = n
            discard :: Int -> ()
            discard _ = ()
            values :: Expr @(->) () 0 '[] (F Int :** F Int)
            values = Sqt.do
              (x, y) <- (number 3, number 7)
              (y, x)
            stacks :: Coexpr @(->) () 0 '[] (G Int :** G Int)
            stacks = Sqt.do
              (x, y) <- (discard, discard)
              (y, x)
            f = unSequent values
            k = unSequent stacks
        expect "values" (7, 3) (f ())
        expect "stacks" () (k (3, 7))
    , testProperty "base arrows lift on both sides without changing state" $ do
        let f :: Int -> Int
            f n = 2 * n
            k :: Coexpr @(KleisliFree (State Int)) () 1 (Local 0 (G Int)) (G Int)
            k = Sequent (+ 1)
            x :: Expr @(KleisliForget (State Int)) () 1 (Local 0 (F Int)) (F Int)
            x = Sequent (+ 1)
            pureV = unSequent (f Sqt.-< x)
            pureC = unSequent (k >- f)
            KleisliForget (State runV) = unSequent (K.arr f Sqt.-$ x)
            KleisliFree (State runC) = unSequent (k $- K.arr f)
        expect "pure value" 6 (pureV 2)
        expect "pure stack" 5 (pureC 2)
        expect "shifted value" (7, 6) (runV (7, 2))
        expect "shifted stack" (7, 5) (runC (7, 2))
    , testProperty "bind agrees with positive cut at an empty cocontext" $ do
        let f :: State Int Int Int
            f = State \(s, x) -> (s + x, s - x)
            g :: State Int (Int, Int) Int
            g = State \(s, (z, a)) -> (s * 2, z - a + s)
            byAction :: State Int (Int, Int) Int
            byAction = KP.proc @(F Int :** F Int) @(F Int) \(z, x) -> Sqt.do
              a <- Kleisli f Sqt.-$ x
              Kleisli g Sqt.-$ (z, a)
            State byBind = byAction
            KleisliForget (State byCut) =
              bindP @Counter @Int @Int (KleisliForget f) (KleisliForget g)
        expect "effect order and capture" (14, 15) (byBind (5, (11, 2)))
        expect "cut" (byBind (5, (11, 2))) (byCut (5, (11, 2)))
    , testProperty "stack application agrees with opposite arrow application and rotated liftUp" $ do
        let k :: Coexpr @(KleisliFree (State Int)) () 1 (Local 0 (G Int)) (G Int)
            k = Sequent (\n -> 2 * n)
            f :: State Int Int Int
            f = State \(s, n) -> (s + n, s - n)
            run :: Coexpr @(KleisliFree (State Int)) () 1 (Local 0 (G Int)) (Dn (G Int)) -> (Int, Int)
            run (Sequent (KleisliFree (State h))) = h (5, 2)
            direct = run (k $- Kleisli f)
        expect "update before the stack" (7, 6) direct
        expect "opposite (-$)" direct (run (viaApply k f))
        expect "rotated (-$)" direct (run (viaRotatedApply k (Kleisli f)))
        expect "rotated liftUp" direct (run (viaLiftUp k (Kleisli f)))
    , testProperty "rotated application shifts both endpoints of a state query" $ do
        let k :: Coexpr @BitState () 1 (Local 0 (G Int)) (G Int)
            k = Sequent (+ 1)
            f :: (Bool -> Int) -> (Bool -> Int)
            f readAt s = 2 * readAt s
            run :: Coexpr @BitState () 1 (Local 0 (G Int)) (Dn (G Int)) -> [Int]
            run h = case unSequent h of
              Costar g -> [g (s, \flag -> if flag then 3 else 5) | s <- [True, False]]
        expect "shifted value arrow" [7, 11] (run (k $- f))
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
        let outer :: Coexpr @LogStacks () 2 (Local 0 Reply) Reply
            outer = Sequent (Rev (Op (+ 1)))
            arg :: Coexpr @LogStacks () 1 (Local 1 Reply) Reply
            arg = Sequent (Rev (Op (* 2)))
            f :: Coexpr @LogStacks () 1 (Local 0 Reply) (OpSyn (ToOp (F Int :-> F Int :: Form (->) P)))
            f = Sqt.colam @Reply body
            body :: Coexpr @LogStacks () 2 (Local 1 Reply) Reply -> Coexpr @LogStacks () 2 '[ '(1, Reply), '(0, Reply)] Reply
            body k =
              liftCoexpr @Reply @(Reply :** Reply) (Rev (Op (uncurry (-)))) (k ** outer)
            applied :: Coexpr @LogStacks () 1 '[ '(1, Reply), '(0, Reply)] Reply
            applied = Sqt.coapply arg f
            abstracted = unRotArrow (unSequent f)
            run = unRotArrow (unSequent applied)
        expect "rotated lam" (abstracted 9 3) (unRotArrow (unSequent (viaLam body)) 9 3)
        expect "captured output" 7 (abstracted 9 3)
        expect "argument first" 7 (run (8, 1))
    , testProperty "colam binds a pair and coapply supplies both stacks" $ do
        let swap :: Coexpr @LogStacks () 2 '[] ((Reply :** Reply) :<<- (Reply :** Reply))
            swap = Sqt.colam @(Reply :** Reply) \(x, y) -> (y, x)
            first :: Coexpr @LogStacks () 1 (Local 1 Reply) Reply
            first = Sequent (Rev (Op (+ 1)))
            secondStack :: Coexpr @LogStacks () 1 (Local 0 Reply) Reply
            secondStack = Sequent (Rev (Op (* 2)))
            applied = Sqt.coapply (first, secondStack) swap
        expect "swapped" (9, 6) (unRotArrow (unSequent applied) (3, 8))
    , testProperty "rotating Kan extensions needs no symmetry" $ do
        let remove :: Nat (Compose [] Identity) []
            remove = Nat \(Compose ys) -> map runIdentity ys
            insert :: Nat [] (Compose [] Identity)
            insert = Nat \ys -> Compose (map Identity ys)
            xs = [1, 2] :: [Int]
            wrapped = Compose (map Identity xs)
        withSynOb @(OpModel Endos) @(OpSyn (ToOp RanFormula)) $
          case uncurryL @(R Identity) @(R []) (curryL @_ @(R []) @(R Identity) (Rev remove)) of
            Rev (Nat run) -> expect "left closure" xs (run wrapped)
        withSynOb @(OpModel Endos) @(OpSyn (ToOp LanFormula)) $
          case (coevalL @_ @(R []) @(R Identity), coevalUnivL @_ @(R Identity) @(R []) (Rev insert)) of
            (Rev (Nat introduce), Rev (Nat factor)) -> expect "left coclosure" (getCompose wrapped) (factor (getCompose (introduce xs)))
    , testProperty "the opposite endpoint keeps tensor order and turns sums into products" $ do
        let run = synOb @Counter @(FromOp OppositeTensor)
            Op opposite = synOb @Counter @OppositeTensor
            rotated = withOpSyn @Counter @OppositeTensor (synOb @(OpModel Counter) @(OpSyn OppositeTensor))
        expect "same endpoint" (3, (True, ())) (run (3, (True, ())))
        expect "opposite endpoint" (3, (True, ())) (opposite (3, (True, ())))
        case rotated of
          Rev (Op f) -> expect "rotated endpoint" (3, (True, ())) (f (3, (True, ())))
    , testProperty "rotation reverses tensor but keeps additive branches in order" $ do
        let _tensorObject
              :: forall {u} {p} {s :: SIDE p u} {dir} (a :: SYN dir p s) b r
               . (KnownVariance dir, M.Premonoidal u, M.Premonoidal (Viewed dir u), KnownObj a, KnownObj b)
              => ((KnownObj (a :** b)) => r) -> r
            _tensorObject r = r
            _thunkObject
              :: forall {p} {dir} (a :: SYN dir p P) r
               . (KnownVariance dir, Corepresentable p, Representable p, KnownObj a)
              => ((KnownObj (Dn (Up a))) => r) -> r
            _thunkObject r = r
            _shifts
              :: forall {p} {dir} {a :: SYN dir p P} {b :: SYN dir p N}
               . '(OpSyn (Up a), OpSyn (Dn b)) :~: '(Dn (OpSyn a), Up (OpSyn b))
            _shifts = Refl
            _negations
              :: forall {p} {a :: Form p P} {b :: SYN Opposite p N}
               . '(OpSyn (Neg a), OpSyn (CoNeg b)) :~: '(CoNeg (OpSyn a), Neg (OpSyn b))
            _negations = Refl
            _variance
              :: forall {p} {s} {a :: Form p s} {b :: SYN Opposite p s}
               . '(OpSyn (ToOp a), OpSyn (FromOp b)) :~: '(FromOp (OpSyn a), ToOp (OpSyn b))
            _variance = Refl
            _zero
              :: forall {u} {p} {s :: SIDE p u} {dir :: Variance}
               . OpSyn (Zero :: SYN dir p s) :~: (Zero :: SYN (Flip dir) (OpModel p) (Mirror s))
            _zero = Refl
            source :: Sequent Counter () 2 (Local 0 (Top :** (Zero :|| F Int))) (Local 1 (Up (F Int)))
            source = Sequent (KleisliForget (State \(s, ((), x)) -> either absurd (\n -> (s + n, n)) x))
            rotated
              :: Sequent
                   (OpModel Counter)
                   ()
                   2
                   (Local 1 (FromOp (Dn (ToOp (G (Rot Int))))))
                   (Local 0 (FromOp ((Zero :|| ToOp (G (Rot Int))) :** ToOp Zero)))
            rotated = Sqt.opJudgement source
        case unrotate (unSequent rotated) of
          KleisliForget (State run) -> expect "port and state" (7, 2) (run (5, ((), Right 2)))
    , testProperty "joining outputs interleaves private ports and combines shared ports" $ do
        let join = unOp (unmerge @Replies @First @Second)
            ports = (True, (2, (1, 0)))
        expect "shared and private ports" ((True, 1), (True, (2, 0))) (join ports)
    , testProperty "empty contexts join on either side of an abstract context" $ do
        let inputs :: forall (g :: Context Counter). (KnownCtx g) => Env g -> (Env g, Env g)
            inputs x = (unmerge @Counter @'[] @g ((), x), unmerge @Counter @g @'[] (x, ()))
            outputs :: forall (g :: CoContext (->)). (KnownCtx g) => Env g -> (Env g, Env g)
            outputs x = (unmerge @(->) @'[] @g ((), x), unmerge @(->) @g @'[] (x, ()))
        expect "inputs" ((True, 2), (True, 2)) (inputs @'[ '(1, F Int), '(0, F Bool)] (True, 2))
        expect "outputs" ((2, True), (2, True)) (outputs @'[ '(1, G Int), '(0, G Bool)] (2, True))
    , testProperty "rotating a command pair reverses ports and effects" $ do
        let f :: KleisliForget (Writer [Int]) Int (K.KL Int)
            f = KleisliForget (Writer (\x -> ([1], x + 1)))
            g :: KleisliForget (Writer [Int]) Bool (K.KL Bool)
            g = KleisliForget (Writer ([2],))
            run :: KleisliForget (Writer [Int]) a (K.KL b) -> a -> ([Int], b)
            run (KleisliForget (Writer h)) = h
            direct = lower (pairTerms (Command f) (Command g))
            rotated = unrotate (lower (pairTerms (Command (rotate f)) (Command (rotate g))))
        expect "direct" ([1, 2], (4, True)) (run direct (3, True))
        expect "rotation" ([2, 1], (True, 4)) (run rotated (True, 3))
    , testProperty "rotating either cut reverses the order of the ports" $ do
        let f flag = (3 :: Int, flag)
            g (z, a) = a - z
            neg = Cut.cutWithN @(OpModel (->)) @(Rot Int) @(Rot Int) @(Rot Int) @(Rot Bool) @(Rot Bool) (rotate g) (rotate f)
            pos =
              Cut.cutWithP @(OpModel (->)) @(Rot Int) @(Rot Int) @(Rot Int) @(Rot Bool) @(Rot Bool) (rotate g) (rotate f)
        expect "negative" (1, True) (unrotate neg (2, True))
        expect "positive" (1, True) (unrotate pos (2, True))
    , testProperty "exl in the opposite model selects the left branch of a stack" $
        case (unSequent (viaExl route), unSequent (Sqt.onLeft route)) of
          (f, direct) -> do
            expect "left branch" ([2], ([], 2)) (f 2)
            expect "precompose with injection" (f 2) (direct 2)
            expect "right branch" ([], ([True], 1)) (unSequent (Sqt.onRight route) True)
    , testProperty "coCase matches an embedded product with distinct component types" $ do
        let choice :: Coexpr () 1 (Local 0 Flag) (G (OP (Either Int Bool)))
            choice = Sequent (Op (\b -> if b then Left 3 else Right False))
            result :: Coexpr () 1 (Local 0 Flag) NumPort
            result = Sqt.coCase choice id (liftCoexpr (Op (\b -> if b then 1 else 0)))
            run = unOp (unSequent result)
        expect "integer destination" 3 (run True)
        expect "Boolean destination" 0 (run False)
    , testProperty "a product stack chooses a branch with a captured output" $ do
        let choice :: Coexpr () 2 (Local 0 Flag) (NumPort :&& NumPort)
            choice = Sequent (Op (\b -> if b then Left 3 else Right 5))
            extra :: Coexpr () 3 (Local 1 NumPort) NumPort
            extra = Sequent (Op id)
            branch
              :: (Int -> Int -> Int) -> Coexpr () 3 (Local 2 NumPort) NumPort -> Coexpr () 3 '[ '(2, NumPort), '(1, NumPort)] NumPort
            branch op k = liftCoexpr @NumPort @(NumPort :** NumPort) (Op (\(n, m) -> op m n)) (k ** extra)
            result :: Coexpr () 2 '[ '(1, NumPort), '(0, Flag)] NumPort
            result = Sqt.coCase choice (branch (+)) (branch (-))
            run = unOp (unSequent result)
            paired :: Coexpr () 2 '[ '(1, NumPort), '(0, Flag)] (NumPort :** NumPort)
            paired = Sqt.coCase choice (,extra) (extra,)
            rotatedChoice :: Expr @(OpModel Replies) () 2 (Mirrored (Local 0 Flag)) (RotNum :|| RotNum)
            rotatedChoice = reindexTerm (Sqt.opJudgement choice)
            rotated :: Expr @(OpModel Replies) () 2 (Mirrored '[ '(1, NumPort), '(0, Flag)]) RotNum
            rotated =
              Sqt.caseOf
                rotatedChoice
                (\x -> Sqt.opJudgement (branch (+) (Sqt.unopJudgement x)))
                (\x -> Sqt.opJudgement (branch (-) (Sqt.unopJudgement x)))
            viaCase :: Coexpr () 2 '[ '(1, NumPort), '(0, Flag)] NumPort
            viaCase = Sqt.unopJudgement rotated
            toCommand = liftCoexpr @(F (OP Int)) @NumPort (Op id)
            crossed :: Coexpr @Replies () 2 '[ '(1, NumPort), '(0, Flag)] (F (OP Int))
            crossed = Sqt.coCase choice (\k -> toCommand (branch (+) k)) (\k -> toCommand (branch (-) k))
            runCommand = unOp (unSequent crossed)
        expect "tuple branches" [(3, 10), (10, 5)] [unOp (unSequent paired) (10, b) | b <- [True, False]]
        expect "rotated caseOf" [run (10, b) | b <- [True, False]] [unOp (unSequent viaCase) (10, b) | b <- [True, False]]
        expect "both command branches" [13, 5] [runCommand (10, b) | b <- [True, False]]
        expect "left uses the captured output" 13 (run (10, True))
        expect "right uses the captured output" 5 (run (10, False))
    , testProperty "a closed additive morphism works at either end" $ do
        let first = unSequent (Sqt.onFst @_ @(G Bool) numbers)
            secondPort = unSequent (Sqt.onSnd @(G Int) flags)
            roundTrip
              :: forall {p} {s} (a :: Form p s) (b :: Form p s)
               . (KnownSide s, KnownObj a, KnownObj b)
              => Morphism () 0 a b -> Morphism () 0 a b
            roundTrip f = Sqt.unopJudgement (Sqt.opJudgement f)
            select :: Morphism @(->) () 0 (F Int :&& F Bool) (F Int :|| F Bool)
            select = plug (roundTrip Sqt.projectRight) (roundTrip Sqt.injectRight)
        expect "first destination" ([3], 3) (first (3, True))
        expect "second destination" ([True], 1) (secondPort (3, True))
        expect "compose closed morphisms" (Right True) (unSequent select (3, True))
    , testProperty "initial and terminal maps rotate into each other" $ do
        let k :: Coexpr @Replies () 1 (Local 0 Flag) Flag
            k = Sequent (Op id)
            x :: Expr @(->) () 1 (Local 0 (F Bool)) (F Bool)
            x = Sequent id
        expect "initial stack" () (unOp (unSequent (Sqt.onZero k)) True)
        expect "terminal value" () (unSequent (Sqt.absorb x) False)
    , testProperty "onTop absorbs the other destination and retains its port" $ do
        let top :: Coexpr () 1 '[] (Top :: Form (Op FinRel) N)
            top = Sequent (Op terminate)
            port :: Coexpr () 1 (Local 0 RelPort) RelPort
            port = Sequent (Op id)
            result = Sqt.onTop @RelPort (top, port)
            plugged = plug (Sqt.toTop @RelPort) (top Sqt.** port)
            pair = Sqt.runCoexpr @Zero @(RelPort :** RelPort) \(k, l) -> Sqt.onZero (k, l)
            z :: Expr () 1 '[] (Zero :: Form (OpModel (Op FinRel)) P)
            z = reindexTerm (Sqt.opJudgement top)
            rotated = Sqt.absurd @(OpSyn (ToOp RelPort)) (Sqt.opJudgement port, z)
            middle = Sqt.onTop @RelPort (port, top, Sqt.onTop @RelPort top)
        expect "initial pair" terminate (unOp pair)
        expect "plug toTop" (unOp (unSequent result)) (unOp (unSequent plugged))
        expect "middle destination" (unOp (unSequent result)) (unOp (unSequent middle))
        expect "empty relation" (initiate . terminate) (unOp (unSequent result))
        expect "rotated absurd" (unOp (unSequent result)) (unOp (unRotArrow (unSequent rotated)))
    , testProperty "project a computation product and inject either result" $ do
        let n :: Expr @(->) () 1 (Local 0 (F Int)) (G Int)
            n = Sequent (+ 1)
            flag :: Expr @(->) () 1 (Local 0 (F Int)) (G Bool)
            flag = Sequent (== 0)
            pair = with n flag
            l = unSequent (Sqt.inl @_ @(G Bool) (Sqt.exl pair))
            r = unSequent (Sqt.inr @(G Int) (Sqt.exr pair))
        expect "left" (Left 4) (l 3)
        expect "right" (Right True) (r 0)
    , testProperty "copair agrees with rotated with and fills only the missing output" $
        case (unSequent route, unRotArrow (unSequent (with (Sqt.opJudgement numbers) (Sqt.opJudgement flags)))) of
          (run, rotated) -> do
            expect "number" ([2], ([], 2)) (run (Left 2))
            expect "flag" ([], ([True], 1)) (run (Right True))
            expect "rotate number" (run (Left 2)) (rotated (Left 2))
            expect "rotate flag" (run (Right True)) (rotated (Right True))
    , testProperty "copair also accepts commands with a positive input" $ do
        let send :: Coexpr @(KleisliFree (State Int)) () 1 (Local 0 (G [Int])) (Dn (G Int))
            send = Sequent (KleisliFree (State \(s, n) -> (s + n, [n])))
            doubleState :: Coexpr @(KleisliFree (State Int)) () 1 '[] (Dn (G Bool))
            doubleState = Sequent (KleisliFree (State \(s, _) -> (s * 2, ())))
            dispatch = copair send doubleState
        case unSequent (Sqt.onLeft dispatch) of
          KleisliFree (State run) -> expect "left command" (7, [2]) (run (5, 2))
        case unSequent (Sqt.onRight dispatch) of
          KleisliFree (State run) -> expect "right command" (10, []) (run (5, True))
        case unSequent dispatch of
          KleisliFree (State run) -> do
            expect "send" (7, [2]) (run (5, Left 2))
            expect "doubleState" (10, []) (run (5, Right True))
    , testProperty "stack shifts preserve the command and its open outputs" $ do
        let k :: Coexpr @Counter () 3 Counters (F Bool)
            k = Sequent (KleisliForget (State \(s, b) -> (s + 1, (s, if b then s else 0))))
            rotated :: Expr @(OpModel Counter) () 3 (Mirrored Counters) (G (Rot Bool))
            rotated = reindexTerm (Sqt.opJudgement k)
            stack = asStack k
            Kleisli (State byThunk) = unRotArrow (unSequent (thunk rotated))
            suspended :: Expr @(OpModel Counter) () 3 (Mirrored Counters) (Dn (G (Rot Bool)))
            suspended = reindexTerm (Sqt.opJudgement stack)
            KleisliForget (State byForce) = unrotate (unSequent (force suspended))
            Kleisli (State run) = unSequent stack
            KleisliForget (State restored) = unSequent (asConsumer @Counter stack)
            KleisliForget (State original) = unSequent k
            Kleisli (State again) = unSequent (asStack (asConsumer @Counter stack))
            x :: Expr @Counter () 3 (Local 0 (F Bool)) (F Bool)
            x = Sequent id
            KleisliForget (State positive) = unSequent (asConsumer stack <| x)
            KleisliForget (State negative) = unSequent (asStack k <| give x)
        expect "positive cut" (original (5, False)) (positive (5, False))
        expect "negative cut" (original (5, False)) (negative (5, False))
        expect "both outputs" (6, (5, 0)) (run (5, False))
        expect "rotated thunk" (run (5, False)) (byThunk (5, False))
        expect "rotated force" (restored (5, False)) (byForce (5, False))
        expect "command round trip" (original (5, False)) (restored (5, False))
        expect "stack round trip" (run (5, True)) (again (5, True))
    , testProperty "indexing the dual command coindexes the original" $ do
        let rotated = Sqt.opJudgement command
        case unSequent rotated of
          f -> case index f of
            Rev (Op (Kleisli (State run))) -> expect "ports and state" (7, 3) (run (5, (True, 2)))
    , testProperty "a value morphism rotates to a stack morphism" $ do
        let value :: Morphism @(->) () 0 (F Int) (F Bool)
            value = Sequent (== 4)
            stack = Sqt.opJudgement value
            restored :: Morphism @(->) () 0 (F Int) (F Bool)
            restored = Sqt.unopJudgement stack
        expect "rotated" True (unRotArrow (unSequent stack) 4)
        expect "restored" False (unSequent restored 3)
    , testProperty "mu at the opposite model agrees with muTilde with a captured input" $ do
        let body :: Body Counter Int Bool
            body (Sequent f) = Sequent (lmap (second f) (unSequent command))
            run :: Bound Counter Int Bool -> (Int, Int)
            run (Sequent (KleisliForget (State f))) = f (5, (True, 2))
        expect "round trip with a captured input" (7, 3) (run (Sqt.unopJudgement (Sqt.opJudgement (viaMu body))))
        expect "focused input last" (7, 3) (run (viaMu body))
        expect "direct abstraction" (run (muTilde @(F Int) body)) (run (viaMu body))
    ]

-- Bind port 2 while keeping input 0 and output 1.
type Body p a x =
  Expr @p () 3 (Local 2 (F a)) (F a)
  -> Sequent p () 3 '[ '(2, F a), '(0, F x)] (Local 1 (Up (F a)))
type Bound p a x = In p () 2 (Local 0 (F x)) (Local 1 (Up (F a))) (F a)

viaMu
  :: forall {c} {v} {p :: Model c v} {a :: v} {x :: v}
   . (Monoidal v, Corepresentable p, Ob a, Ob x)
  => Body p a x -> Bound p a x
viaMu body =
  let dual = mu @(OpSyn (ToOp (F a :: Form p P))) \k ->
        Sqt.opJudgement (body (Sqt.unopJudgement k))
  in Sqt.unopJudgement dual

type LogStacks = OpModel (->)
type Reply = G (Rot Int) :: Form LogStacks N

-- Rotate the same body through lam. The captured output becomes an
-- input, and the fresh stack is the inverse rotation of lam's variable.
-- lam uses only the object of its result. Embedding it as G (C b)
-- makes rotation reduce without a KnownObj dictionary for b.
viaLam
  :: forall {sc} {c} {v} {p :: Model c v} (a :: Form p N) (b :: Form p N) d r
   . (LeftCoclosed c, KnownObj a, KnownCtx r)
  => (Coexpr @p sc (d + 1) (Local d a) a -> Coexpr @p sc (d + 1) ('(d, a) ': r) b)
  -> Coexpr @p sc d r (b :<<- a)
viaLam body =
  withOpSyn @p @(ToOp a) $
    withMirror @p @r $
      let focus :: Coexpr @p sc (d + 1) (Local d a) a -> Coexpr @p sc (d + 1) ('(d, a) ': r) (G (C b))
          focus k = reindexTerm (body k)
          result :: Expr @(OpModel p) sc d (Mirrored r) (OpSyn (ToOp a) :-> OpSyn (ToOp (G (C b))))
          result = Sqt.lam @(OpSyn (ToOp a)) \x -> Sqt.opJudgement (focus (Sqt.unopJudgement x))
          orig :: Coexpr @p sc d r (G (C b) :<<- a)
          orig = Sqt.unopJudgement (reindexTerm result)
      in reindexTerm orig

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
