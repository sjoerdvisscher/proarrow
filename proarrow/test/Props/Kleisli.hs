{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Props.Kleisli where

import Data.Kind (Type)
import Data.Typeable (type (:~:) (..))
import Data.Void (Void)
import GHC.Generics (Generic)
import Test.Falsify.Generator (Function (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (.))

import Proarrow.Adjunction (leftAdjunct, rightAdjunct)
import Proarrow.Category.Enriched.Thin (Holds, Objects)
import Proarrow.Category.Enriched.Thin.Composition (Closure)
import Proarrow.Category.Instance.Bool (BOOL (..), Booleans)
import Proarrow.Category.Instance.Kleisli
  ( FreydLeft
  , FreydRight
  , KLEISLI (..)
  , Kleisli (..)
  , KleisliForget (..)
  , KleisliFree (..)
  )
import Proarrow.Category.Instance.Kleisli qualified as K
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Instance.Prof (Prof (unProf))
import Proarrow.Category.Monoidal (Monoidal (..), Tensor)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Action (MonoidalAction (..), actHom)
import Proarrow.Category.Monoidal.Coclosed ()
import Proarrow.Category.Monoidal.Cut (cutWithN, cutWithP, orderedCut, unitCutN, unitCutP)
import Proarrow.Category.Monoidal.Cut qualified as Cut
import Proarrow.Category.Monoidal.EndoProf (ENDO (..), Endo (..))
import Proarrow.Category.Monoidal.Rev (REV (..), Rev (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, PremonoidalProfunctor (..), Strong (..), first', second')
import Proarrow.Core (CAT, CategoryOf (..), Profunctor, Promonad (..), UN, lmap, rmap, type (+->))
import Proarrow.Functor (Prelude (..))
import Proarrow.Limit.BinaryProduct (PROD)
import Proarrow.Monoid qualified as M
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..), actFromCutN, actFromCutP, rightFromCutP)
import Proarrow.Profunctor.Instance.Restricted
  ( Extend
  , Restricted (..)
  , ViaForget
  , ViaFree
  , fromComposition
  , toComposition
  , pattern ViaForget
  , pattern ViaFree
  )
import Proarrow.Profunctor.Instance.Star (Star)
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Promonad qualified as P
import Proarrow.Promonad.Cont (Cont (..))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Promonad.Writer (Writer (..), WriterT (..), runWriterT)

import Proarrow.Testing
  ( SomeProfunctorElt (..)
  , Testable (..)
  , TestableProfunctor (..)
  , TestableType (..)
  , TestableTypeP
  , TestingEqShow (..)
  , expect
  , genNamed
  , genSomeDef
  , invmap
  )
import Proarrow.Testing.Laws
import Proarrow.Tools.SMC qualified as SMC
import Proarrow.Tools.SMC.Internal.Context
  ( Local
  , merge
  , unmerge
  )
import Proarrow.Tools.SMC.Internal.Pattern (mu, muTilde)
import Proarrow.Tools.SMC.Internal.Sequent
  ( Expr
  , In
  , Interface (..)
  , Judgement (..)
  , Out
  , Sequent
  , Single
  , covar
  , cutNegative
  , cutPositive
  , plug
  , var
  )
import Proarrow.Tools.SMC.Internal.Sequent qualified as S
import Proarrow.Tools.SMC.Internal.Syntax (Dn, SIDE (..), SYN ((:**)), Up, type F, type G)
import Proarrow.Tools.SMC.Internal.Term (force, operation, thunk)
import Proarrow.Tools.SMC.Internal.Term qualified as S
import Props.Hask ()

-- Keep p abstract so these laws can only use its monad structure.
kleisliCoproducts :: forall (p :: CAT Type). (P.Monad p, TestableProfunctor p, TestableTypeP p) => TestTree
kleisliCoproducts = testBinaryCoproducts @(KLEISLI p) (\r -> r)

-- Hide Writer's tensor. A pure map can pass a logged computation on either side.
newtype Log a b = Log (Writer [String] a b)
  deriving newtype (Profunctor, Promonad, Strong Tensor, Strong RightTensor)
instance PremonoidalProfunctor Log
instance Freyd Log

-- Same commands, with no change of category at the focus.
type instance Cut.CutUp Log a = a
type instance Cut.CutDn Log b = b
instance Cut.PositiveCut Log where
  var = id
  cutP = orderedCut
instance Cut.NegativeCut Log where
  covar = id
  cutN = orderedCut

type Logged a b = Kleisli (KL a :: KLEISLI Log) (KL b)

runLogged :: Logged a b -> a -> ([String], b)
runLogged (Kleisli (Log (Writer f))) = f

-- The two Kleisli presentations can pair arrows without any exchange.
homPairs
  :: forall {k} (a :: k) b c d
   . (Monoidal k, Ob a, Ob b, Ob c, Ob d)
  => (a ~> b) -> (c ~> d) -> (a ** c ~> b ** d, a ** c ~> b ** d)
homPairs f g =
  let Induced (KleisliForget (Id l)) = premon (Induced @b (KleisliForget (Id f))) (Induced @d (KleisliForget (Id g)))
      Coinduced (KleisliFree (Id r)) = premon (Coinduced @a (KleisliFree (Id f))) (Coinduced @c (KleisliFree (Id g)))
  in (l, r)

type WritePort = E (Writer [String] :: CAT Type)
type ReadPort = E (Reader (OP Bool) :: CAT Type)

type LoggedValues = SMC.ViaFree (Writer [String])

tensorOrder :: TestTree
tensorOrder = testProperty "application and scalar multiplication preserve tensor order" do
  let f :: Expr @LoggedValues 0 '[] (F Bool SMC.:-> F Bool)
      f = Sequent (Writer (const (["function"], \b -> (["body"], not b))))
      pureF :: Expr @LoggedValues 0 '[] (F (Bool -> Bool))
      pureF = Sequent (Writer (const (["function"], not)))
      delayed :: Expr @LoggedValues 0 '[] (F Bool SMC.:-> F Bool)
      delayed = SMC.lam @(F Bool) body
      body :: Expr @LoggedValues 1 (Local 0 (F Bool)) (F Bool) -> Expr @LoggedValues 1 (Local 0 (F Bool)) (F Bool)
      body (Sequent arg) = Sequent (Writer (\b -> (["body"], not b)) . arg)
      x :: Expr @LoggedValues 0 '[] (F Bool)
      x = Sequent (Writer (const (["argument"], True)))
      s :: Expr @LoggedValues 0 '[] (F ())
      s = Sequent (Writer (const (["scalar"], ())))
      run :: Expr @LoggedValues 0 '[] (F Bool) -> ([String], Bool)
      run (Sequent (Writer g)) = g ()
  expect "application" (["function", "argument", "body"], False) (run (f SMC.! x))
  expect "embedded pure function" (["function", "argument"], False) (run (pureF SMC.! x))
  case unSequent delayed of
    Writer make -> expect "abstraction is pure" [] (fst (make ()))
  expect "body runs on application" (["argument", "body"], False) (run (delayed SMC.! x))
  expect "left scalar" (["scalar", "argument"], True) (run (s SMC.*^ x))
  expect "right scalar" (["argument", "scalar"], True) (run (x SMC.^* s))

additives :: TestTree
additives =
  testGroup
    "Additives with non-identity value arrows"
    [ testProperty "caseOf sequences the scrutinee before the selected value branch" do
        let choice :: Expr @LoggedValues 0 '[] (F Bool SMC.:|| F Bool)
            choice = SMC.inl (Sequent (Writer (\() -> (["scrutinee"], True))))
            branch :: String -> Expr @LoggedValues 1 (Local 0 (F Bool)) (F Bool) -> Expr @LoggedValues 1 (Local 0 (F Bool)) (F Bool)
            branch label (Sequent f) = Sequent (Writer (\x -> ([label], not x)) . f)
            Sequent (Writer runChoice) = SMC.caseOf choice (branch "left") (branch "right")
            Sequent (Writer discard) = SMC.absorb choice
        expect "choice" (["scrutinee", "left"], False) (runChoice ())
        expect "discard" (["scrutinee"], ()) (discard ())
    , testProperty "caseOf sequences the scrutinee before the selected command" do
        let choice :: Expr @LoggedValues 0 '[] (F Bool SMC.:|| F Bool)
            choice = SMC.inr (Sequent (Writer (\() -> (["scrutinee"], True))))
            branch :: String -> Expr @LoggedValues 1 (Local 0 (F Bool)) (F Bool) -> Expr @LoggedValues 1 (Local 0 (F Bool)) (G Bool)
            branch label (Sequent f) = Sequent (SMC.ViaFree (Writer (\x -> ([label], not x)) . f))
            Sequent (SMC.ViaFree (Writer runChoice)) = SMC.caseOf choice (branch "left") (branch "right")
        expect "choice" (["scrutinee", "right"], False) (runChoice ())
    , testProperty "with shares the Reader environment between projections" do
        let flag :: (Bool -> Bool) -> Expr @(SMC.ViaFree (Reader (OP Bool))) 0 '[] (F Bool)
            flag f = Sequent (Reader (f . fst))
            both = SMC.with (flag id) (flag not)
            Sequent (Reader l) = SMC.exl both
            Sequent (Reader r) = SMC.exr both
        expect "projections" (True, False) (l (True, ()), r (True, ()))
    ]

actions :: TestTree
actions =
  let step :: String -> Logged Bool Bool
      step name = Kleisli (Log (Writer (\b -> ([name], not b))))
      f = step "f"
      g = step "g"
      inc = succ @Int
      l = actHom @(FreydLeft Log)
      r = actHom @(FreydRight Log)
  in testGroup
       "Freyd actions"
       [ testProperty "left and right preserve effect order" do
           let left = l inc g . l inc f
               right = r (Rev inc) g . r (Rev inc) f
           expect "left" (["f", "g"], (4, True)) (runLogged left (2, True))
           expect "right" (["f", "g"], (True, 4)) (runLogged right (True, 2))
           expect "left composition" (runLogged left (2, True)) (runLogged (l (inc . inc) (g . f)) (2, True))
           expect "right composition" (runLogged right (True, 2)) (runLogged (r (Rev (inc . inc)) (g . f)) (True, 2))
       , testProperty "Writer and WriterT append logs in execution order" do
           let writeLog :: String -> Writer [String] () String
               writeLog name = Writer (\() -> ([name], name))
               left = writeLog "left"
               right = writeLog "right"
               liftLog :: Writer [String] () String -> WriterT [String] (->) () String
               liftLog w = WriterT (id :.: w)
               expected = (["left", "right"], ("left", "right"))
               Writer sequenced = second' @String right . first' @() left
               Writer paired = premon left right
               Writer tensored = left M.** right
           expect "strengths" expected (sequenced ((), ()))
           expect "premon" expected (paired ((), ()))
           expect "tensor" expected (tensored ((), ()))
           expect "WriterT" expected (runWriterT (liftLog left M.** liftLog right) ((), ()))
       , testProperty "Reader pairs the same way for a noncocommutative environment" do
           -- In Hask^op splitting the environment is list concatenation.
           let readLog :: String -> Reader (OP (OP [String])) (OP ()) (OP ())
               readLog name = Reader (Op (\() -> ([name], ())))
               left = readLog "left"
               right = readLog "right"
               Reader (Op paired) = second' @(OP ()) right . first' @(OP ()) left
               Reader (Op tensored) = left M.** right
           expect "strengths" ["right", "left"] (fst (paired ((), ())))
           expect "tensor" (paired ((), ())) (tensored ((), ()))
       , testProperty "the Kleisli pairing units have no effects" do
           let forget = KleisliForget (unKleisli f)
               free = KleisliFree (unKleisli f)
               KleisliForget (Log (Writer fl)) = premon preone forget
               KleisliForget (Log (Writer fr)) = premon forget preone
               KleisliFree (Log (Writer gl)) = premon preone free
               KleisliFree (Log (Writer gr)) = premon free preone
           expect "forget left" (["f"], ((), False)) (fl ((), True))
           expect "forget right" (["f"], (False, ())) (fr (True, ()))
           expect "free left" (["f"], ((), False)) (gl ((), True))
           expect "free right" (["f"], (False, ())) (gr (True, ()))
       , testProperty "effectful postcomposition on the first output can change the log order" do
           let left = KleisliForget (unKleisli f)
               right = KleisliForget (unKleisli g)
               h = step "h"
               onFirst = actHom @(FreydRight Log) (Rev (id @(->) @Bool)) h
               events :: KleisliForget Log (Bool, Bool) (KL (Bool, Bool)) -> [String]
               events (KleisliForget (Log (Writer run))) = fst (run (True, False))
           expect "after pairing" ["f", "g", "h"] (events (rmap onFirst (premon left right)))
           expect "before pairing" ["f", "h", "g"] (events (premon (rmap h left) right))
       , testProperty "ordered cut respects endoprofunctor composition" do
           let input :: (Writer [String] :.: Reader (OP Bool)) Int Int
               input = Writer (\x -> (["tick"], x + 1)) :.: Reader (\(flag, x) -> if flag then 2 * x else x)
               send = Id (leftUnitorInv @(ENDO Type) @ReadPort)
               receive = Id (rightUnitor @(ENDO Type) @WritePort)
           case orderedCut @Id @(E Id) @ReadPort @WritePort send receive of
             Id (Endo pass) -> case pass input of
               Writer write :.: Reader readPort -> do
                 let (events, a) = write 3
                 expect "writer then reader" (["tick"], 8) (events, readPort (True, a))
       , testProperty "unit actions leave the computation unchanged" do
           let left = unitor @(FreydLeft Log) @(KL Bool) . actHom @(FreydLeft Log) (id @(->) @()) f . unitorInv @(FreydLeft Log) @(KL Bool)
               right =
                 unitor @(FreydRight Log) @(KL Bool)
                   . actHom @(FreydRight Log) (Rev (id @(->) @())) f
                   . unitorInv @(FreydRight Log) @(KL Bool)
           expect "left" (runLogged f True) (runLogged left True)
           expect "right" (runLogged f True) (runLogged right True)
       , testProperty "nested actions preserve wire order" do
           let left =
                 multiplicatorInv @(FreydLeft Log) @Int @Bool @(KL Bool)
                   . actHom @(FreydLeft Log) inc (actHom @(FreydLeft Log) not f)
                   . multiplicator @(FreydLeft Log) @Int @Bool @(KL Bool)
               right =
                 multiplicatorInv @(FreydRight Log) @(R Int) @(R Bool) @(KL Bool)
                   . actHom @(FreydRight Log) (Rev inc) (actHom @(FreydRight Log) (Rev not) f)
                   . multiplicator @(FreydRight Log) @(R Int) @(R Bool) @(KL Bool)
           expect "left" (["f"], ((3, True), False)) (runLogged left ((2, False), True))
           expect "right" (["f"], (False, (True, 3))) (runLogged right (True, (False, 2)))
       ]

-- Only the residual ports are named. The two foci meet at the cut.
type Ports i a j b = '[ '(j, b), '(i, a)]
type Return a = Up (F a)
type Suspended a = Dn (G a)

positive
  :: forall x y a z w
   . Log x (a, y)
  -> Log (z, a) w
  -> Sequent PositiveLog 3 (Ports 0 (F z) 2 (F x)) (Ports 0 (Return y) 2 (Return w))
positive f g = cutPositive producer consumer
  where
    producer :: Out PositiveLog 3 (Local 2 (F x)) (Local 0 (Return y)) (Return a)
    producer = Sequent (ViaForget f)
    consumer :: In PositiveLog 3 (Local 0 (F z)) (Local 2 (Return w)) (F a)
    consumer = Sequent (ViaForget g)

negative
  :: forall x y a z w
   . Log x (a, y)
  -> Log (z, a) w
  -> Sequent NegativeLog 3 (Ports 0 (Suspended z) 2 (Suspended x)) (Ports 0 (G y) 2 (G w))
negative f g = cutNegative producer consumer
  where
    producer :: Out NegativeLog 3 (Local 2 (Suspended x)) (Local 0 (G y)) (G a)
    producer = Sequent (ViaFree f)
    consumer :: In NegativeLog 3 (Local 0 (Suspended z)) (Local 2 (G w)) (Suspended a)
    consumer = Sequent (ViaFree g)

-- Both endpoints are already Kleisli categories here. The Log side
-- deliberately lacks MonoidalProfunctor.
type PositiveLog = ViaForget Log
type NegativeLog = ViaFree Log
type VBit = F Bool :: SYN PositiveLog P
type CBit = G Bool :: SYN NegativeLog N

-- Wire in the base, then lift the whole permutation once.
type Input n = Local n (F Bool :: SYN NegativeLog P)
type Output n = Local n (G Bool :: SYN PositiveLog N)

-- Both presentations have the same ordered cut. Only the outermost map
-- on the Kleisli side may itself log an effect.
cuts :: TestTree
cuts = testProperty "Kleisli cuts carry pure residuals across ordered effects" do
  f <- genNamed @(Bool -> (Bool, Bool)) "f"
  g <- genNamed @((Bool, Bool) -> Bool) "g"
  j <- genNamed @(Bool -> Bool) "j"
  k <- genNamed @(Bool -> Bool) "k"
  let mark name h = Log (Writer (\x -> ([name], h x)))
      producer = mark "f" f
      consumer = mark "g" g
      step = Kleisli (mark "step" not)
      runP :: KleisliForget Log a (KL b) -> a -> ([String], b)
      runP (KleisliForget m) = runLogged (Kleisli m)
      runN :: KleisliFree Log (KL a) b -> a -> ([String], b)
      runN (KleisliFree m) = runLogged (Kleisli m)
      observeP :: Restricted PositiveLog a b -> a -> ([String], b)
      observeP (ViaForget f') = runLogged (Kleisli f')
      observeN :: Restricted NegativeLog a b -> a -> ([String], b)
      observeN (ViaFree f') = runLogged (Kleisli f')
      left = mark "left" j
      right = mark "right" k
      induced = Induced @Bool (KleisliForget right)
      coinduced = Coinduced @Bool (KleisliFree right)
      liftedP :: Restricted (Induced (ViaForget Log)) Bool Bool
      liftedP = Restricted (Induced @(KL Bool) (unRestricted (ViaForget right)))
      liftedN :: Restricted (Coinduced (ViaFree Log)) Bool Bool
      liftedN = Restricted (Coinduced @(KL Bool) (unRestricted (ViaFree right)))
      pairP = premon (KleisliForget left) (KleisliForget right)
      pairN = premon (KleisliFree left) (KleisliFree right)
      viaP = unitCutP @(KleisliForget Log) @Bool (K.arr ((),)) (KleisliForget left) (KleisliForget right)
      viaN = unitCutN @(KleisliFree Log) @Bool (K.arr fst) (KleisliFree left) (KleisliFree right)
      pos = positive producer consumer
      ViaForget p0 = unSequent pos
      p = KleisliForget p0
      -- Exchange the residual names and connect the other components.
      swap (x, y) = (y, x)
      reversedP =
        cutPositive
          ( Sequent (ViaForget (rmap swap producer))
              :: Out PositiveLog 3 (Local 0 VBit) (Local 2 (Up VBit)) (Up VBit)
          )
          ( Sequent (ViaForget (lmap swap consumer))
              :: In PositiveLog 3 (Local 2 VBit) (Local 0 (Up VBit)) VBit
          )
      reversedN =
        cutNegative
          ( Sequent (ViaFree (rmap swap producer))
              :: Out NegativeLog 3 (Local 0 (Dn CBit)) (Local 2 CBit) CBit
          )
          ( Sequent (ViaFree (lmap swap consumer))
              :: In NegativeLog 3 (Local 2 (Dn CBit)) (Local 0 CBit) (Dn CBit)
          )
      posIn = S.reindexTerm pos :: In PositiveLog 3 (Local 0 VBit) (Ports 0 (Up VBit) 2 (Up VBit)) VBit
      posOut = S.reindexTerm pos :: Out PositiveLog 3 (Ports 0 VBit 2 VBit) (Local 0 (Up VBit)) (Up VBit)
      negIn = S.reindexTerm neg :: In NegativeLog 3 (Local 0 (Dn CBit)) (Ports 0 CBit 2 CBit) (Dn CBit)
      negOut = S.reindexTerm neg :: Out NegativeLog 3 (Ports 0 (Dn CBit) 2 (Dn CBit)) (Local 0 CBit) CBit
      returnBit = S.reindexTerm (var @2 @VBit) :: S.Coexpr @PositiveLog 3 (Local 2 (Up VBit)) VBit
      resumeBit = S.reindexTerm (covar @2 @CBit) :: Expr @NegativeLog 3 (Local 2 (Dn CBit)) CBit
      returned :: Expr @PositiveLog 0 '[] (Return Bool)
      returned = operation (ViaForget (mark "f" (const True)))
      body :: S.Coexpr @PositiveLog 0 '[] VBit
      body = Sequent (ViaForget (mark "g" (const ())))
      produced :: Expr @NegativeLog 0 '[] CBit
      produced = Sequent (ViaFree (mark "f" (const True)))
      consumerN :: S.Coexpr @NegativeLog 0 '[] (Suspended Bool)
      consumerN = Sequent (ViaFree (mark "g" (const ())))
      emptyP = cutPositive returned body
      emptyN = cutNegative produced consumerN
      -- The stack and the suspended value each retain their own effect.
      stack :: S.Coexpr @PositiveLog 0 '[] (Return Bool)
      stack = Sequent (unKleisli (coindex (unRestricted (unSequent body))))
      neg = negative producer consumer
      ViaFree n0 = unSequent neg
      n = KleisliFree n0
      swappedP = rmap (K.arr (unmerge @PositiveLog @(Output 0) @(Output 1))) p
      restoredP = rmap (K.arr (merge @PositiveLog @(Output 0) @(Output 1))) swappedP
      swappedN = lmap (K.arr (merge @NegativeLog @(Input 1) @(Input 0))) n
      restoredN = lmap (K.arr (unmerge @NegativeLog @(Input 1) @(Input 0))) swappedN
      sharedN = lmap (K.arr (merge @NegativeLog @(Input 0) @(Input 0))) n
      l = actHom @(FreydRight Log) (Rev j) step
      r = actHom @(FreydLeft Log) k step
      p' = cutWithP (rmap (actHom @(FreydRight Log) (Rev j) id) (KleisliForget producer)) (rmap step (KleisliForget consumer))
      n' = cutWithN (lmap step (KleisliFree producer)) (lmap (actHom @(FreydLeft Log) k id) (KleisliFree consumer))
  expect "no residuals positive" (["f", "g"], ()) (observeP (unSequent emptyP) ())
  expect "no residuals negative" (["f", "g"], ()) (observeN (unSequent emptyN) ())
  expect "plug stack" (observeP (unSequent emptyP) ()) (observeP (unSequent (plug returned stack)) ())
  expect "plug thunk" (observeN (unSequent emptyN) ()) (observeN (unSequent (plug (thunk produced) consumerN)) ())
  mapM_
    ( \input@(x, z) -> do
        let (a, y) = f x
            (a', y') = f (not x)
            expected = (["f", "g"], (g (z, a), y))
            reversed = (["f", "g"], (a, g (y, z)))
        let Log (Writer directP) = Cut.cutP producer consumer
            Log (Writer directN) = Cut.cutN producer consumer
            Log (Writer unitP) = Cut.var @Log @Bool
            Log (Writer unitN) = Cut.covar @Log @Bool
        expect "direct positive" expected (directP (z, x))
        expect "direct negative" expected (directN (z, x))
        expect "positive identity" ([], x) (unitP x)
        expect "negative identity" ([], x) (unitN x)
        expect "pair" (["left", "right"], (j x, k z)) (runP pairP input)
        expect
          "positive strength"
          (runP (unInduced (actFromCutP @_ @Bool induced)) input)
          (runP (unInduced (act @Tensor @_ @Bool induced)) input)
        expect
          "negative strength"
          (runN (unCoinduced (actFromCutN @_ @Bool coinduced)) input)
          (runN (unCoinduced (act @Tensor @_ @Bool coinduced)) input)
        expect
          "positive cut carries on the right"
          (runP (unInduced (rightFromCutP @_ @Bool induced)) input)
          (runP (unInduced (act @RightTensor @_ @(R Bool) induced)) input)
        case act @RightTensor @_ @(R Bool) liftedP of
          Restricted (Induced h) -> expect "restricted right strength" (["right"], (k x, z)) (observeP (Restricted h) input)
        case act @Tensor @_ @Bool liftedP of
          Restricted (Induced h) -> expect "restricted positive strength" (["right"], (x, k z)) (observeP (Restricted h) input)
        case act @Tensor @_ @Bool liftedN of
          Restricted (Coinduced h) -> expect "restricted negative strength" (["right"], (x, k z)) (observeN (Restricted h) input)
        expect "positive unit cut" (fmap swap (runP viaP (z, x))) (runP pairP input)
        expect "negative unit cut" (fmap swap (runN viaN (z, x))) (runN pairN input)
        expect "both polarities" (runP pairP input) (runN pairN input)
        expect "reorder positive" reversed (observeP (unSequent reversedP) input)
        expect "reorder negative" reversed (observeN (unSequent reversedN) input)
        expect "positive" expected (runP p (z, x))
        expect "var as producer" expected (observeP (unSequent (cutPositive (var @2) posIn)) (z, x))
        expect "var as consumer" expected (observeP (unSequent (cutPositive posOut returnBit)) (z, x))
        expect "covar as producer" expected (observeN (unSequent (cutNegative resumeBit negIn)) (z, x))
        expect "covar as consumer" expected (observeN (unSequent (cutNegative negOut (covar @2))) (z, x))
        expect "negative" expected (runN n (z, x))
        expect "swap outputs" (["f", "g"], (y, g (z, a))) (runP swappedP (z, x))
        expect "restore outputs" expected (runP restoredP (z, x))
        expect "swap inputs" expected (runN swappedN input)
        expect "restore inputs" expected (runN restoredN (z, x))
        expect "share input" (["f", "g"], (g (x, a), y)) (runN sharedN x)
        expect "output action" (["f", "g", "step"], (not (g (z, a)), j y)) (runP (rmap l p) (z, x))
        expect "input action" (["step", "f", "g"], (g (k z, a'), y')) (runN (lmap r n) (z, x))
        expect "positive naturality" (runP (rmap l p) (z, x)) (runP p' (z, x))
        expect "negative naturality" (runN (lmap r n) (z, x)) (runN n' (z, x))
    )
    [(x, z) | x <- [False, True], z <- [False, True]]

before :: Judgement NegativeLog 0 (Single (F Bool :** F [Bool])) (Single (F Bool))
before = muTilde \(x, _) -> plug x step
  where
    step :: Judgement NegativeLog 2 (Single (F Bool)) (Single (F Bool))
    step = Sequent (Log (Writer (\x -> (["value"], not x))))

after :: Judgement PositiveLog 0 (Single (G Bool)) (Single (G Bool :** G [Bool]))
after = mu \(k, _) -> plug step k
  where
    step :: Judgement PositiveLog 2 (Single (G Bool)) (Single (G Bool))
    step = Sequent (Log (Writer (\x -> (["stack"], not x))))

binders :: TestTree
binders = testProperty "structural maps on effectful sides" do
  let Sequent (Log (Writer f)) = before
      Sequent (Log (Writer g)) = after
  expect "discard" (["value"], False) (f (True, [False]))
  expect "unit" (["stack"], (True, [])) (g False)
  let input :: forall n. String -> S.Expr @NegativeLog 2 (Local n (F Bool)) (F Bool)
      input label = Sequent (Log (Writer (\x -> ([label], not x))))
      output :: forall n. String -> S.Coexpr @PositiveLog 2 (Local n (G Bool)) (G Bool)
      output label = Sequent (Log (Writer (\x -> ([label], not x))))
      step = Log (Writer (\x -> (["step"], not x)))
      lifted :: S.Expr @NegativeLog 2 (Local 0 (F Bool)) (F Bool)
      lifted = S.liftExpr step (input @0 "value")
      precomposed :: S.Coexpr @PositiveLog 2 (Local 0 (G Bool)) (G Bool)
      precomposed = S.liftCoexpr step (output @0 "stack")
      Sequent (Log (Writer values)) = input @0 "left" S.** input @1 "right"
      Sequent (Log (Writer stacks)) = output @1 "left" S.** output @0 "right"
      -- Port 1 is the rightmost input and leftmost output. Exchanging
      -- the ids leaves the effects in their original order.
      Sequent (Log (Writer swappedInputs)) = input @1 "left" S.** input @0 "right"
      Sequent (Log (Writer swappedOutputs)) = output @0 "left" S.** output @1 "right"
  expect "postcompose value" (["value", "step"], True) (runLogged (Kleisli (unSequent lifted)) True)
  expect "precompose stack" (["step", "stack"], True) (runLogged (Kleisli (unSequent precomposed)) True)
  expect "value order" (["left", "right"], (False, True)) (values (True, False))
  expect "stack order" (["left", "right"], (False, True)) (stacks (True, False))
  expect "exchange inputs" (["left", "right"], (True, False)) (swappedInputs (True, False))
  expect "exchange outputs" (["left", "right"], (True, False)) (swappedOutputs (True, False))

-- Restricting the identity on the Kleisli category recovers the promonad.
type LoggedCommand = Restricted (Id :: CAT (KLEISLI (Writer [String])))

restricted :: TestTree
restricted =
  testGroup
    "Restricted"
    [ testProperty "the collage uses pure values and stacks" do
        let value :: Sequent (Id :: CAT (KLEISLI (Writer [String]))) 3 (Local 0 (F Bool)) (Local 1 (F Int))
            value = Sequent (Writer (\x -> ([], if x then 1 else 0)))
            command :: Sequent (Id :: CAT (KLEISLI (Writer [String]))) 3 (Local 1 (F Int)) (Local 2 (G Int))
            command = Sequent (Restricted (Id (Kleisli (Writer (\x -> (["command"], x + 1))))))
            stack :: Judgement (Id :: CAT (KLEISLI (Writer [String]))) 3 (Open (Local 2 (G Int))) (Single (G Bool))
            stack = Sequent (Writer (\x -> ([], x == 2)))
            program = plug (plug value command) stack
            result = unSequent program
        mapM_
          ( \x -> do
              expect "one command" (["command"], x) (index result x)
              expect "suspend and resume" (index result x) (index (unSequent (force (thunk program))) x)
              expect "compose" (["command", "command"], x) (index (result . result) x)
          )
          [False, True]
    , testProperty "absorbing both outside arrows preserves their order" do
        let mark name f = Writer (\x -> ([name], f x))
            three = KleisliForget (mark "before" not) :.: Id (Kleisli (mark "middle" not)) :.: KleisliFree (mark "after" not)
            one :: LoggedCommand Bool Bool
            one = fromComposition three
        expect "order" (["before", "middle", "after"], False) (index one True)
        expect "co-Yoneda" (index three True) (index (toComposition one) True)
        expect "round trip" (index one True) (index (fromComposition (toComposition one)) True)
    , testProperty "extension absorbs endpoint actions in order" do
        let mark name f = Writer (\x -> ([name], f x))
            middle :: LoggedCommand Bool Bool
            middle = Restricted (Id (Kleisli (mark "middle" not)))
            three = KleisliFree (mark "before" not) :.: middle :.: KleisliForget (mark "after" not)
            counit :: Prof (Extend (Writer [String]) (Writer [String]) LoggedCommand) (Id :: CAT (KLEISLI (Writer [String])))
            counit = rightAdjunct @(Star Restricted) id
            roundTrip = leftAdjunct @(Star Restricted) counit
        expect "before applying the counit" (["before"], (["middle"], (["after"], False))) (index (Restricted three) True)
        expect "right adjunct" (["before", "middle", "after"], False) (index (Restricted (unProf counit three)) True)
        expect "left adjunct" (index middle True) (index (unProf roundTrip middle) True)
    , testProperty "distinct environments occur on the correct side of each shift" do
        let command :: Restricted (Extend (Reader (OP Bool)) (Reader (OP Char)) Id) Int (Bool, Int, Char)
            command =
              Restricted
                (KleisliFree (Reader id) :.: Id (\(b, i) -> (not b, i + 1)) :.: KleisliForget (Reader (\(c, (b, i)) -> (b, i, c))))
            original = toComposition command
            result = (False, 8, 'x')
        expect "index" result (index command 7 True 'x')
        expect "coindex" result (coindex command ('x', (True, 7)))
        expect "expanded index" result (index original 7 True 'x')
        expect "expanded coindex" result (coindex original ('x', (True, 7)))
        expect "cotabulate" result (index (cotabulate (coindex command) `asTypeOf` command) 7 True 'x')
    ]

test :: TestTree
test =
  testGroup
    "Kleisli"
    [ testProperty "both Kleisli presentations pair base arrows by tensor" do
        let (l, r) = homPairs not (succ @Int)
        expect "forget" (False, 3) (l (True, 2))
        expect "free" (False, 3) (r (True, 2))
    , restricted
    , actions
    , tensorOrder
    , additives
    , cuts
    , binders
    , testProperty "Kleisli monoid operations introduce no effects" do
        let start = M.mempty @(KL [Bool] :: KLEISLI (Writer [String]))
            append = M.mappend @(KL [Bool] :: KLEISLI (Writer [String]))
        expect "unit" ([], [] :: [Bool]) (index (unKleisli start) ())
        expect "multiply" ([], [True, False]) (index (unKleisli append) ([True], [False]))
    , testGroup
        "Maybe monad"
        [ testCategory @(KLEISLI (Star (Prelude Maybe)))
        , testInitialObject @(KLEISLI (Star (Prelude Maybe)))
        , testMonoidal @(KLEISLI (Star (Prelude Maybe))) (\r -> r)
        , testSymMonoidal @(KLEISLI (Star (Prelude Maybe))) (\r -> r)
        , testCopyDiscard @(KLEISLI (Star (Prelude Maybe))) (\r -> r)
        , kleisliCoproducts @(Star (Prelude Maybe))
        ]
    , testGroup
        "Continuation promonad"
        [ testCategory @(KLEISLI (Cont Void))
        , -- No terminal object, products or 'testCartesian' here: those lift to the co-Kleisli
          -- category of a 'Comonad', and @'Cont' r@ is a monad, not a comonad. They did hold at
          -- @'Cont' 'Void'@, but only because every hom-set in this group is a singleton (see the
          -- note below), not for any reason that generalises.
          testInitialObject @(KLEISLI (Cont Void))
        , kleisliCoproducts @(Cont Void)
        , testClosed @(KLEISLI (Cont Void)) (\r -> r) (\r -> r)
        , testGroup
            "Bool continuation laws"
            [ kleisliCoproducts @(Cont Bool)
            , testRepresentable @(Cont Bool) (\r -> r)
            , testClosed @(PROD (OPPOSITE (KLEISLI (Cont Bool)))) (\r -> r) (\r -> r)
            ]
        , -- The Void tests are close to vacuous: @Cont Void a b@ is @(b -> Void) -> (a -> Void)@,
          -- and every object in the palette is inhabited, so every hom-set here is a singleton and
          -- every law holds trivially. The Bool group above checks representation and the
          -- coproduct-based coclosed structure with a non-empty answer type.
          testMonoidal @(KLEISLI (Cont Void)) (\r -> r)
        ]
    , testGroup
        "Pair comonad"
        [ testCategory @(KLEISLI (Costar (Prelude Pair)))
        , testTerminalObject @(KLEISLI (Costar (Prelude Pair)))
        , -- No initial object: that lifts for a 'Monad', and @'Costar' f@ is a comonad. It did
          -- hold here because @'Pair' 'Void'@ is itself empty, which is a fact about 'Pair' rather
          -- than about comonads.
          testBinaryProducts @(KLEISLI (Costar (Prelude Pair))) (\r -> r)
        , testCartesian @(KLEISLI (Costar (Prelude Pair))) (\r -> r) (\r -> r)
        , testMonoidal @(KLEISLI (Costar (Prelude Pair))) (\r -> r)
        ]
    ]

instance (TestableTypeP p, Promonad p, TestOb a, TestOb b) => TestableType (Kleisli (a :: KLEISLI (p :: Type +-> Type)) b) where
  gen = invmap Kleisli unKleisli (gen @(p (UN KL a) (UN KL b)))
instance (TestingEqShow (p a b), Promonad p) => TestingEqShow (Kleisli (KL a :: KLEISLI (p :: Type +-> Type)) (KL b)) where
  eqP (Kleisli l) (Kleisli r) = eqP l r
  showP (Kleisli f) = "Kleisli (" ++ showP f ++ ")"
instance
  (TestableProfunctor p, TestableTypeP p, Promonad p)
  => TestableProfunctor (Kleisli :: CAT (KLEISLI (p :: Type +-> Type)))
  where
  genProfunctorElt nm = do
    SomeP p <- genProfunctorElt @p nm
    pure $ SomeP (Kleisli p)

instance (TestableProfunctor p, TestableTypeP p, Promonad p) => Testable (KLEISLI (p :: Type +-> Type)) where
  type TestOb a = (Ob a, TestOb (UN KL a))
  obFromTestOb r = r
  showOb @(KL a) = "KL " ++ showOb @_ @a
  genSome = genSomeDef @'[KL Bool, KL (), KL (Maybe Bool)]

newtype Pair a = Pair {unPair :: (a, a)}
  deriving (Eq, Show, Functor, Generic)
  deriving anyclass (Function)
instance (TestableType a) => TestableType (Pair a) where
  gen = invmap Pair unPair gen
instance (TestingEqShow a) => TestingEqShow (Pair a) where
  eqP (Pair (l1, l2)) (Pair (r1, r2)) = liftA2 (&&) (eqP l1 r1) (eqP l2 r2)
  showP (Pair (x, y)) = "Pair " ++ showP x ++ " " ++ showP y

instance Promonad (Costar (Prelude Pair)) where
  id = Costar \(Prelude (Pair (x, _))) -> x
  Costar f . Costar g = Costar (\(Prelude (Pair (a, b))) -> f (Prelude (Pair (g (Prelude (Pair (a, b))), g (Prelude (Pair (b, b)))))))

instance (TestOb a, TestOb b) => TestableType (Cont Void a b) where
  gen = invmap Cont runCont gen
instance (TestOb a, TestOb b) => TestingEqShow (Cont Void a b) where
  eqP (Cont l) (Cont r) = eqP l r
  showP (Cont f) = "Cont (" ++ showP f ++ ")"
instance TestableProfunctor (Cont Void)

instance (TestOb a, TestOb b) => TestableType (Cont Bool a b) where
  gen = invmap Cont runCont gen
instance (TestOb a, TestOb b) => TestingEqShow (Cont Bool a b) where
  eqP (Cont l) (Cont r) = eqP l r
  showP (Cont f) = "Cont (" ++ showP f ++ ")"
instance TestableProfunctor (Cont Bool)

-- * The Kleisli category of a decidable promonad is enumerable

-- | Its objects are those of the base, numbered the same way.
objectsKleisli :: Objects (KLEISLI Booleans) :~: '[KL FLS, KL TRU]
objectsKleisli = Refl

-- | So it can be searched: the closure of the walking arrow's own hom still only goes upwards.
-- This only typechecks because the Kleisli category is enumerable.
kleisliReaches :: Holds (Closure (Kleisli :: CAT (KLEISLI Booleans))) (KL FLS) (KL TRU) :~: TRU
kleisliReaches = Refl

kleisliNoWayBack :: Holds (Closure (Kleisli :: CAT (KLEISLI Booleans))) (KL TRU) (KL FLS) :~: FLS
kleisliNoWayBack = Refl
