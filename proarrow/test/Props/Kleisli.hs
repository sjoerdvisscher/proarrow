{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Props.Kleisli where

import Data.Kind (Type)
import Data.Typeable (type (:~:) (..))
import Data.Void (Void)
import GHC.Generics (Generic)
import Test.Falsify (Property)
import Test.Falsify.Generator (Function (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (.))

import Proarrow.Category.Enriched.Thin (Holds, Objects)
import Proarrow.Category.Enriched.Thin.Composition (Closure)
import Proarrow.Category.Instance.Bool (BOOL (..), Booleans)
import Proarrow.Category.Instance.Kleisli
  ( KLEISLI (..)
  , Kleisli (..)
  , KleisliForget (..)
  , KleisliFree (..)
  )
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Monoidal (Monoidal (..), Tensor)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Coclosed ()
import Proarrow.Category.Monoidal.Rev (RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, PremonoidalProfunctor (..), Strong (..), first', second')
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (dimap), Promonad (..), UN, lmap, rmap, type (+->))
import Proarrow.Functor (Prelude (..))
import Proarrow.Limit.BinaryProduct (PROD)
import Proarrow.Monoid qualified as M
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Induced
  ( Coinduced (..)
  , Induced (..)
  , bindN
  , bindP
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
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Internal.Context (Local)
import Proarrow.Tools.Sequent.Internal.Sequent (Interface (..), Judgement (..), Single, plug)
import Proarrow.Tools.Sequent.Internal.Syntax (type F, type G)
import Proarrow.Tools.Sequent.Internal.Term (force, thunk)
import Props.Hask ()

-- Keep p abstract so these laws can only use its monad structure.
kleisliCoproducts :: forall (p :: CAT Type). (P.Monad p, TestableProfunctor p, TestableTypeP p) => TestTree
kleisliCoproducts = testBinaryCoproducts @(KLEISLI p) (\r -> r)

-- Hide Writer's tensor. A pure map can pass a logged computation on either side.
newtype Log a b = Log (Writer [String] a b)
  deriving newtype (Profunctor, Promonad, Strong Tensor, Strong RightTensor)
instance PremonoidalProfunctor Log
instance Freyd Log

-- Both Kleisli presentations recover Log, including the order of effects.
kleisliPresentations :: TestTree
kleisliPresentations = testProperty "Kleisli presentations recover composition, dimap and strength" do
  f <- genNamed @(Bool -> Bool) "f"
  g <- genNamed @(Bool -> Bool) "g"
  h <- genNamed @(Bool -> Bool) "h"
  let mark label fun = Log (Writer (\x -> ([label], fun x)))
      run (Log (Writer k)) = k
      a = mark "a" f
      b = mark "b" g
      c = mark "c" h
      check
        :: forall q. (Promonad q) => (Log Bool Bool -> q Bool Bool) -> (q Bool Bool -> Log Bool Bool) -> Bool -> Property ()
      check wrap unwrap x = do
        let actual m = run (unwrap m) x
            expected = run (c . b . a) x
        expect "left unit" (run a x) (actual (id @q . wrap a))
        expect "right unit" (run a x) (actual (wrap a . id @q))
        expect "dimap" (run (dimap g h a) x) (actual (dimap g h (wrap a)))
        expect "left association" expected (actual ((wrap c . wrap b) . wrap a))
        expect "right association" expected (actual (wrap c . (wrap b . wrap a)))
  let positiveLog :: Log a b -> Induced (KleisliForget Log) a b
      positiveLog m = Induced (KleisliForget m)
      unPositive :: Induced (KleisliForget Log) a b -> Log a b
      unPositive (Induced (KleisliForget m)) = m
      negativeLog :: Log a b -> Coinduced (KleisliFree Log) a b
      negativeLog m = Coinduced (KleisliFree m)
      unNegative :: Coinduced (KleisliFree Log) a b -> Log a b
      unNegative (Coinduced (KleisliFree m)) = m
  mapM_ (check positiveLog unPositive) [False, True]
  mapM_ (check negativeLog unNegative) [False, True]
  let pos = second' @Bool (positiveLog b) . second' @Bool (positiveLog a)
      neg = first' @Bool (negativeLog b) . first' @Bool (negativeLog a)
  mapM_
    ( \x -> do
        expect "positive strength" (run (second' @Bool (b . a)) x) (run (unPositive pos) x)
        expect "negative strength" (run (first' @Bool (b . a)) x) (run (unNegative neg) x)
    )
    [(False, True), (True, False)]

type Logged a b = Kleisli (KL a :: KLEISLI Log) (KL b)

-- The two Kleisli presentations can pair arrows without any exchange.
homPairs
  :: forall {k} (a :: k) b c d
   . (Monoidal k, Ob a, Ob b, Ob c, Ob d)
  => (a ~> b) -> (c ~> d) -> (a ** c ~> b ** d, a ** c ~> b ** d)
homPairs f g =
  let Induced (KleisliForget (Id l)) = premon (Induced @b (KleisliForget (Id f))) (Induced @d (KleisliForget (Id g)))
      Coinduced (KleisliFree (Id r)) = premon (Coinduced @a (KleisliFree (Id f))) (Coinduced @c (KleisliFree (Id g)))
  in (l, r)

pairing :: TestTree
pairing =
  let step :: String -> Logged Bool Bool
      step name = Kleisli (Log (Writer (\b -> ([name], not b))))
      stepF = step "f"
      stepG = step "g"
  in testGroup
       "Premonoidal pairing"
       [ testProperty "Writer and WriterT append logs in execution order" do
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
       , testProperty "Writer pairing is natural in base maps but fails Kleisli interchange" do
           let mark :: String -> Writer [String] Int Int
               mark name = Writer (\x -> ([name], x + 1))
               f = mark "f"
               g = mark "g"
               h = mark "h"
               k = mark "k"
               run (Writer w) = w (1, 2)
               before = (+ 3) M.** (* 2)
               after = (* 5) M.** (+ 7)
           expect
             "base naturality"
             (run (dimap before after (f M.** g)))
             (run (dimap (+ 3) (* 5) f M.** dimap (* 2) (+ 7) g))
           expect "compose then pair" (["f", "h", "g", "k"], (3, 4)) (run ((h . f) M.** (k . g)))
           expect "pair then compose" (["f", "g", "h", "k"], (3, 4)) (run ((h M.** k) . (f M.** g)))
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
           let forget = KleisliForget (unKleisli stepF)
               free = KleisliFree (unKleisli stepF)
               KleisliForget (Log (Writer fl)) = premon preone forget
               KleisliForget (Log (Writer fr)) = premon forget preone
               KleisliFree (Log (Writer gl)) = premon preone free
               KleisliFree (Log (Writer gr)) = premon free preone
           expect "forget left" (["f"], ((), False)) (fl ((), True))
           expect "forget right" (["f"], (False, ())) (fr (True, ()))
           expect "free left" (["f"], ((), False)) (gl ((), True))
           expect "free right" (["f"], (False, ())) (gr (True, ()))
       , testProperty "effectful postcomposition on the first output can change the log order" do
           let left = KleisliForget (unKleisli stepF)
               right = KleisliForget (unKleisli stepG)
               h = step "h"
               onFirst = Kleisli (first' @Bool (unKleisli h))
               events :: KleisliForget Log (Bool, Bool) (KL (Bool, Bool)) -> [String]
               events (KleisliForget (Log (Writer run))) = fst (run (True, False))
           expect "after pairing" ["f", "g", "h"] (events (rmap onFirst (premon left right)))
           expect "before pairing" ["f", "h", "g"] (events (premon (rmap h left) right))
       ]

binds :: TestTree
binds = testProperty "Kleisli binds preserve effect order" do
  let mark name h = Log (Writer (\x -> ([name], h x)))
      run (Log (Writer h)) = h
      runP :: KleisliForget Log a (KL b) -> a -> ([String], b)
      runP (KleisliForget m) = run m
      runN :: KleisliFree Log (KL a) b -> a -> ([String], b)
      runN (KleisliFree m) = run m
  let start = mark "f" (const True) :: Log () Bool
      finish = mark "g" (const ()) :: Log Bool ()
      closedP = bindP @(KleisliForget Log) @Bool @() (KleisliForget start) (KleisliForget (lmap snd finish))
      closedN = bindN @(KleisliFree Log) @Bool @() (KleisliFree (rmap (,()) start)) (KleisliFree finish)
  expect "positive bind" (["f", "g"], ()) (runP closedP ((), ()))
  expect "negative bind" (["f", "g"], ((), ())) (runN closedN ())

collage :: TestTree
collage = testProperty "the collage uses pure values and stacks" do
  let value :: Judgement (Writer [String]) () 3 (Open (Local 0 (F Bool))) (Single (F Int))
      value = Sequent (\x -> if x then 1 else 0)
      command :: Judgement (Writer [String]) () 3 (Single (F Int)) (Open (Local 2 (G Int)))
      command = Sequent (Writer (\x -> (["command"], x + 1)))
      stack :: Judgement (Writer [String]) () 3 (Open (Local 2 (G Int))) (Single (G Bool))
      stack = Sequent (== 2)
      program = plug (plug value command) stack
      result = unSequent program
  mapM_
    ( \x -> do
        expect "one command" (["command"], x) (index result x)
        expect "suspend and resume" (index result x) (index (unSequent (force (thunk program))) x)
        expect "compose" (["command", "command"], x) (index (result . result) x)
    )
    [False, True]

test :: TestTree
test =
  testGroup
    "Kleisli"
    [ testProperty "both Kleisli presentations pair base arrows by tensor" do
        let (l, r) = homPairs not (succ @Int)
        expect "forget" (False, 3) (l (True, 2))
        expect "free" (False, 3) (r (True, 2))
    , collage
    , pairing
    , binds
    , kleisliPresentations
    , testProperty "with shares the Reader environment between projections" do
        let flag :: (Bool -> Bool) -> Sqt.Expr @(KleisliFree (Reader (OP Bool))) () 0 '[] (F (KL Bool))
            flag f = Sequent (Kleisli (Reader (f . fst)))
            both = Sqt.with (flag id) (flag not)
            Sequent (Kleisli (Reader l)) = Sqt.exl both
            Sequent (Kleisli (Reader r)) = Sqt.exr both
        expect "projections" (True, False) (l (True, ()), r (True, ()))
    , testProperty "Kleisli monoid operations introduce no effects" do
        let start = M.mempty @(KL [Bool] :: KLEISLI (Star (Prelude Maybe)))
            append = M.mappend @(KL [Bool] :: KLEISLI (Star (Prelude Maybe)))
        expect "unit" (Just []) (unPrelude (index (unKleisli start) ()))
        expect "multiply" (Just [True, False]) (unPrelude (index (unKleisli append) ([True], [False])))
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
        [ testProperty "the first abort wins, so interchange fails" do
            let abort :: Bool -> Cont Bool () ()
                abort answer = Cont \_ _ -> answer
                run :: Cont Bool ((), ()) ((), ()) -> Bool
                run (Cont h) = h (const False) ((), ())
                skip = id :: Cont Bool () ()
            expect "left first" False (run (abort False M.** abort True))
            expect "right first" True (run ((abort False M.** skip) . (skip M.** abort True)))
        , testCategory @(KLEISLI (Cont Void))
        , testInitialObject @(KLEISLI (Cont Void))
        , kleisliCoproducts @(Cont Void)
        , testGroup
            "Bool continuation laws"
            [ kleisliCoproducts @(Cont Bool)
            , testRepresentable @(Cont Bool) (\r -> r)
            , testClosed @(PROD (OPPOSITE (KLEISLI (Cont Bool)))) (\r -> r) (\r -> r)
            ]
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

instance M.CommutativePromonad (Costar (Prelude Pair))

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
