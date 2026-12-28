{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}
{-# OPTIONS_GHC -O0 #-}

-- | The linear logic connectives of "Proarrow.Tools.Sequent", each tested where it lives.
--
-- * Duals over 'FinRel', which is compact closed and also traced: the snake equations,
--   'combineDual', and the trace built from the duality agreeing with 'FinRel''s own.
-- * Classical reasoning in the Kleisli category of the continuation monad, which is
--   *-autonomous but not compact closed: its dual is @a -> r@, so terms can be run on values and
--   continuations. And 'annihilate' in 'LINEAR', which is isomix but not compact closed.
-- * The additives over 'FinRel', which is distributive: case analysis agrees with the
--   distributor, and 'with' with the pairing.
-- * Par, written with 'cont' and consumed by a pair of continuations, run in 'LINEAR' on
--   values and checked against its own par functions, and over 'FinRel', where par is the tensor.
module Examples.LinearLogic (test, snakePicture) where

import Data.List (isInfixOf)
import Data.Type.Nat (Nat (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (fst, id, snd, (**), (.))

import Proarrow.Adjunction (Adjunction)
import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.FinRel (FINREL (..))
import Proarrow.Category.Instance.IntConstruction (INT (..), IntConstruction (..))
import Proarrow.Category.Instance.Kleisli (KLEISLI (..), Kleisli (..), KleisliForget (..))
import Proarrow.Category.Instance.Linear (LINEAR (..), unLinear)
import Proarrow.Category.Instance.Linear qualified as Lin
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..), rightUnitorWith, type (**))
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..), combineDual)
import Proarrow.Category.Monoidal.Dialogue
  ( Dialogue (..)
  , Par
  , Pole
  , bindDual
  , doubleNegInvDefault
  , par
  , parSwap
  , weakDistL
  , weakDistR
  )
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..), doubleNegDefault)
import Proarrow.Category.Monoidal.Strength (trace)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (lft, rgt))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Promonad (..), arr, obj)
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Monoid (CocommutativeComonoid, Comonoid (..))
import Proarrow.Profunctor.Representable (Representable (index, tabulate))
import Proarrow.Promonad.Cont (Cont (..))
import Proarrow.Promonad.Reader (Reader)
import Proarrow.Testing (check, genNamed)
import Proarrow.Tools.Diagrams.Svg qualified as Svg
import Proarrow.Tools.Kleisli qualified as KP
import Proarrow.Tools.Sequent
  ( Consumer
  , Covalue
  , DialogueForm
  , Dn
  , Receiver
  , SYN ((:**))
  , Thunk
  , Up
  , annihilate
  , cont
  , cut
  , force
  , give
  , runSqt
  , toPole
  , (##)
  , (-$)
  , (-<)
  , type F
  , type (:&&)
  )
import Proarrow.Tools.Sequent qualified as Sqt
import Proarrow.Tools.Sequent.Examples
  ( bothWaysT
  , combineDualT
  , contraT
  , distT
  , dneT
  , dniT
  , loopCC
  , parSwapT
  , rotT
  , snakeDualT
  , snakeT
  , swapEitherT
  , weakDistT
  )
import Props.FinRel ()

test :: TestTree
test = testGroup "Linear logic (Proarrow.Tools.Sequent)" [resources, duality, isoMix, classical, additives, parTests]

type F1 = FR (S Z)
type F2 = FR (S (S Z))
type F3 = FR (S (S (S Z)))

-- * Copying and discarding

-- In 'FinRel' copying is the diagonal, which a relation that is not a function does not commute
-- with, so binding a term to a variable and using the term twice give different relations. The
-- pattern @(x, _)@ takes a term apart, which Prelude's @fst@ would not.

-- Only the tensor needs a diagonal. Neither component needs one.
copyTensor :: forall {k} (a :: k) b. (Ob a, Ob b, CocommutativeComonoid (a ** b)) => a ** b ~> (a ** b) ** (a ** b)
copyTensor = runSqt @(F a :** F b) @((F a :** F b) :** (F a :** F b)) \t -> (t, t)

{- HLINT ignore resources "Use fst" -}
resources :: TestTree
resources =
  testGroup
    "Copying and discarding"
    [ testProperty "a variable used twice is copied (FinRel 2)" $
        check "differs from comult" (runSqt @(F F2) @(F F2 :** F F2) (\x -> (x, x)) == comult)
    , testProperty "a tensor bound as one port uses its own diagonal" $
        check "differs from comult" (copyTensor @F2 @F3 == comult)
    , testProperty "an unused variable is discarded (FinRel 2, 3)" $
        check
          "differs from the counit"
          (runSqt @(F F2 :** F F3) @(F F2) (\(x, _) -> x) == rightUnitorWith @F2 (counit @F3))
    , testProperty "a bound term is computed once and its value copied (FinRel 2, 3)" $ do
        h <- genNamed @(F2 ~> F3) "h"
        check
          "differs from comult . h"
          ( runSqt @(F F2) @(F F3 :** F F3)
              ( \x -> Sqt.do
                  y <- h -$ x
                  (y, y)
              )
              == comult . h
          )
    , testProperty "a term used twice is computed twice (FinRel 2, 3)" $ do
        h <- genNamed @(F2 ~> F3) "h"
        check
          "differs from (h ** h) . comult"
          ( runSqt @(F F2) @(F F3 :** F F3) (\x -> (h -$ x, h -$ x))
              == (h ** h) . comult
          )
    , testProperty "a fed back variable of a rec block that is also used after it is copied" $
        check "differs" (case recCopyT 1 of (b, u) -> b == [1, 1, 1] && take 4 u == [1, 1, 1, 1])
    , testProperty "a variable of a rec block that nothing uses is discarded" $
        check "differs" (take 4 (recDropT 1) == [1, 1, 1, 1])
    , testProperty "an alternative that does not use a variable discards it (FinRel 2, 3)" $ do
        let t = Sqt.runSqt @(F F2 :** F F3) @(F F2 :&& (F F2 :** F F3)) \(x, y) -> Sqt.with x (x Sqt.** y)
        check "fst differs from the counit" (fst @_ @F2 @(F2 ** F3) . t == rightUnitorWith @F2 (counit @F3))
        check "snd differs from id" (snd @_ @F2 @(F2 ** F3) . t == id)
    ]

-- | A @rec@ block whose fed back list is also passed on, so it is copied: the list is @1 : u@ and
-- the result its first three elements next to the list itself.
recCopyT :: Int -> ([Int], [Int])
recCopyT = Sqt.procId @(F Int) @(F [Int] :** F [Int]) \a -> Sqt.do
  rec (b, u) <- (\(x, us) -> (take 3 us, x : us)) -< (a, u)
  (b, u)

-- | A @rec@ block with a variable that nothing uses, which is discarded.
recDropT :: Int -> [Int]
recDropT = Sqt.procId @(F Int) @(F [Int]) \a -> Sqt.do
  rec (_b, u) <- (\(x, us) -> (take 3 us, x : us)) -< (a, u)
  u

-- * Duals

-- | The snake on the dual as a string diagram: a cup and a cap.
snakePicture :: String
snakePicture = Svg.render (snakeDualT @(Svg.S '[Svg.Wire "a"]))

bindPole
  :: forall {k} (x :: k) a y g
   . (Dialogue k, Ob x, Ob a, Ob y, Ob g)
  => (g ~> Dual (Dual a)) -> (x ** a ~> Dual y) -> g ** x ~> Dual y
bindPole m k = toPole @(F g :** F x) @(Receiver (F y)) \(input, env) -> Sqt.thunk Sqt.do
  z <- force (Sqt.liftExpr @(Thunk (F a)) m input)
  Sqt.liftExpr @(Consumer (F y)) (tabulate @Pole k) (env, z)

duality :: TestTree
duality =
  testGroup
    "Duality"
    [ testProperty "open pole bind agrees with bindDual on arbitrary relations" $ do
        m <- genNamed @(F2 ~> Dual (Dual F3)) "computation"
        k <- genNamed @(F3 ** F3 ~> Dual F2) "continuation"
        check "bindDual" (bindPole @F3 @F3 @F2 m k == bindDual @F3 @F3 @F2 k . (m ** obj @F3))
    , testProperty "open pole bind preserves the environment on every continuation call" $ do
        let m :: Cps (C Int :: CPS Int) (C ((Int -> Int) -> Int))
            m = Cps \n next -> if n < 0 then 99 else 2 * next n - next (n + 1)
            k :: Cps (C (Int, Int) :: CPS Int) (C (Int -> Int))
            k = Cps \(x, a) y -> x * a + y
            actual = unCps (bindPole @(C Int) @(C Int) @(C Int) m k)
            expected = unCps (bindDual @(C Int :: CPS Int) @(C Int) @(C Int) k)
        check "discard" (actual (-1, 7) 5 == 99)
        check "repeat" (actual (3, 7) 5 == 19)
        check "bindDual" (and [actual (n, x) y == expected (unCps m n, x) y | n <- [-1, 0, 3], x <- xs, y <- xs])
    , testProperty "snake is the identity (FinRel 2)" $ check "differs from id" (snakeT @F2 == id)
    , testProperty "snake is the identity (FinRel 3)" $ check "differs from id" (snakeT @F3 == id)
    , testProperty "the snake on the dual is the identity (FinRel 2)" $ check "differs from id" (snakeDualT @F2 == id)
    , testProperty "the snake draws" $ check "not an SVG document" ("<svg" `isInfixOf` snakePicture)
    , testProperty "a triple pattern is the left-nested pairs (FinRel 2, 1, 3)" $
        check
          "differs"
          ( runSqt @(F F2 :** F F1 :** F F3) (\(x, y, z) -> (z, x, y))
              == runSqt @(F F2 :** F F1 :** F F3) (\((x, y), z) -> (z, x, y))
          )
    , testProperty "a quadruple pattern is the left-nested pairs (FinRel 2, 1, 3, 2)" $
        check
          "differs"
          ( runSqt @(F F2 :** F F1 :** F F3 :** F F2) (\(w, x, y, z) -> (z, x, w, y))
              == runSqt @(F F2 :** F F1 :** F F3 :** F F2) (\(((w, x), y), z) -> (z, x, w, y))
          )
    , testProperty "a quintuple pattern is the left-nested pairs (FinRel 2, 1, 3, 2, 1)" $
        check
          "differs"
          ( runSqt @(F F2 :** F F1 :** F F3 :** F F2 :** F F1) (\(v, w, x, y, z) -> (z, x, v, y, w))
              == runSqt @(F F2 :** F F1 :** F F3 :** F F2 :** F F1) (\((((v, w), x), y), z) -> (z, x, v, y, w))
          )
    , testProperty "a sextuple bind is the left-nested pairs (FinRel 2, 1, 3, 2, 1, 2)" $
        check
          "differs"
          ( let rotate =
                  runSqt @(F F2 :** F F1 :** F F3 :** F F2 :** F F1 :** F F2)
                    ( \t -> Sqt.do
                        (u, v, w, x, y, z) <- t
                        (z, x, u, y, w, v)
                    )
            in rotate
                 == runSqt @(F F2 :** F F1 :** F F3 :** F F2 :** F F1 :** F F2)
                   (\(((((u, v), w), x), y), z) -> (z, x, u, y, w, v))
          )
    , testProperty "combineDual (FinRel 2, 3)" $
        check "differs from combineDual" (combineDualT @F2 @F3 == combineDual @F2 @F3)
    , -- the Int construction's duals swap the two halves; bigger objects than these get expensive
      testProperty "combineDual (Int construction over FinRel)" $
        check "differs from combineDual" $
          case (combineDualT @(I F1 F2) @(I F1 F1), combineDual @(I F1 F2) @(I F1 F1)) of
            (Int f, Int g) -> f == g
    , testProperty "combineDual inverts distribDual (FinRel 3, 2)" $
        check "not inverses" (combineDualT @F3 @F2 . distribDual @_ @F3 @F2 == id)
    , testProperty "the trace from the duality is FinRel's trace" $ do
        h <- genNamed @(F2 ** F2 ~> F3 ** F2) "h"
        check "differs from trace" (loopCC @F2 @F3 @F2 h == trace @(~>) @F2 @F2 @F3 h)
    , testProperty "the trace from the duality is FinRel's trace (other sizes)" $ do
        h <- genNamed @(F3 ** F1 ~> F2 ** F1) "h"
        check "differs from trace" (loopCC @F3 @F2 @F1 h == trace @(~>) @F1 @F3 @F2 h)
    ]

-- * Classical reasoning

type K = KLEISLI (Cont Int)

-- | Run a morphism of @K@ on a value and a continuation.
run :: (KL a :: K) ~> KL b -> a -> (b -> Int) -> Int
run (Kleisli (Cont m)) a k = m k a

incr :: (KL Int :: K) ~> KL Int
incr = Kleisli (Cont \k a -> k (a + 1) * 2)

-- Values, continuations, and elements and continuations of the dual and double dual of @Int@.
xs :: [Int]
xs = [0, 3, 7]

ks :: [Int -> Int]
ks = [(* 2), (+ 1)]

nns :: [(Int -> Int) -> Int]
nns = [\c -> c 3 + c 4, ($ 5)]

nnks :: [((Int -> Int) -> Int) -> Int]
nnks = [\nn -> nn (* 3), \nn -> nn id + 1]

nbs :: [Int -> Int]
nbs = [(* 5), subtract 1]

nks :: [(Int -> Int) -> Int]
nks = [($ 2), \g -> g 0 + g 9]

-- | Give an @a@ to its consumer and keep the @b@: needs only isomix.
annihilateT :: forall {k} (a :: k) b. (IsoMix k, SymMonoidal k, Ob a, Ob b) => Dual a ** a ** b ~> b
annihilateT = toPole @(Receiver (F a) :** F a :** F b) @(F b) \(na, a, b) -> Sqt.do
  annihilate na a
  b

-- Use an ordinary output after a command, without assuming that either
-- the command or its inputs have a discard map.
commandT :: forall {k} (a :: k) b. (IsoMix k, Ob a, Ob b) => Dual a ** a ** b ~> b
commandT = toPole @(Covalue (Up (F a)) :** F a :** F b) @(F b) \(na, a, b) -> Sqt.do
  Sqt.cutN (give a) na
  b

-- Running an Up against a unit-valued body uses both directions of mix.
runConsumer :: forall {k} (a :: k). (IsoMix k, Ob a) => Dual (Dual a) ** Dual a ~> Unit
runConsumer = toPole @(Thunk (F a) :** Receiver (F a)) @(Sqt.I :: DialogueForm k Sqt.P) \(m, k) -> Sqt.mix Sqt.do
  x <- force m
  Sqt.unmix (annihilate k x)

isoMix :: TestTree
isoMix =
  testGroup
    "IsoMix"
    [ testProperty "mix and unmix are inverse at both units" $ do
        check
          "I"
          ( toPole @(Sqt.I :: DialogueForm FINREL Sqt.P) @(Sqt.I :: DialogueForm FINREL Sqt.P)
              (\() -> Sqt.mix (Sqt.unmix Sqt.unitV))
              == id
          )
        check
          "I"
          ( toPole @(Dn Sqt.I :: DialogueForm FINREL Sqt.P) @(Dn Sqt.I)
              (\c -> Sqt.thunk (Sqt.unmix (Sqt.mix (force c))))
              == id
          )
    , testProperty "a command statement agrees with annihilate" $ do
        check "FinRel" (commandT @F2 @F3 == annihilateT @F2 @F3)
        check "LINEAR" (unLinear (commandT @(L ()) @(L Bool)) ((\() -> (), ()), True))
    , testProperty "independent commands commute and agree with explicit unmix" $ do
        let together = toPole @(Receiver (F F2) :** Receiver (F F3)) @(Receiver (F F2 :** F F3)) \(ka, kb) ->
              Sqt.thunk
                ( Sqt.cont \(a, b) -> Sqt.unmix Sqt.do
                    annihilate ka a
                    annihilate kb b
                )
        let statements = toPole @(Receiver (F F2) :** Receiver (F F3)) @(Receiver (F F2 :** F F3)) \(ka, kb) ->
              Sqt.thunk
                ( cont \(a, b) -> Sqt.do
                    cut (force kb) b
                    cut (force ka) a
                )
        check "two consumers" (together == combineDualT @F2 @F3)
        check "reverse order" (statements == together)
    , testProperty "an Up bind can return the unit" $ do
        check "run" (runConsumer @F2 == dualityCounit @FINREL @(Dual F2))
        let pair = toPole @(Thunk (F F2 :** F F3) :** Covalue (Up (F F2)) :** Covalue (Up (F F3))) @Sqt.I \(m, kx, ky) -> Sqt.mix Sqt.do
              (x, y) <- force m
              Sqt.unmix Sqt.do
                Sqt.cutN (give x) kx
                Sqt.cutN (give y) ky
                ()
        check
          "explicit pair bind"
          (pair == runConsumer @(F2 ** F3) . (id @_ @(F2 ** F3) ** combineDualT @F2 @F3) . associator @FINREL @(F2 ** F3) @F2 @F3)
        check
          "empty pattern"
          ( toPole @(Thunk Sqt.I :: DialogueForm FINREL Sqt.P) @Sqt.I (\m -> Sqt.mix Sqt.do () <- force m; Sqt.unmix Sqt.unitV)
              == id
          )
    ]

classical :: TestTree
classical =
  testGroup
    "Classical"
    [ testProperty "double negation elimination after introduction is the identity" $
        check "differs" (and [run (dneT @(KL Int) . dniT) x k == k x | x <- xs, k <- ks])
    , testProperty "give hands its value to the continuation" $ do
        let explicit = toPole @(F (KL Int)) @(Receiver (Receiver (F (KL Int)))) \x -> Sqt.thunk (cont \k -> cut (force k) x)
        check "differs" (and [run (dniT @(KL Int)) x k == run explicit x k | x <- xs, k <- nnks])
    , testProperty "double negation introduction is doubleNegInv" $
        check "differs" (and [run (dniT @(KL Int)) x k == run (doubleNegInv @K @(KL Int)) x k | x <- xs, k <- nnks])
    , testProperty "double negation elimination is doubleNeg" $
        check "differs" (and [run (dneT @(KL Int)) nn k == run (doubleNeg @K @(KL Int)) nn k | nn <- nns, k <- ks])
    , testProperty "the continuation category's doubleNeg is doubleNegDefault" $
        check
          "differs"
          (and [run (doubleNeg @K @(KL Int)) nn k == run (doubleNegDefault @(KL Int :: K)) nn k | nn <- nns, k <- ks])
    , testProperty "the continuation category's doubleNegInv is doubleNegInvDefault" $
        check
          "differs"
          (and [run (doubleNegInv @K @(KL Int)) x k == run (doubleNegInvDefault @(KL Int :: K)) x k | x <- xs, k <- nnks])
    , -- each call of LINEAR's doubleNeg needs its own reference; a shared one returns stale values
      testProperty "double negation in LINEAR gives back every value" $
        check "differs" ([unLinear (doubleNeg @LINEAR @(L Int) . doubleNegInv) x | x <- [1 .. 1000]] == [1 .. 1000])
    , testProperty "double negation elimination after introduction in LINEAR, nested" $
        check "differs" ([unLinear (dneT @(L Int) . dneT . dniT . dniT) x | x <- [1 .. 100]] == [1 .. 100])
    , testProperty "annihilate in LINEAR" $
        check "differs" (and [unLinear (annihilateT @(L ()) @(L Bool)) ((\() -> (), ()), b) == b | b <- [False, True]])
    , testProperty "contraposition is dual" $
        check "differs" (and [run (contraT incr) nb k == run (dual incr) nb k | nb <- nbs, k <- nks])
    ]

-- * Additives

-- One program offers both orders of its input through a negative product.
-- The Kleisli interpretation reads an environment. The pole accepts a
-- choice of continuations. FinRel has products distinct from its tensor.
type Ways = Up (F F2 :** F F3) :&& Up (F F3 :** F F2)

ways
  :: forall {c} (p :: Sqt.Model c FINREL)
   . (Adjunction p, HasBinaryProducts c) => F2 ** F3 ~> Sqt.V @p (Dn Ways)
ways = Sqt.runExpr @p @(F F2 :** F F3) @(Dn Ways) \(a, b) ->
  Sqt.thunk (Sqt.with (give (a, b)) (give (b, a)))

additives :: TestTree
additives =
  testGroup
    "Additives"
    [ testProperty "case analysis is the distributor (FinRel 2, 1, 3)" $
        check "differs from distL" (distT @F2 @F1 @F3 == distL @_ @F2 @F1 @F3)
    , testProperty "Kleisli case copairs Reader arrows over FinRel" $ do
        let left, right :: Reader (OP F2) F1 F2
            left = arr (lft @FINREL @F1 @F1)
            right = arr (rgt @FINREL @F1 @F1)
            choose :: Reader (OP F2) F2 F2
            choose = KP.proc @(F F1 Sqt.:|| F F1) @(F F2) \x ->
              Sqt.caseOf x (Kleisli left -<) (Kleisli right -<)
        check "copairing the injections" (index choose == index @(Reader (OP F2)) id)
    , testProperty "additive units use the unique maps in FinRel" $ do
        let discardToTop = Sqt.runSqt @(F F2) @Sqt.Top Sqt.absorb
            fromZero = Sqt.runSqt @(F F2 :** Sqt.Zero) @(F F3) \(x, z) -> Sqt.absurd @_ @(F F3) x z
        check "terminal" (discardToTop == terminate @FINREL @F2)
        check "initial" (fromZero == initiate @FINREL @F3 . absorbL @FINREL @F2)
    , testProperty "swapping a coproduct twice is the identity (FinRel 2, 3)" $
        check "differs from id" (swapEitherT @F3 @F2 . swapEitherT @F2 @F3 == id)
    , testProperty "the same alternatives under Kleisli and the dialogue pole" $ do
        let expected = bothWaysT @F2 @F3
        check "reader" (ways @(KleisliForget (Reader (OP F2))) == index @(Reader (OP F2)) (arr expected))
        check "pole" (ways @(Pole @FINREL) == expected)
    , testProperty "the projections of a pair both ways are id and swap (FinRel 2, 3)" $ do
        check "fst differs from id" (fst @_ @(F2 ** F3) @(F3 ** F2) . bothWaysT @F2 @F3 == id)
        check "snd differs from swap" (snd @_ @(F2 ** F3) @(F3 ** F2) . bothWaysT @F2 @F3 == swap @_ @F2 @F3)
    ]

-- * Par

-- In 'LINEAR' a par is @'Lin.Not' ('Lin.Not' a, 'Lin.Not' b)@, and a component is read off by
-- giving the other side a consumer ('Lin.parAppL', 'Lin.parAppR'), which goes through LINEAR's
-- double negation.
type P a b = Lin.Not (Lin.Not a, Lin.Not b)

discard :: Bool %1 -> ()
discard = unLinear counit

discard2 :: (Bool, Bool) %1 -> ()
discard2 (a, b) = case discard a of () -> discard b

observe :: P a b -> Lin.Not a -> Lin.Not b -> (a, b)
observe q na nb = (Lin.parAppR (Lin.Par q) nb, Lin.parAppL (Lin.Par q) na)

-- | Read off pars of booleans, of a pair of booleans and a boolean, and the other way round.
observe2 :: P Bool Bool -> (Bool, Bool)
observe2 q = observe q discard discard

observeL :: P (Bool, Bool) Bool -> ((Bool, Bool), Bool)
observeL q = observe q discard2 discard

observeR :: P Bool (Bool, Bool) -> (Bool, (Bool, Bool))
observeR q = observe q discard discard2

unPar :: Lin.Par a b -> P a b
unPar (Lin.Par q) = q

-- Pars of two booleans, with what they hold, using the consumers in either order.
pars :: [(P Bool Bool, (Bool, Bool))]
pars = [(q, (x, y)) | x <- [False, True], y <- [False, True], q <- both' x y]
  where
    both' :: Bool -> Bool -> [P Bool Bool]
    both' x y = [\(na, nb) -> case na x of () -> nb y, \(na, nb) -> case nb y of () -> na x]

-- A consumer of (a par b) par c receives a suspended computation
-- returning the consumers of a and b, alongside a consumer of c.
type Three a b c = Thunk (Receiver (F a) :** Receiver (F b)) :** Receiver (F c)

-- | Run the inner par explicitly before rotating its consumers.
parRotT
  :: forall {k} (a :: k) b c
   . (Dialogue k, Ob a, Ob b, Ob c)
  => (a `Par` b `Par` c) ~> (b `Par` c `Par` a)
parRotT = toPole @(Receiver (Three a b c)) @(Receiver (Three b c a)) \p -> Sqt.thunk $
  Sqt.cont \(inner, ka) -> Sqt.do
    (kb, kc) <- force inner
    Sqt.cut (force p) (Sqt.thunk (give (ka, kb)), kc)

-- | A command passed on through 'cont' with the pattern @()@.
unitContT :: forall k. (Dialogue k) => Dual (Unit :: k) ~> Dual Unit
unitContT = toPole @(Dn (Sqt.I :: DialogueForm k Sqt.N)) @(Receiver Sqt.I) \c -> Sqt.thunk (cont @Sqt.I \() -> force c)

-- | Exchange the covalues using the consumer of the par's covalue.
parSwapCutT
  :: forall {k} (a :: k) b. (Dialogue k, Ob a, Ob b) => Par a b ~> Par b a
parSwapCutT = toPole @(Dn (Up (F a) :** Up (F b))) @(Receiver (Covalue (Up (F b) :** Up (F a)))) \p -> Sqt.thunk $
  cont \(kb, ka) -> Sqt.cutN (force p) (ka ## kb)

type B = L Bool

parTests :: TestTree
parTests =
  testGroup
    "Par"
    [ testProperty "par swap hands the input both outputs the other way round, as parSwap does" $
        check
          "differs"
          ( and
              [ observe2 (unLinear (parSwapT @B @B) q) == (y, x) && observe2 (unLinear (parSwap @B @B) q) == (y, x)
              | (q, (x, y)) <- pars
              ]
          )
    , testProperty "par swap twice is the identity" $
        check "differs" (and [observe2 (unLinear (parSwapT @B @B . parSwapT) q) == xy | (q, xy) <- pars])
    , testProperty "consuming the par with cut is the same" $
        check "differs" (and [observe2 (unLinear (parSwapCutT @B @B) q) == (y, x) | (q, (x, y)) <- pars])
    , testProperty "weak distributivity pairs the emitted b with a, as weakDistL and pairFst do" $
        check
          "differs"
          ( and
              [ all @[]
                  (== ((a, x), y))
                  [ observeL (unLinear (weakDistT @B @B @B) (a, q))
                  , observeL (unLinear (weakDistL @B @B @B) (a, q))
                  , observeL (unPar (Lin.pairFst (a, Lin.Par q)))
                  ]
              | a <- [False, True]
              , (q, (x, y)) <- pars
              ]
          )
    , testProperty "weakDistR pairs c with the emitted b, as pairSnd does" $
        check
          "differs"
          ( and
              [ all @[]
                  (== (x, (y, c)))
                  [observeR (unLinear (weakDistR @B @B @B) (q, c)), observeR (unPar (Lin.pairSnd (Lin.Par q, c)))]
              | c <- [False, True]
              , (q, (x, y)) <- pars
              ]
          )
    , testProperty "cont with a triple pattern rotates a three way par (FinRel 2, 1, 3)" $
        check "differs from rotT" (parRotT @F2 @F1 @F3 == rotT @F2 @F1 @F3)
    , testProperty "cont with the pattern () passes a command on (continuations)" $
        check
          "differs from id"
          (and [run (unitContT @K) c k == k c | c <- [const 3, const 7], k <- [($ ()), \g -> g () * 2]])
    , testProperty "par swap is parSwap and swap (FinRel 2, 3)" $ do
        check "differs from parSwap" (parSwapT @F2 @F3 == parSwap @F2 @F3)
        check "differs from swap" (parSwapT @F2 @F3 == swap @_ @F2 @F3)
    , testProperty "weak distributivity is weakDistL and the associator (FinRel 2, 1, 3)" $ do
        check "differs from weakDistL" (weakDistT @F2 @F1 @F3 == weakDistL @F2 @F1 @F3)
        check "differs from associatorInv" (weakDistT @F2 @F1 @F3 == associatorInv @_ @F2 @F1 @F3)
    , testProperty "weakDistR is the associator (FinRel 2, 1, 3)" $
        check "differs from associator" (weakDistR @F2 @F1 @F3 == associator @_ @F2 @F1 @F3)
    , testProperty "par on arrows is the tensor (FinRel)" $ do
        f <- genNamed @(F2 ~> F3) "f"
        g <- genNamed @(F1 ~> F2) "g"
        check "differs from f ** g" (par f g == f ** g)
    ]
