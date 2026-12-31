{-# OPTIONS_GHC -O0 -Wno-orphans #-}

module Props.Cps where

import Data.Kind (Type)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (curry, uncurry, (**), (.))

import GHC.TypeNats (Nat)
import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.Duploid (DUPLOID, Duploid (..))
import Proarrow.Category.Instance.Duploid qualified as D
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (unOp))
import Proarrow.Category.Monoidal (MonoidalProfunctor (..), Premonoidal (..))
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..), uncurry, uncurryL)
import Proarrow.Category.Monoidal.Cut (cutWithN, cutWithP)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..), uncurryDual)
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Colimit.NaturalNumbers qualified as N
import Proarrow.Core (CAT, CategoryOf (..), Promonad ((.)), UN, obj)
import Proarrow.Profunctor.Instance.Pairing (Pairing, PairingP (..))
import Proarrow.Profunctor.Representable (index, tabulate)
import Proarrow.Testing
  ( SomeProfunctorElt (..)
  , Testable (..)
  , TestableProfunctor (..)
  , TestableType (..)
  , TestingEqShow (..)
  , expect
  , genNamed
  , genSomeDef
  , invmap
  , testEq
  )
import Proarrow.Testing.Laws
import Proarrow.Tools.Sequent.Internal.Context (Local, merge, unmerge)
import Proarrow.Tools.Sequent.Internal.Sequent (In, Judgement (..), Out, Sequent, cutNegative, cutPositive, reindexTerm)
import Proarrow.Tools.Sequent.Internal.Syntax (Dn, Form, N, P, Up, type F, type G)
import Props.Hask ()

type Session = Pole @(CPS Bool)
type A = F (C Bool) :: Form Session P
type B = G (OP (C Bool)) :: Form Session N
type Arg n = Local n A
type Reply n = Local n B
type AllReplies = '(2, G (OP (C Bool))) ': Earlier
type Earlier = '[ '(1, G (OP (C Char))), '(0, G (OP (C Int)))] :: [(Nat, Form Session N)]

-- The same two-sided context interpretation works directly at the pole.
type TwoByTwo =
  Sequent
    Session
    ()
    3
    '[ '(2, A), '(0, A)]
    '[ '(2, B), '(0, B)]

command :: ((a, b) -> Bool) -> Session (C a) (OP (C b))
command f = Pole (Cps (\args () -> f args))

-- | The dialogue category of 'Type' with answer object 'Bool', whose dual is @a -> Bool@, and the
-- isomix one with answer object @()@, whose dual @a -> ()@ is a point.
test :: TestTree
test =
  testGroup
    "CPS"
    [ testGroup
        "answer Bool"
        [ testCategory @(CPS Bool)
        , testProperty "recursion starts at the parameter and steps once per successor" do
            let z = unCps (N.zero @(CPS Bool)) ()
                next = unCps (N.succ @(CPS Bool))
                iterateN = unCps (N.nnoUniv @(CPS Bool) (Cps (id @Int)) (Cps (+ 3)))
            expect "zero" 2 (iterateN (2, z))
            expect "two" 8 (iterateN (2, next (next z)))
        , testMonoidal @(CPS Bool) (\r -> r)
        , testSymMonoidal @(CPS Bool) (\r -> r)
        , testClosed @(CPS Bool) (\r -> r) (\r -> r)
        , testProperty "output wiring at the pole acts on continuation arguments" do
            let join = unCps (unOp (unmerge @Session @Earlier @(Reply 2)))
                split = unCps (unOp (merge @Session @Earlier @(Reply 2)))
                shared = unCps (unOp (unmerge @Session @(Reply 0) @(Reply 0)))
                sharedWithRest = unCps (unOp (unmerge @Session @AllReplies @(Reply 2)))
            expect "move first to last" (('a', 3), True) (join (True, ('a', 3)))
            expect "round trip" (True, ('a', 3)) (split (join (True, ('a', 3))))
            expect "share" (True, True) (shared True)
            expect "share with earlier outputs" ((True, ('a', 3)), True) (sharedWithRest (True, ('a', 3)))
        , testProperty "positive cut supplies the consumer as a continuation" do
            f <- genNamed @((Bool, (Bool -> Bool, Bool)) -> Bool) "f"
            g <- genNamed @(((Bool, Bool), Bool) -> Bool) "g"
            let expected ((z, x), (w, y)) = f (x, (\a -> g ((z, a), w), y))
            case cutWithP @(Pairing Bool) @Bool @Bool @(OP Bool) @Bool (Pairing f) (Pairing g) of
              Pairing h -> testEq "positive" "expected" expected "Pairing" h
            let producer = Sequent (command f) :: Out Session () 3 (Arg 2) (Reply 0) (Up A)
                consumer = Sequent (command g) :: In Session () 3 (Arg 0) (Reply 2) A
            case cutPositive producer consumer :: TwoByTwo of
              Sequent (Pole (Cps h)) -> testEq "positive" "expected" expected "Pole" (`h` ())
            let shared (x, y) = f (x, (\a -> g ((a, x), y), y))
                reuse = Sequent (command (\((x, a), y) -> g ((a, x), y))) :: In Session () 3 (Arg 2) (Reply 0) A
            case cutPositive producer reuse of
              Sequent (Pole (Cps h)) -> testEq "shared positive" "expected" shared "Pole" (`h` ())
        , testProperty "negative cut supplies the producer as a continuation" do
            f <- genNamed @((Bool, (Bool, Bool)) -> Bool) "f"
            g <- genNamed @(((Bool, Bool -> Bool), Bool) -> Bool) "g"
            let expected ((z, x), (w, y)) = g ((z, \b -> f (x, (b, y))), w)
            case cutWithN @(Pairing Bool) @(OP Bool) @Bool @(OP Bool) @Bool (Pairing f) (Pairing g) of
              Pairing h -> testEq "negative" "expected" expected "Pairing" h
            let producer = Sequent (command f) :: Out Session () 3 (Arg 2) (Reply 0) B
                consumer = Sequent (command g) :: In Session () 3 (Arg 0) (Reply 2) (Dn B)
            case cutNegative producer consumer :: TwoByTwo of
              Sequent (Pole (Cps h)) -> testEq "negative" "expected" expected "Pole" (`h` ())
            consume <- genNamed @(((Bool, Bool -> Bool), Bool) -> Bool) "consume"
            let shared (x, y) = consume ((x, \b -> f (x, (b, y))), y)
                reuse = Sequent (command consume) :: In Session () 3 (Arg 2) (Reply 0) (Dn B)
            case cutNegative producer reuse of
              Sequent (Pole (Cps h)) -> testEq "shared negative" "expected" shared "Pole" (`h` ())
        , testProperty "negative then positive cut associates with residual ports" do
            f <- genNamed @((Bool, (Bool, Bool)) -> Bool) "f"
            g <- genNamed @(((Bool, Bool -> Bool), (Bool -> Bool, Bool)) -> Bool) "g"
            h <- genNamed @(((Bool, Bool), Bool) -> Bool) "h"
            let first = Sequent (command f) :: Out Session () 5 (Arg 4) (Reply 0) B
                lastCmd = Sequent (command h) :: In Session () 5 (Arg 0) (Reply 4) A
                -- Expose the middle command at the end used by the inner cut.
                midN = Sequent (command g) :: In Session () 5 (Arg 2) '[ '(3, Up A), '(2, B)] (Dn B)
                midP = Sequent (command g) :: Out Session () 5 '[ '(3, Dn B), '(2, A)] (Reply 2) (Up A)
                afterN :: Out Session () 5 '[ '(4, A), '(2, A)] '[ '(2, B), '(0, B)] (Up A)
                afterN = reindexTerm (cutNegative first midN)
                afterP :: In Session () 5 '[ '(2, A), '(0, A)] '[ '(4, B), '(2, B)] (Dn B)
                afterP = reindexTerm (cutPositive midP lastCmd)
                left = cutPositive afterN lastCmd
                right = cutNegative first afterP
                expected (((t, z), x), (u, (w, y))) = g ((z, \b -> f (x, (b, y))), (\a -> h ((t, a), u), w))
            case (left, right) of
              (Sequent (Pole (Cps l)), Sequent (Pole (Cps r))) -> do
                testEq "left" "expected" expected "Pole" (`l` ())
                testEq "right" "expected" expected "Pole" (`r` ())
        , testGroup
            "Duploid"
            [ testProperty "left-to-right tensor can violate interchange" (expect "tensor order" True tensorOrder)
            , testProperty "abstract a negative port and transpose twice" (expect "dialogue" True duploid)
            , testProperty "double negation and closure preserve continuation behaviour" (expect "involutions" True star)
            ]
        , testDialogue @(CPS Bool) (\r -> r) (\r -> r)
        ]
    , -- the dialogue laws are the same instance as at Bool; only the isomix structure is new
      testGroup "answer ()" [testIsoMix @(CPS ()) (\r -> r) (\r -> r)]
    ]

instance (TestOb a, TestOb b) => TestableType (Cps (C a :: CPS (r :: Type)) (C b)) where
  gen = invmap Cps unCps (gen @(a -> b))
instance (TestOb a, TestOb b) => TestingEqShow (Cps (C a :: CPS (r :: Type)) (C b)) where
  eqP (Cps l) (Cps r) = eqP l r
  showP (Cps f) = "Cps (" ++ showP f ++ ")"
instance TestableProfunctor (Cps :: CAT (CPS (r :: Type))) where
  genProfunctorElt nm = do
    SomeP f <- genProfunctorElt @(->) nm
    pure (SomeP (Cps f))

instance Testable (CPS (r :: Type)) where
  type TestOb a = (Ob a, TestOb (UN C a))
  obFromTestOb r = r
  showOb @(C a) = "C " ++ showOb @_ @a
  genSome = genSomeDef @'[C Bool, C (), C (Maybe Bool)]

type Bit = C Bool :: CPS Bool

bits :: [Bool]
bits = [False, True]

-- All functions out of Bool, given the possible results.
tables :: [a] -> [Bool -> a]
tables xs = [\b -> if b then t else f | f <- xs, t <- xs]

-- All 256 computations on a bit with a Boolean answer.
effects :: [Bool -> (Bool -> Bool) -> Bool]
effects = [\x k -> t x (k False) (k True) | t <- tables (tables (tables bits))]

sameOn :: [x] -> [y] -> (x -> y -> Bool) -> (x -> y -> Bool) -> Bool
sameOn xs ys f g = all (\x -> all (\y -> f x y == g x y) ys) xs

type D = DUPLOID (Pole @(CPS Bool))
type V = D.P Bit :: D
type K = D.N (OP Bit) :: D

-- Abstracting a negative port must preserve the whole computation,
-- even when it ignores or duplicates its continuation.
duploid :: Bool
duploid = all check effects
  where
    check t =
      let f = Duploid (tabulate @Pole (Cps t)) :: Duploid V V
          p = Duploid (Pole (Cps (\((x, k), ()) () -> t x k))) :: Duploid (V ** K) (Dual Unit)
          g = curryDual @D @V @K p
      in (case g of Duploid h -> sameOn bits (tables bits) (unCps (index h)) t)
           && (case dual f of Duploid h -> sameOn (tables bits) bits (unCps (index h)) (\k x -> t x k))
           && (case dual (dual f) of Duploid h -> sameOn bits (tables bits) (unCps (index h)) t)
           && (case uncurryDual @K g of Duploid (Pole h) -> sameOn bits (tables bits) (\x k -> unCps h ((x, k), ()) ()) t)

-- The left computation decides the answer before the right can run.
-- The two orders witness why tensor cannot satisfy interchange here.
tensorOrder :: Bool
tensorOrder = not (answer together) && answer separately
  where
    together = abort False ** abort True
    separately = (abort False ** obj @V) . (obj @V ** abort True)
    abort :: Bool -> Duploid V V
    abort b = Duploid (tabulate @Pole (Cps (\_ _ -> b)))
    answer :: Duploid (V ** V) (V ** V) -> Bool
    answer f = case f of
      Duploid h -> unCps (index h) (False, False) (const False)

-- A positive result can run its continuation arbitrarily. Check that
-- abstraction over a live argument preserves that behaviour.
star :: Bool
star =
  positive (doubleNeg @D @V . doubleNegInv @D @V)
    && positive (doubleNegInv @D @V . doubleNeg @D @V)
    && negative (doubleNeg @D @K . doubleNegInv @D @K)
    && negative (doubleNegInv @D @K . doubleNeg @D @K)
    && all check effects
  where
    positive :: Duploid V V -> Bool
    positive (Duploid h) = sameOn bits (tables bits) (unCps (index h)) (\x k -> k x)
    negative :: Duploid K K -> Bool
    negative (Duploid h) = sameOn (tables bits) bits (unCps (index h)) (\k x -> k x)
    check t =
      let run (x, y) k = t x (\z -> k (z == y))
          f = Duploid (tabulate @Pole (Cps run)) :: Duploid (V ** V) V
          fun = curry @D @V @V f
          pairs = [(x, y) | x <- bits, y <- bits]
          agrees :: Duploid (V ** V) V -> Bool
          agrees (Duploid h) = sameOn pairs (tables bits) (unCps (index h)) run
      in agrees (uncurry @V @V fun)
           && agrees (uncurryL @V @V (curryL @D @V @V f))
           && agrees (dualInv @D @V @(V ** V) (dual f))
           && ( case curry @D @V @V (uncurry @V @V fun) of
                  Duploid h -> sameOn pairs (tables bits) (\(x, y) k -> unCps (index h) x (y, k)) run
              )
