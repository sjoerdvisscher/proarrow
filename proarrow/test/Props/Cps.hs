{-# OPTIONS_GHC -Wno-orphans #-}

module Props.Cps where

import Data.Kind (Type)
import GHC.TypeNats (Nat)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (.))

import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (unOp))
import Proarrow.Category.Monoidal.Cut (cutWithN, cutWithP)
import Proarrow.Category.Monoidal.Dialogue (Pole (..))
import Proarrow.Core (CAT, CategoryOf (..), UN)
import Proarrow.Profunctor.Instance.Pairing (Pairing, PairingP (..))
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted (..), plain, pattern Plain)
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
import Proarrow.Tools.SMC.Internal.Context (Local, Merge (..), Unmerge (..))
import Proarrow.Tools.SMC.Internal.Syntax (Dn, SIDE (N, P), SYN, Up, type F, type G)
import Proarrow.Tools.SMC.Internal.Term (In, Judgement (..), Out, Sequent, cutNegative, cutPositive)
import Props.Hask ()

type Answer = Pole @(CPS Bool)
type Session = Plain Answer
type A = F (C Bool) :: SYN Session P
type B = G (OP (C Bool)) :: SYN Session N
type Arg n = Local n A
type Reply n = Local n B
type PlainReply n = Local n (G (OP (C Bool)) :: SYN Session N)
type AllReplies = '(2, G (OP (C Bool))) ': Earlier
type Earlier = '[ '(1, G (OP (C Char))), '(0, G (OP (C Int)))] :: [(Nat, SYN Session N)]

-- The same two-sided context interpretation works directly at the pole.
type TwoByTwo =
  Sequent
    Session
    3
    '[ '(2, A), '(0, A)]
    '[ '(2, B), '(0, B)]

-- | The dialogue category of 'Type' with answer object 'Bool', whose dual is @a -> Bool@, and the
-- isomix one with answer object @()@, whose dual @a -> ()@ is a point.
test :: TestTree
test =
  testGroup
    "CPS"
    [ testGroup
        "answer Bool"
        [ testCategory @(CPS Bool)
        , testMonoidal @(CPS Bool) (\r -> r)
        , testSymMonoidal @(CPS Bool) (\r -> r)
        , testClosed @(CPS Bool) (\r -> r) (\r -> r)
        , testDialogue @(CPS Bool) (\r -> r) (\r -> r)
        , testProperty "output wiring at the pole acts on continuation arguments" do
            let join = unCps (unOp (unmerge @Session @(PlainReply 2) @Earlier))
                split = unCps (unOp (merge @Session @(PlainReply 2) @Earlier))
                shared = unCps (unOp (unmerge @Session @(PlainReply 0) @(PlainReply 0)))
                sharedWithRest = unCps (unOp (unmerge @Session @AllReplies @(PlainReply 2)))
            expect "move last to first" (True, (3, 'a')) (join ((3, 'a'), True))
            expect "round trip" ((3, 'a'), True) (split (join ((3, 'a'), True)))
            expect "share" (True, True) (shared True)
            expect "share with earlier outputs" (((3, 'a'), True), True) (sharedWithRest ((3, 'a'), True))
        , testProperty "positive cut supplies the consumer as a continuation" do
            f <- genNamed @((Bool, (Bool, Bool -> Bool)) -> Bool) "f"
            g <- genNamed @(((Bool, Bool), Bool) -> Bool) "g"
            let expected ((x, z), (y, w)) = f (x, (y, \a -> g ((a, z), w)))
            case cutWithP @_ @(Pairing Bool) @Bool @Bool @(OP Bool) @Bool (Pairing f) (Pairing g) of
              Pairing h -> testEq "positive" "expected" expected "Pairing" h
            let producer = Sequent (command f) :: Out Session 3 (Arg 0) (Reply 0) (Up A)
                consumer = Sequent (command g) :: In Session 3 (Arg 2) (Reply 2) A
            case cutPositive producer consumer :: TwoByTwo of
              Sequent (Restricted (Plain (Pole (Cps h)))) -> testEq "positive" "expected" expected "Pole" (`h` ())
            let shared (x, y) = f (x, (y, \a -> g ((x, a), y)))
                reuse = Sequent (command (\((a, x), y) -> g ((x, a), y))) :: In Session 3 (Arg 0) (Reply 0) A
            case cutPositive producer reuse of
              Sequent (Restricted (Plain (Pole (Cps h)))) -> testEq "shared positive" "expected" shared "Pole" (`h` ())
        , testProperty "negative cut supplies the producer as a continuation" do
            f <- genNamed @((Bool, (Bool, Bool)) -> Bool) "f"
            g <- genNamed @(((Bool -> Bool, Bool), Bool) -> Bool) "g"
            let expected ((x, z), (y, w)) = g ((\b -> f (x, (y, b)), z), w)
            case cutWithN @_ @(Pairing Bool) @(OP Bool) @Bool @(OP Bool) @Bool (Pairing f) (Pairing g) of
              Pairing h -> testEq "negative" "expected" expected "Pairing" h
            let producer = Sequent (command f) :: Out Session 3 (Arg 0) (Reply 0) B
                consumer = Sequent (command g) :: In Session 3 (Arg 2) (Reply 2) (Dn B)
            case cutNegative producer consumer :: TwoByTwo of
              Sequent (Restricted (Plain (Pole (Cps h)))) -> testEq "negative" "expected" expected "Pole" (`h` ())
            consume <- genNamed @(((Bool, Bool -> Bool), Bool) -> Bool) "consume"
            let shared (x, y) = consume ((x, \b -> f (x, (y, b))), y)
                reuse = Sequent (command (\((b, x), y) -> consume ((x, b), y))) :: In Session 3 (Arg 0) (Reply 0) (Dn B)
            case cutNegative producer reuse of
              Sequent (Restricted (Plain (Pole (Cps h)))) -> testEq "shared negative" "expected" shared "Pole" (`h` ())
        , testProperty "negative then positive cut associates with residual ports" do
            f <- genNamed @((Bool, (Bool, Bool)) -> Bool) "f"
            g <- genNamed @(((Bool -> Bool, Bool), (Bool, Bool -> Bool)) -> Bool) "g"
            h <- genNamed @(((Bool, Bool), Bool) -> Bool) "h"
            let first = Sequent (command f) :: Out Session 5 (Arg 0) (Reply 0) B
                lastCmd = Sequent (command h) :: In Session 5 (Arg 4) (Reply 4) A
                -- Expose the middle command at the end used by the inner cut.
                midN = Sequent (command g) :: In Session 5 (Arg 2) '[ '(3, Up A), '(2, B)] (Dn B)
                midP = Sequent (command g) :: Out Session 5 '[ '(2, A), '(1, Dn B)] (Reply 2) (Up A)
                afterN :: Out Session 5 '[ '(2, A), '(0, A)] '[ '(2, B), '(0, B)] (Up A)
                afterN = Sequent (unSequent (cutNegative first midN))
                afterP :: In Session 5 '[ '(4, A), '(2, A)] '[ '(4, B), '(2, B)] (Dn B)
                afterP = case cutPositive midP lastCmd of
                  Sequent (Restricted (Plain (Pole (Cps r)))) -> Sequent (command (\((b, (z, t)), wu) -> r (((b, z), t), wu) ()))
                left = cutPositive afterN lastCmd
                right = cutNegative first afterP
                expected (((x, z), t), ((y, w), u)) = g ((\b -> f (x, (y, b)), z), (w, \a -> h ((a, t), u)))
            case (left, right) of
              (Sequent (Restricted (Plain (Pole (Cps l)))), Sequent (Restricted (Plain (Pole (Cps r))))) -> do
                testEq "left" "expected" expected "Pole" (`l` ())
                testEq "right" "expected" expected "Pole" (`r` ())
        ]
    , -- the dialogue laws are the same instance as at Bool; only the isomix structure is new
      testGroup "answer ()" [testIsoMix @(CPS ()) (\r -> r) (\r -> r)]
    ]

command :: ((a, b) -> Bool) -> Restricted Session (C a) (OP (C b))
command f = plain (Pole (Cps (\args () -> f args)))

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
