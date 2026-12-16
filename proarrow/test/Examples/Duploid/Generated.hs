{-# LANGUAGE AllowAmbiguousTypes #-}

module Examples.Duploid.Generated
  ( Generated (..)
  , Open
  , structural
  , command
  , interpret
  , normal
  , Normal (..)
  , Operation (..)
  , compose
  , equal
  , forget
  , reopen
  , test
  ) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Data.Type.Nat (Nat2)
import Examples.Duploid.Dialogue (Effect, bits, effects, tables)
import Examples.Duploid.Focused (Syntax, direct)
import Examples.Duploid.Games (KnownShape)
import Examples.Duploid.Games qualified as Games
import Examples.Duploid.Hereditary qualified as H
import Examples.Duploid.Substitution qualified as Sub
import Examples.Duploid.Typed qualified as T
import GHC.TypeLits (Symbol)
import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..), down, undown, unup, up, (•), (◦))
import Proarrow.Category.Instance.FinRel (FINREL (..))
import Proarrow.Category.Instance.Free (FREE (..), Free, Lower, fold, withLowerOb)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..), swapInner)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DialogueStructures, Pole (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), UN, WrappedOb, dimapDefault, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Monoid qualified as M
import Proarrow.Profunctor.Representable (Rep, Representable (..))
import Proarrow.Testing (check)
import Proarrow.Tools.Diagrams.Dot (SymRefl (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (**), (.))

-- A signature assigns each command symbol its whole argument block.
type data Generated (sig :: Syntax -> Type) = G Syntax
data Slots (sig :: Syntax -> Type) (s :: Syntax) where
  Empty :: Slots sig Unit
  Single :: (KnownShape a) => sig a -> Slots sig (Dual a)
  Both :: (Ob l, Ob r) => Slots sig l -> Slots sig r -> Slots sig (l ** r)

data Open (a :: Generated sig) (b :: Generated sig) where
  Open :: (KnownShape s, Ob a, Ob b) => Slots sig s -> Free (s ** a) b -> Open (G a :: Generated sig) (G b)

structural :: (Ob a, Ob b) => Free a b -> Open (G a :: Generated sig) (G b)
structural f = Open Empty (f . leftUnitor)

command :: (KnownShape a) => sig a -> Open (G a :: Generated sig) (G (Dual Unit))
command e = Open (Single e) applyDual

instance CategoryOf (Generated sig) where
  type (~>) = Open
  type Ob a = WrappedOb G a
instance Profunctor (Open :: Generated sig +-> Generated sig) where
  dimap = dimapDefault
  r \\ Open{} = r
instance Promonad (Open :: Generated sig +-> Generated sig) where
  id = structural id
  Open r g . Open l f = Open (Both r l) (g . (id ** f) . associator)

instance MonoidalProfunctor (Open :: Generated sig +-> Generated sig) where
  one = structural one
  Open l f ** Open r g = Open (Both l r) ((f ** g) . swapInner)
instance Monoidal (Generated sig) where
  type Unit = G Unit
  type a ** b = G (UN G a ** UN G b)
  withOb2 @(G _) @(G _) r = r
  leftUnitor @(G _) = structural leftUnitor
  leftUnitorInv @(G _) = structural leftUnitorInv
  rightUnitor @(G _) = structural rightUnitor
  rightUnitorInv @(G _) = structural rightUnitorInv
  associator @(G _) @(G _) @(G _) = structural associator
  associatorInv @(G _) @(G _) @(G _) = structural associatorInv
instance SymMonoidal (Generated sig) where
  swap @(G _) @(G _) = structural swap
instance Dialogue (Generated sig) where
  type Dual a = G (Dual (UN G a))
  withObDual @(G _) r = r
  applyDual @(G a) = structural (applyDual @Syntax @a)
  curryDual @(G _) @(G _) (Open s f) = Open s (curryDual (f . associator))

-- Supply one state per occurrence, even for repeated symbols.
interpret
  :: forall {k} (f :: Symbol +-> k) sig a b
   . (Dialogue k, Representable f)
  => (forall x. (Ob x) => sig x -> Lower f x ~> (Dual Unit :: k))
  -> Open (G a :: Generated sig) (G b)
  -> Lower f a ~> Lower f b
interpret assign (Open slots body) =
  withLowerOb @f @a
    ( fold @DialogueStructures @f (\case {}) body
        . (states slots ** (id :: Lower f a ~> Lower f a))
        . leftUnitorInv @k @(Lower f a)
    )
  where
    states :: forall s. Slots sig s -> (Unit :: k) ~> Lower f s
    states Empty = id
    states (Single @x e) = withLowerOb @f @x (curryDual @k @Unit @(Lower f x) (assign e . leftUnitor))
    states (Both l r) = (states l ** states r) . leftUnitorInv

-- The open implementation needs shape evidence to reintroduce a
-- symbol as a parameter. A normal form stores only its actual calls.
data Operation (sig :: Syntax -> Type) a where
  Operation :: (KnownShape a) => sig a -> Operation sig a

data Normal (sig :: Syntax -> Type) (a :: Syntax) (b :: Syntax) where
  Normal :: (KnownShape a, KnownShape b) => T.Term (Operation sig) a b -> Normal sig a b

normal :: (KnownShape a, KnownShape b) => Open (G a :: Generated sig) (G b) -> Maybe (Normal sig a b)
normal (Open slots body) = do
  v <- Games.typed body
  pure (Normal (Sub.subst (Sub.closedLeft (symbols slots) Sub.Same) (T.structural v)))
  where
    symbols :: Slots s x -> Sub.Sub (Operation s) Unit x
    symbols Empty = Sub.Same
    symbols (Single e) = Sub.Symbol (Operation e)
    symbols (Both l r) = Sub.closedLeft (symbols l) (symbols r)

compose :: Normal sig x a -> Normal sig a b -> Normal sig x b
compose (Normal f) (Normal g) = Normal (Sub.compose f g)

equal :: T.Match sig -> Normal sig a b -> Normal sig a b -> Bool
equal match (Normal f) (Normal g) = T.equal (\(Operation x) (Operation y) -> match x y) f g

reopen :: Normal sig a b -> Open (G a :: Generated sig) (G b)
reopen (Normal v) = rebuild v

rebuild :: forall sig x a. (Ob x, Ob a) => T.Term (Operation sig) x a -> Open (G x :: Generated sig) (G a)
rebuild (T.Variable f) = structural (rightUnitor . T.routing f)
rebuild (T.Trivial f) = structural (rightUnitor . T.routing f)
rebuild (T.Together split l r) = (rebuild l ** rebuild r) . structural (T.routing split)
rebuild (T.MuTilde @_ @b _ body) = curryDual @(Generated sig) @(G x) @(G b) (call body)
  where
    call :: (Ob y) => T.Body (Operation sig) y -> Open (G y :: Generated sig) (G (Dual Unit))
    call (T.Send @t f args) = applyDual @(Generated sig) @(G t) . (id ** rebuild args) . structural (T.routing f)
    call (T.Invoke (Operation e) f args) = command e . rebuild args . structural (leftUnitor . T.routing f)

forget :: forall sig label a b. (forall x. sig x -> label) -> Normal sig a b -> [H.Term (Either label Int)]
forget symbol (Normal v) = T.eraseWith (\(Operation e) -> Left (symbol e)) (Right <$> Games.inputs @a) v

-- Labels must distinguish signature symbols, including their types.
directLabels
  :: forall sig label a b. (forall x. sig x -> label) -> Open (a :: Generated sig) b -> [H.Term (Either label Int)]
directLabels symbol (Open slots body) = map (name <$>) (direct body)
  where
    names = labels slots
    name i = maybe (Right (i - length names)) Left (H.lookupSlot names i)
    labels :: Slots sig s -> [label]
    labels Empty = []
    labels (Single e) = [symbol e]
    labels (Both l r) = labels l ++ labels r

type A = EMB "a" :: Syntax
type Block = A ** Dual A
data Sig (a :: Syntax) where
  F :: Sig Block
  J :: Sig Block
  Halt :: Sig Unit
  PairBits :: Sig (A ** A)

data family Bits :: Symbol +-> CPS Bool
instance FunctorForRep Bits where
  type Bits @ s = C Bool
  fmap SymRefl = id

meaning :: Effect -> Effect -> Sig x -> Lower (Rep Bits) x ~> (Dual Unit :: CPS Bool)
meaning f _ F = Cps (\(x, k) () -> f x k)
meaning _ g J = Cps (\(x, k) () -> g x k)
meaning _ _ PairBits = Cps (\(x, y) () -> x == y)
meaning _ _ Halt = Cps (\() () -> False)

matchSig :: T.Match Sig
matchSig F F = Just Refl
matchSig J J = Just Refl
matchSig Halt Halt = Just Refl
matchSig PairBits PairBits = Just Refl
matchSig _ _ = Nothing

label :: Sig x -> String
label F = "f"
label J = "g"
label PairBits = "pair"
label Halt = "halt"

type Step = Open (G Block :: Generated Sig) (G (Dual Unit))
chain :: Step -> Step -> Step
chain f g = f . withContinuation g

withContinuation :: Step -> Open (G Block :: Generated Sig) (G Block)
withContinuation g = id ** curryDual @(Generated Sig) @(G (Dual A)) @(G A) (g . swap)

run :: Effect -> Effect -> Step -> Effect
run f g t x k = unCps (interpret @(Rep Bits) (meaning f g) t) (x, k) ()

-- Interpret the generators in their own syntax.
data family Again :: Symbol +-> Generated Sig
instance FunctorForRep Again where
  type Again @ s = G (EMB s)
  fmap SymRefl = id

replay :: Sig x -> Lower (Rep Again) x ~> (Dual Unit :: Generated Sig)
replay F = command F
replay J = command J
replay PairBits = command PairBits
replay Halt = command Halt

type D = DUPLOID (Pole (Generated Sig))
type V = P (G A) :: D
type N' = N (OP (G A)) :: D

type Two = FR Nat2

typedRoundTrip :: (KnownShape a, KnownShape b) => Open (G a :: Generated Sig) (G b) -> Bool
typedRoundTrip t = case normal t of
  Nothing -> False
  Just v ->
    forget label v == directLabels label t
      && directLabels label (reopen v) == directLabels label t
      && maybe False (equal matchSig v) (normal (reopen v))

test :: TestTree
test =
  testGroup
    "Generated"
    [ testProperty "typed command normal forms preserve scope and operation occurrences" $ do
        let f = command F
            g = command J
        check "repeated under binders" (typedRoundTrip (chain f (chain g f)))
        check "empty argument" (typedRoundTrip (command Halt))
        check "sibling calls" (typedRoundTrip (swap . (g ** f) . swap))
    , testProperty "typed composition substitutes through opaque heads" $ do
        let steps = [command F, command J, chain (command F) (command J)]
            agrees f g = case (normal (withContinuation g), normal f, normal (chain f g)) of
              (Just k, Just h, Just expected) -> equal matchSig (compose k h) expected
              _ -> False
        check "nested and repeated calls" (and [agrees f g | f <- steps, g <- steps])
        let halt =
              Normal (T.MuTilde T.None (T.Invoke (Operation Halt) (T.Branch T.Zero T.Zero T.SkipL T.SkipL) (T.Trivial T.Zero)))
                :: Normal Sig Unit (Dual Unit)
        check "closed nullary call" (maybe False (equal matchSig halt) (normal (command Halt)))
    , testProperty "typed equality ignores slot allocation but distinguishes symbols and ports" $ do
        let f = command F
            g = command J
            same a b = case (normal a, normal b) of
              (Just x, Just y) -> Just (equal matchSig x y)
              _ -> Nothing
        check "exchange operation slots" (same (f ** g) (swap . (g ** f) . swap) == Just True)
        check "same block, different symbols" (same f g == Just False)
        check "equal types, different ports" (same (command PairBits) (command PairBits . swap) == Just False)
        check "different schedules" (same (chain f g) (chain g f) == Just False)
    , testProperty "a lax comparison can preserve currification without being invertible" $ do
        let merge = M.mappend @Two
            copy = M.comult @Two
        check "currification square" (linDist @FINREL @Two @Two @Two merge == copy)
        check "split epi" (merge . copy == id)
        check "mixed pairs lost" (copy . merge /= id)
    , testProperty "the two shift probes detect opaque effects" $ do
        let f = Duploid (Pole (command F)) :: Duploid V V
            g = Duploid (Pole (command J . swap)) :: Duploid N' N'
            u = up @V
            d = down @(N (OP (G (Dual A))) :: D)
            u' = undown @N'
            d' = unup @(P (G (Dual A)) :: D)
        case ((d ◦ u) • f, d ◦ (u • f)) of
          (Duploid (Pole l), Duploid (Pole r)) -> check "not thunkable" (directLabels label l /= directLabels label r)
        case ((g ◦ u') • d', g ◦ (u' • d')) of
          (Duploid (Pole l), Duploid (Pole r)) -> check "not linear" (directLabels label l /= directLabels label r)
    , testProperty "a command has its assigned meaning" $ do
        let g x k = not (k x)
        check "all Boolean effects" (and [run f g (command F) x k == f x k | f <- effects, x <- bits, k <- tables bits])
        check "empty block" (not (unCps (interpret @(Rep Bits) (meaning g g) (command Halt)) () ()))
    , testProperty "currying captures operations without commuting effects" $ do
        let f = command F
            g = command J
            flipAnswer x k = not (k x)
            stop _ _ = False
            eval t = run flipAnswer stop t False id
        check "distinct schedules" (directLabels label (chain f g) /= directLabels label (chain g f))
        check "observe order" (eval (chain f g) && not (eval (chain g f)))
        check "two occurrences" (not (eval (chain f f)))
        check
          "associativity of value substitution"
          (directLabels label (chain (chain f g) f) == directLabels label (chain f (chain g f)))
    , testProperty "the universal interpretation fixes a repeated compound command" $ do
        let t = chain (command F) (chain (command J) (command F))
        check "identity" (directLabels label (interpret @(Rep Again) replay t) == directLabels label t)
    , testProperty "mixed cuts retain the choice of outer effect" $ do
        let f = Duploid (Pole (command F)) :: Duploid V V
            h = Duploid (Pole (command PairBits)) :: Duploid V N'
            g = Duploid (Pole (command J . swap)) :: Duploid N' N'
        case ((g ◦ h) • f, g ◦ (h • f)) of
          (Duploid (Pole l), Duploid (Pole r)) -> do
            check "both typed bracketings" (typedRoundTrip l && typedRoundTrip r)
            check "distinct trees" (directLabels label l /= directLabels label r)
            let eval t = unCps (interpret @(Rep Bits) (meaning (\x k -> not (k x)) (\_ _ -> False)) t) (False, False) ()
            check "distinct answers" (eval l && not (eval r))
    , testProperty "slot exchange follows symbols" $ do
        let f = command F
            g = command J
        check "exchange" (directLabels label (f ** g) == directLabels label (swap . (g ** f) . swap))
        check "labels" (directLabels label (f ** g) /= directLabels label (g ** f))
    ]
