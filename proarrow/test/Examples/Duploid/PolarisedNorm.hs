{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The two sides of one normal form category, connected by its pole.
module Examples.Duploid.PolarisedNorm (test) where

import Examples.Duploid.Additives (pairDual)
import Examples.Duploid.Norm (Adds, Mix, MixSums, NORM, Norm, Plain, Sums, Theory, denormalize, normalize)
import Examples.Duploid.Norm qualified as V
import Proarrow.Category.Instance.Duploid
  ( DUPLOID (..)
  , Dn
  , Duploid (..)
  , Neg
  , Pos
  , Up
  , down
  , undown
  , unup
  , up
  , (•)
  , (◦)
  )
import Proarrow.Category.Instance.Free (FREE (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..), codiag)
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Promonad (..), UN, (//))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..), diag)
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Testing (check)
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (fst, id, snd, (**), (.), (||))

type D cs = DUPLOID (Pole @(NORM cs))
type A cs = V.N (EMB "a") :: NORM cs
type X cs = P (A cs) :: D cs
type Y cs = N (OP (A cs)) :: D cs

-- Both polarities at either endpoint give ordinary normal commands.
command :: Duploid (x :: D cs) y -> Norm (Pos x ** UN OP (Neg y)) (Dual Unit)
command (Duploid (Pole f)) = f

same :: (Theory cs) => Duploid (x :: D cs) y -> Duploid x y -> Bool
same f g = command f == command g

-- A negative product is an ordinary product in the opposite category.
-- Its image under the right adjoint is the pairing of consumers in V.
negative :: forall cs. (Adds cs) => Bool
negative =
  let p = fst @(D cs) @(Y cs) @(Y cs)
      q = snd @(D cs) @(Y cs) @(Y cs)
      s = q &&& p
      f = dual (lft @(NORM cs) @(A cs) @(A cs))
      g = dual (rgt @(NORM cs) @(A cs) @(A cs))
  in case s of
       Duploid h ->
         index h == pairDual @(A cs) @(A cs) g f
           && not (same p q)
           && same (p ◦ s) q
           && same (q ◦ s) p
           && same (p &&& q) id

-- Pairing shifts X up, copairing shifts Y down. Cut only at the
-- indicated polarity. No reassociation of mixed cuts is assumed.
mixed :: forall cs. (Adds cs) => Bool
mixed =
  let p = fst @(D cs) @(X cs) @(Y cs)
      q = snd @(D cs) @(X cs) @(Y cs)
      l = lft @(D cs) @(X cs) @(Y cs)
      r = rgt @(D cs) @(X cs) @(Y cs)
      h = (l . p) &&& (r . q)
      k = (l . p) ||| (r . q)
  in same (p &&& q) id
       && same (l ||| r) id
       && same (fst @(D cs) @(X cs || Y cs) @(X cs || Y cs) ◦ h) (l . p)
       && same (k • rgt @(D cs) @(X cs && Y cs) @(X cs && Y cs)) (r . q)
       && let t = command h in t // (normalize (denormalize t) == t)

-- The same three arrows, with a choice of which cut to perform first.
-- The two free inputs of the resulting command have types D D A
-- and D D D A. Each can take control before the other.
order :: forall cs. (Theory cs) => Bool
order =
  let f = unup @(X cs) ◦ undown @(Up (X cs))
      g = up @(X cs)
      h = up @(Dn (Up (X cs))) • down @(Up (X cs))
      left = (h ◦ g) • f
      right = h ◦ (g • f)
  in case (left, right) of
       (Duploid l, Duploid r) ->
         not (same left right)
           && index l == dual (dual (doubleNegInv @(NORM cs) @(A cs)))
           && index r == doubleNegInv @(NORM cs) @(Dual (Dual (A cs)))

-- Clairambault, A Tale of Additives and Concurrency in Game Semantics,
-- Figure 2. Read the one-sided sequents as arrows, with implicit shifts.
-- (bottom & 1) -> 1 -> (1 & 1) -> (1 + (1 & 1)).
figure2Commutes :: forall cs. (Adds cs) => Bool
figure2Commutes =
  let f = snd @(D cs) @(N (OP Unit)) @(P Unit)
      g = diag @(P Unit :: D cs)
      h = rgt @(D cs) @(P Unit) @(P Unit && P Unit)
  in same ((h ◦ g) • f) (h ◦ (g • f))

-- Vary the payload while keeping the same three operations.
projectionCommutes :: forall cs (a :: NORM cs). (Adds cs, Ob a) => Bool
projectionCommutes =
  let f = fst @(D cs) @(P a) @(P a)
      g = diag @(P a :: D cs)
      h = lft @(D cs) @(P a && P a) @(P a)
  in same ((h ◦ g) • f) (h ◦ (g • f))

diagonal :: forall cs. (Adds cs) => Bool
diagonal =
  let f = fst @(D cs) @(X cs) @(X cs)
  in same (diag @(X cs) • f) (f &&& f)

-- The dual example needs only one negative atom.
injection :: forall cs. (Adds cs) => Bool
injection =
  let f = fst @(D cs) @(Y cs || Y cs) @(Y cs)
      g = codiag @(Y cs)
      h = lft @(D cs) @(Y cs) @(Y cs)
  in same (h ◦ g) (h ||| h)
       && not (same ((h ◦ g) • f) (h ◦ (g • f)))

withTerminal :: forall cs. (Adds cs) => Bool
withTerminal =
  let f = fst @(D cs) @(X cs) @(X cs)
      g = terminate
      h = lft @(D cs) @TerminalObject @(X cs)
  in same (g • f) terminate
       && not (same ((h ◦ g) • f) (h ◦ (g • f)))

withInitial :: forall cs. (Adds cs) => Bool
withInitial =
  let f = fst @(D cs) @InitialObject @(Y cs)
      g = initiate
      h = lft @(D cs) @(Y cs) @(Y cs)
  in same (h ◦ g) initiate
       && not (same ((h ◦ g) • f) (h ◦ (g • f)))

test :: TestTree
test =
  testGroup
    "Polarised NORM"
    [ testProperty "Dialogue" $ do
        check "Clairambault, Figure 2" (not (figure2Commutes @Sums))
        check "diagonal law" (diagonal @Sums)
        check "projection at an atom" (not (projectionCommutes @Sums @(A Sums)))
        check "projection at the tensor unit" (not (projectionCommutes @Sums @Unit))
        check "projection at two tags" (not (projectionCommutes @Sums @(Unit || Unit)))
        check "injection and codiagonal" (injection @Sums)
        check "initial" (withInitial @Sums)
        check "terminal" (withTerminal @Sums)
        check "negative product" (negative @Sums)
        check "mixed endpoints" (mixed @Sums)
        check "cut order" (order @Plain && order @Sums)
    , testProperty "IsoMix" $ do
        check "Clairambault, Figure 2" (figure2Commutes @MixSums)
        check "diagonal law" (diagonal @MixSums)
        check "projection at an atom" (not (projectionCommutes @MixSums @(A MixSums)))
        check "projection at the tensor unit" (projectionCommutes @MixSums @Unit)
        check "projection at two tags" (not (projectionCommutes @MixSums @(Unit || Unit)))
        check "injection and codiagonal" (injection @MixSums)
        check "initial" (withInitial @MixSums)
        check "terminal" (withTerminal @MixSums)
        check "negative product" (negative @MixSums)
        check "mixed endpoints" (mixed @MixSums)
        check "cut order" (order @Mix && order @MixSums)
    ]
