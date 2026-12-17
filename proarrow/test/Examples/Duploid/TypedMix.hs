{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Intrinsic cut-free cells for structural IsoMix with finite sums.
-- The result owns every input once. Calls are stored in an arbitrary
-- order. Only equality and diagnostic printing forget that order.
module Examples.Duploid.TypedMix (Forms (..), NF (..), Result (..), Call (..), NoName, Multiplicative, Additive, normalize, test) where

import Control.Applicative (empty)
import Data.List (sort)
import Data.Proxy (Proxy (..))
import Data.Set qualified as Set
import Data.Type.Equality ((:~:) (Refl))
import Data.Typeable (eqT)
import Examples.Duploid.Rows hiding (Call, Forms (..), NF, box, close, eta, open, replace)
import Examples.Duploid.Substitution
import Examples.Duploid.Typed hiding (Value)
import Examples.Duploid.ZeroMix qualified as Z
import GHC.TypeLits (Symbol, symbolVal)
import Proarrow.Category.Instance.Free (All, FREE (..), Free, Lower, retract, withTypeableFreeOb)
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..), IsoMixStructures, dualityCounitDefault)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), UN, WrappedOb, dimapDefault, type (+->))
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Profunctor.Instance.Initial (InitialProfunctor)
import Proarrow.Profunctor.Representable (Rep)
import Proarrow.Testing
  ( Testable (..)
  , TestableProfunctor
  , TestableType (..)
  , TestingEqShow (..)
  , check
  , genSomeDef
  , optGen
  )
import Proarrow.Testing.Laws
  ( testBinaryCoproducts_
  , testCategory
  , testDialogue_
  , testDistributive_
  , testInitialObject
  , testIsoMix_
  , testMonoidal_
  , testSymMonoidal_
  , testTerminalObject
  )
import Proarrow.Tools.Diagrams.Dot (SymRefl (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (fmap, id, (**), (.), (||))

-- No named heads. A box contains one unit-valued result per row.
-- The output index comes first so Result Unit can be the body type.
data NoName (a :: Formula)
type V = Value (Result Unit) NoName

data Call (x :: Formula) where
  Call :: (Known a, Ob r) => Split x (Dual a) r -> V r a -> Call x

data Result (a :: Formula) (x :: Formula) where
  Done :: V x a -> Result a x
  Run :: (Ob l, Ob r) => Split x l r -> Call l -> Result a r -> Result a x

invoke :: (Known a, Ob r) => Split x (Dual a) r -> V r a -> Result Unit x
invoke p v = case trim p of Trim i q -> Run i (Call q v) (Done (Star Zero))

eta :: Row a x -> V x a
eta = etaWith invoke

reindex :: (forall l r. Split x l r -> Split y l r) -> Result a x -> Result a y
reindex f (Done v) = Done (change f v)
reindex f (Run p c k) = Run (f p) c k

-- Peel off one call while keeping the rest of the context in source order.
prefix :: Split x l r -> Split l h t -> Call h -> (forall z. Split z t r -> Result a z) -> Result a x
prefix p i c k = case regroup p i (flipSplit (everything (snd (clean p)))) of
  Regroup q u v -> case whole (fst (clean q)) u of Refl -> Run q c (k v)

append :: Split x l r -> Result Unit l -> Result a r -> Result a x
append p (Run i c t) r = prefix p i c (\q -> append q t r)
append p (Done (Star i)) r = case whole (fst (clean p)) i of
  Refl -> reindex (expand (flipSplit p)) r

replace :: Sub V x y -> V y a -> V x a
replace = replaceWith reduce

reduce :: Sub V x y -> Result a y -> Result a x
reduce env (Done v) = Done (replace env v)
reduce env (Run i c t) = case pull env i of
  Divided p l r -> append p (apply l c) (reduce r t)

apply :: Sub V x y -> Call y -> Result Unit x
apply env (Call i v) = case pull env i of
  Divided p l r -> case l of
    Same -> invoke p (replace r v)
    Closure (Box j k) -> case whole (fst (clean p)) j of
      Refl -> case select (replace r v) of
        Selected a args -> reduce (Pair (regroup p) Same args) (k a)

-- Calls from the first arrow stay outside the substitution, even if
-- the second arrow stores its entire input in an empty consumer.
bind :: Result a x -> (forall y. (Ob y) => Row a y -> Result b y) -> Result b x
bind (Run i c t) f = Run i c (bind t f)
bind (Done v) f = case select v of Selected i env -> reduce env (f i)

weave :: (Ob l, Ob r) => Split x l r -> Result a l -> Result b r -> Result (a ** b) x
weave p (Run i c t) r = prefix p i c (\q -> weave q t r)
weave p l (Run i c t) = prefix (flipSplit p) i c (\q -> weave (flipSplit q) l t)
weave p (Done v) (Done w) = Done (PairV p v w)

data PackedResult x a where
  PackedResult :: (Ob z) => Split x z Unit -> Result a z -> PackedResult x a

compact :: Result a x -> PackedResult x a
compact (Done v) = case pack v of Packed p w -> PackedResult p (Done w)
compact (Run i c t) = case trim i of Trim p q -> PackedResult p (Run q c t)

box :: (Known a) => Row b x -> Entries (Result Unit) x a -> Result (Dual a) x
box i k = case prune i of
  Pruned p -> Done (Box p (\j -> reindex (\(Branch l r f g) -> Branch (shrink p l) r f g) (k j)))

open :: Result (Dual Unit) x -> Result Unit x
open (Run i c t) = Run i c (open t)
open (Done (Box p k)) = reindex (\f -> expand p (dropRight f)) (k RI)

close :: Row a x -> Result Unit x -> Result (Dual Unit) x
close i t = box i (\RI -> reindex addRight t)

type data Forms = Fm Formula
data NF (a :: Forms) (b :: Forms) where
  NF :: (Known a, Known b) => (forall x. (Ob x) => Row a x -> Result b x) -> NF (Fm a) (Fm b)

instance CategoryOf Forms where
  type (~>) = NF
  type Ob a = (WrappedOb Fm a, Known (UN Fm a))
instance Profunctor NF where
  dimap = dimapDefault
  r \\ NF{} = r
instance Promonad NF where
  id @(Fm _) = NF (\i -> Done (eta i))
  NF g . NF f = NF (\i -> bind (f i) g)
instance MonoidalProfunctor NF where
  one = id
  NF f ** NF g =
    NF
      ( \(RP i j) -> case (compact (f i), compact (g j)) of
          (PackedResult p x, PackedResult q y) -> weave (apart p q) x y
      )

pureNF :: (Known a, Known b) => (forall x. (Ob x) => Row a x -> V x b) -> NF (Fm a) (Fm b)
pureNF f = NF (\i -> Done (f i))
instance Monoidal Forms where
  type Unit = Fm Unit
  type a ** b = Fm (UN Fm a ** UN Fm b)
  withOb2 @(Fm _) @(Fm _) r = r
  leftUnitor @(Fm _) =
    pureNF
      (\(RP RI i) -> change (\p -> case sizes p of (l, r) -> withSize l $ withSize r $ Branch Zero p SkipL SkipL) (eta i))
  leftUnitorInv @(Fm _) = pureNF (\i -> change (\(Branch Zero p SkipL SkipL) -> p) (eta (RP RI i)))
  rightUnitor @(Fm _) = pureNF (\(RP i RI) -> change addRight (eta i))
  rightUnitorInv @(Fm _) = pureNF (\i -> change dropRight (eta (RP i RI)))
  associator @(Fm _) @(Fm _) @(Fm _) =
    pureNF
      ( \(RP (RP a b) c) -> case (pack (eta a), pack (eta b), pack (eta c)) of
          (Packed i x, Packed j y, Packed k z) -> case beside (fst (clean j)) (fst (clean k)) of
            Adjacent m p -> PairV (Branch (apart i j) (flipSplit k) (skipRight (fst (sizes i))) m) x (PairV p y z)
      )
  associatorInv @(Fm _) @(Fm _) @(Fm _) =
    pureNF
      ( \(RP a (RP b c)) -> case (pack (eta a), pack (eta b), pack (eta c)) of
          (Packed i x, Packed j y, Packed k z) -> case beside (fst (clean i)) (fst (clean j)) of
            Adjacent m p -> PairV (Branch i (apart j k) m SkipL) (PairV p x y) z
      )
instance SymMonoidal Forms where
  swap @(Fm _) @(Fm _) =
    pureNF
      ( \(RP a b) -> case (pack (eta a), pack (eta b)) of
          (Packed i x, Packed j y) -> PairV (flipSplit (apart i j)) y x
      )

instance Dialogue Forms where
  type Dual a = Fm (Dual (UN Fm a))
  withObDual @(Fm _) r = r
  applyDual @(Fm _) =
    NF
      ( \i@(RP RD a) -> case pack (eta a) of
          Packed p v -> close i (invoke (apart L p) v)
      )
  curryDual @(Fm _) @(Fm _) (NF f) = NF (\i -> box i (\j -> open (f (RP i j))))
instance IsoMix Forms where
  dualUnit = NF (\i -> open (Done (eta i)))
  dualUnitInv = NF (\i -> close i (Done (eta i)))
  dualityCounit @a = dualityCounitDefault @a
instance HasInitialObject Forms where
  type InitialObject = Fm InitialObject
  initiate @(Fm _) = NF (\case {})
instance HasTerminalObject Forms where
  type TerminalObject = Fm (Dual InitialObject)
  terminate @(Fm _) = NF (\i -> box i (\case {}))
instance HasBinaryCoproducts Forms where
  type a || b = Fm (UN Fm a || UN Fm b)
  withObCoprod @(Fm _) @(Fm _) r = r
  lft @(Fm _) @(Fm _) = pureNF (\i -> InL (eta i))
  rgt @(Fm _) @(Fm _) = pureNF (\i -> InR (eta i))
  NF f ||| NF g = NF (\case RL i -> f i; RR i -> g i)
instance Distributive Forms where
  distL @(Fm _) @(Fm _) @(Fm _) = pureNF (\case RP x (RL i) -> InL (eta (RP x i)); RP x (RR i) -> InR (eta (RP x i)))
  distR @(Fm _) @(Fm _) @(Fm _) = pureNF (\case RP (RL i) x -> InL (eta (RP i x)); RP (RR i) x -> InR (eta (RP i x)))
  absorbL @(Fm _) = NF (\case {})
  absorbR @(Fm _) = NF (\case {})

-- Forget the type indices only at the equality boundary. Preserve
-- object colours when reconstructing possible calls hidden in a terminal.
types :: Row a x -> Z.Row
types RI = []
types (RA @s) = [Z.Atom (symbolVal (Proxy @s))]
types (RD @a) = [Z.D [types i | Some i <- rows @a]]
types (RP l r) = types l ++ types r
types (RL i) = types i
types (RR i) = types i

-- Tag paths are prefix codes at fixed object type. Distinct choices
-- remain distinct even if both alternatives have no ports.
tags :: Row a x -> [Bool]
tags RI = []
tags RA = []
tags RD = []
tags (RP l r) = tags l ++ tags r
tags (RL i) = False : tags i
tags (RR i) = True : tags i

inputs :: Row a x -> Ports x Int
inputs i = case prune i of Pruned p -> fst (number (layout p) 0)

flatten :: Ports x v -> [v]
flatten None = []
flatten (Port x) = [x]
flatten (Fork l r) = flatten l ++ flatten r

values :: (Ord v) => Ports x v -> V x a -> [Z.Value v]
values xs (Var p) = case split p xs of (Port x, None) -> [Z.Wire x]
values _ (Star _) = []
values xs (PairV p l r) = case split p xs of (a, b) -> values a l ++ values b r
values xs (InL v) = values xs v
values xs (InR v) = values xs v
values xs (Box @_ @a p k) =
  let captured = fst (split p xs)
  in [ Z.Box
         (Set.fromList (flatten captured))
         [cs | Some i <- rows @a, let (_, Z.Cell _ cs) = eraseResult (Fork (Right <$> captured) (Left <$> inputs i)) (k i)]
     ]

eraseCall :: (Ord v) => Ports x v -> Call x -> Z.Call v
eraseCall xs (Call @a p v) = case (split p xs, select v) of
  ((Port h, ys), Selected i _) ->
    let tag = length (takeWhile (\(Some j) -> tags i /= tags j) (rows @a))
    in Z.Call h tag (values ys v)

eraseResult :: (Ord v) => Ports x v -> Result a x -> ([Bool], Z.Cell v)
eraseResult xs (Done v) = case select v of Selected i _ -> (tags i, Z.Cell (values xs v) [])
eraseResult xs (Run p c t) = case split p xs of
  (l, r) -> case eraseResult r t of
    (tag, Z.Cell vs cs) -> (tag, Z.Cell vs (sort (eraseCall l c : cs)))

output :: Result a x -> Z.Row
output (Done v) = case select v of Selected i _ -> types i
output (Run _ _ t) = output t

-- Tags fix the target row. Compare its two representatives in the
-- quotient without ever rebuilding an arrow from untyped syntax.
instance Eq (NF a b) where
  NF @x f == NF g = and [sameRow i (f i) (g i) | Some i <- rows @x]
    where
      sameRow :: Row u y -> Result w y -> Result w y -> Bool
      sameRow i s t = case (eraseResult (inputs i) s, eraseResult (inputs i) t) of
        ((l, u), (r, v)) -> l == r && Z.equivalent (types i) (output s) u v

instance Show (NF a b) where
  show (NF @x f) = show [eraseResult (inputs i) (f i) | Some i <- rows @x]

-- Both signatures fold into the same representation. Only the full
-- signature can supply a zero or an additive tag.
type Multiplicative = IsoMixStructures
type Additive = '[Monoidal, SymMonoidal, Dialogue, IsoMix, HasInitialObject, HasBinaryCoproducts, Distributive]
type Syntax cs = FREE cs (InitialProfunctor :: CAT Symbol)

data family Interpret :: Symbol +-> Forms
instance FunctorForRep Interpret where
  type Interpret @ s = Fm (EMB s)
  fmap SymRefl = id

-- Interpretation into this full model decides equality for the two
-- signatures above. A weaker signature can acquire extra equations.
normalize
  :: forall cs (a :: Syntax cs) b
   . (All cs Forms)
  => Free a b -> NF (Lower (Rep Interpret) a) (Lower (Rep Interpret) b)
normalize = retract @cs @(Rep Interpret)

type Arr a b = NF (Fm a) (Fm b)
type I = Unit :: Formula
type B = I || I
type Z = InitialObject :: Formula
type T = Dual Z

-- Small structural test arrows. In particular a consumer of a sum
-- can be run at each of its injections.
points :: forall a. (Known a) => [Arr I a]
points = case shape @a of
  SUnit -> [id]
  STensor @l @r -> [(f ** g) . leftUnitorInv | f <- points @l, g <- points @r]
  SSum @l @r -> [lft @Forms @(Fm l) @(Fm r) . f | f <- points @l] ++ [rgt @Forms @(Fm l) @(Fm r) . f | f <- points @r]
  SDual @t -> [curryDual @Forms @Unit @(Fm t) (dualUnitInv . f . leftUnitor) | f <- effects @t]
  _ -> []

effects :: forall a. (Known a) => [Arr a I]
effects = case shape @a of
  SUnit -> [id]
  SZero -> [initiate]
  SAtom -> []
  STensor @l @r -> [leftUnitor . (f ** g) | f <- effects @l, g <- effects @r]
  SSum @l @r -> [f ||| g | f <- effects @l, g <- effects @r]
  SDual @t -> [dualityCounit @Forms @(Fm t) . (id ** x) . rightUnitorInv | x <- points @t]

samples :: forall a b. (Known a, Known b) => [Arr a b]
samples =
  [id | Just Refl <- [withTypeableFreeOb @a (withTypeableFreeOb @b (eqT @a @b))]]
    ++ [g . f | f <- effects @a, g <- points @b]
    ++ initial
    ++ final
  where
    initial :: [Arr a b]
    initial = case shape @a of SZero -> [initiate]; _ -> []
    final :: [Arr a b]
    final = case shape @b of
      SDual @t -> case shape @t of SZero -> [terminate]; _ -> []
      _ -> []

instance Testable Forms where
  showOb @(Fm x) = show [types i | Some i <- rows @x]
  genSome = genSomeDef @'[Fm I, Fm (Dual I), Fm B, Fm (Dual B), Fm (Dual (Dual B)), Fm Z, Fm T, Fm (T || I), Fm (Dual B ** B)]
instance TestableProfunctor NF
instance TestingEqShow (NF a b) where
  eqP x y = pure (x == y)
  showP = show
instance (Ob a, Ob b) => TestableType (NF a b) where
  gen = case samples @(UN Fm a) @(UN Fm b) of
    [] -> empty
    xs -> optGen xs

type X = EMB "a" :: Formula
type Y = EMB "b" :: Formula
type M = EMB "a" :: Syntax Multiplicative
type A = EMB "a" :: Syntax Additive

test :: TestTree
test =
  testGroup
    "Intrinsic IsoMix"
    [ testCategory @Forms
    , testMonoidal_ @Forms
    , testSymMonoidal_ @Forms
    , testDialogue_ @Forms
    , testIsoMix_ @Forms
    , testInitialObject @Forms
    , testTerminalObject @Forms
    , testBinaryCoproducts_ @Forms
    , testDistributive_ @Forms
    , testProperty "both FREE signatures normalize to the same multiplicative arrow" $ do
        let f = normalize @Multiplicative (dualityCounit @(Syntax Multiplicative) @M)
            g = normalize @Additive (dualityCounit @(Syntax Additive) @A)
        check "same counit" (f == g && g == dualityCounit @Forms @(Fm X))
    , testProperty "FREE covers the empty table and preserves repeated summands" $ do
        let t = dual @(Syntax Additive) @InitialObject @Unit initiate . dualUnitInv
            discard = leftUnitor . (dualityCounit @(Syntax Additive) @A ** t) . rightUnitorInv
            l = lft @(Syntax Additive) @A @A
            r = rgt @(Syntax Additive) @A @A
        check "absorb into D 0" (normalize discard == terminate)
        check "different tags" (normalize l /= normalize r)
        check "selected tag" (normalize ((id ||| id) . l) == id)
    , testProperty "a terminal can expose only a well-typed call" $ do
        let e = terminate @Forms @Unit
            matching = terminate @Forms @(Fm (Dual X ** X))
            different = terminate @Forms @(Fm (Dual X ** Y))
        check "move across" ((matching ** e) . rightUnitorInv == (e ** matching) . leftUnitorInv)
        check "colours matter" ((different ** e) . rightUnitorInv /= (e ** different) . leftUnitorInv)
    , testProperty "empty boxes absorb independent calls but preserve unmatched ports" $ do
        let e = dualityCounit @Forms @(Fm X)
            t = terminate @Forms @Unit
            h = terminate @Forms @(Fm X)
            l = (h ** t) . rightUnitorInv
            r = (t ** h) . leftUnitorInv
        check "distinct" (l /= r)
        check "hidden" (leftUnitor . (e ** t) . rightUnitorInv == terminate)
        check "the unmatched port still matters" ((e ** (l ** t)) /= (e ** (r ** t)))
    ]
