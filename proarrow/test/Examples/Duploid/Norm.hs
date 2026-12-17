{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Objects use the original FREE signature. Only the arrows change.
module Examples.Duploid.Norm
  ( NORM (..)
  , Norm
  , Syntax
  , Plain
  , Mix
  , Sums
  , MixSums
  , Theory
  , Adds
  , Into
  , normalize
  , denormalize
  , equivalent
  , interpret
  , test
  ) where

import Data.Kind (Constraint, Type)
import Examples.Duploid.Additives (pairDual)
import Examples.Duploid.Rows qualified as R
import Examples.Duploid.Typed (Head (..), Merge (..), Split (..))
import Examples.Duploid.TypedMix qualified as M
import GHC.TypeLits (KnownSymbol, Symbol)
import Proarrow.Category.Instance.FinRel (FINREL)
import Proarrow.Category.Instance.Free (All, Elems, Embed, FREE (..), Free (..), Lower, retract, withLowerOb)
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , SymMonoidal (..)
  , UnitF
  , swapInner
  , type (**!)
  )
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DialogueStructures, DualF, tripleNeg)
import Proarrow.Category.Monoidal.Distributive (Distributive (..), DistributiveStructures)
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..), IsoMixStructures, dualityCounitDefault)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..), type (+))
import Proarrow.Colimit.Initial (HasInitialObject (..), InitF)
import Proarrow.Core
  ( CAT
  , CategoryOf (..)
  , Is
  , Profunctor (..)
  , Promonad (..)
  , UN
  , dimapDefault
  , type (+->)
  )
import Proarrow.Functor (FunctorForRep (..))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Proarrow.Profunctor.Instance.Initial (InitialProfunctor)
import Proarrow.Profunctor.Representable (Rep)
import Proarrow.Testing (check)
import Proarrow.Tools.Diagrams.Dot (SymRefl (..))
import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (fmap, id, (**), (.), (||))

type Syntax cs = FREE cs (InitialProfunctor :: CAT Symbol)
type data NORM cs = N (Syntax cs)
type Plain = DialogueStructures
type Mix = IsoMixStructures
type Sums = '[Monoidal, SymMonoidal, Dialogue, HasInitialObject, HasBinaryCoproducts, Distributive]
type MixSums = M.Additive

data Empty (x :: R.Formula)
type D = R.Forms Empty

data family Vars :: Symbol +-> k
instance FunctorForRep (Vars :: Symbol +-> D) where
  type Vars @ s = R.Fm (EMB s)
  fmap SymRefl = id
instance FunctorForRep (Vars :: Symbol +-> M.Forms) where
  type Vars @ s = M.Fm (EMB s)
  fmap SymRefl = id

type Backend :: [Type -> Constraint] -> Type
type family Backend cs where
  Backend Plain = D
  Backend Sums = D
  Backend Mix = M.Forms
  Backend MixSums = M.Forms

type Interpret cs = Rep (Vars :: Symbol +-> Backend cs)
type Image (a :: Syntax cs) = Lower (Interpret cs) a

class
  ( DialogueStructures `Elems` cs
  , Dialogue (Backend cs)
  , All cs (Backend cs)
  , All cs (NORM cs)
  , FunctorForRep (Vars :: Symbol +-> Backend cs)
  ) =>
  Theory cs
  where
  readRows :: forall (x :: NORM cs) y. Norm x y -> Free (UN N x) (UN N y)
  same :: forall (a :: Backend cs) b. a ~> b -> a ~> b -> Bool
instance Theory Plain where
  readRows = readSingle
  same = R.equal (\case {})
instance Theory Sums where
  readRows = readSingle
  same = R.equal (\case {})
instance Theory Mix where
  readRows = readMultiple
  same = (==)
instance Theory MixSums where
  readRows = readMultiple
  same = (==)

data Norm (a :: NORM cs) (b :: NORM cs) where
  Normal :: (Object x, Object y) => (Image x ~> Image y) -> Norm (N x) (N y)

-- Folding into NORM builds the endpoint dictionaries along with the arrow.
normalize :: forall cs (a :: Syntax cs) b. (Theory cs) => Free a b -> Norm (Into cs a) (Into cs b)
normalize = retract @cs @(Rep (Vars :: Symbol +-> NORM cs))

-- Interpret a single structural operation directly in the row category.
primitive :: forall cs (a :: Syntax cs) b. (Object a, Object b) => Free a b -> Norm (N a) (N b)
primitive f = Normal (retract @cs @(Interpret cs) f)

instance (Theory cs) => Eq (Norm (a :: NORM cs) b) where
  Normal f == Normal g = same @cs f g

instance (Theory cs) => CategoryOf (NORM cs) where
  type (~>) = Norm
  type Ob a = (Is N a, Object (UN N a))
instance (Theory cs) => Profunctor (Norm :: CAT (NORM cs)) where
  dimap = dimapDefault
  r \\ Normal{} = r
instance (Theory cs) => Promonad (Norm :: CAT (NORM cs)) where
  id @(N a) = primitive @cs (id @_ @a)
  Normal g . Normal f = Normal (g . f)
instance (Theory cs) => MonoidalProfunctor (Norm :: CAT (NORM cs)) where
  one = id
  Normal f ** Normal g = Normal (f ** g)
instance (Theory cs) => Monoidal (NORM cs) where
  type Unit = N Unit
  type a ** b = N (UN N a ** UN N b)
  withOb2 @(N _) @(N _) r = r
  leftUnitor @(N a) = primitive @cs (leftUnitor @_ @a)
  leftUnitorInv @(N a) = primitive @cs (leftUnitorInv @_ @a)
  rightUnitor @(N a) = primitive @cs (rightUnitor @_ @a)
  rightUnitorInv @(N a) = primitive @cs (rightUnitorInv @_ @a)
  associator @(N a) @(N b) @(N c) = primitive @cs (associator @_ @a @b @c)
  associatorInv @(N a) @(N b) @(N c) = primitive @cs (associatorInv @_ @a @b @c)
instance (Theory cs) => SymMonoidal (NORM cs) where
  swap @(N a) @(N b) = primitive @cs (swap @_ @a @b)
instance (Theory cs) => Dialogue (NORM cs) where
  type Dual a = N (Dual (UN N a))
  withObDual @(N _) r = r
  applyDual @(N a) = primitive @cs (applyDual @_ @a)
  curryDual @(N a) @(N b) (Normal f) =
    withLowerOb @(Interpret cs) @a $
      withLowerOb @(Interpret cs) @b $
        Normal (curryDual @(Backend cs) @(Image a) @(Image b) f)
instance (Theory cs, IsoMixStructures `Elems` cs) => IsoMix (NORM cs) where
  dualUnit = primitive @cs dualUnit
  dualUnitInv = primitive @cs dualUnitInv
  dualityCounit @a = dualityCounitDefault @a

type Adds cs = (Theory cs, DistributiveStructures `Elems` cs, Distributive (Backend cs))
instance (Adds cs) => HasInitialObject (NORM cs) where
  type InitialObject = N InitialObject
  initiate @(N a) = primitive @cs (initiate @_ @a)
instance (Adds cs) => HasBinaryCoproducts (NORM cs) where
  type a || b = N (UN N a || UN N b)
  withObCoprod @(N _) @(N _) r = r
  lft @(N a) @(N b) = primitive @cs (lft @_ @a @b)
  rgt @(N a) @(N b) = primitive @cs (rgt @_ @a @b)
  Normal f ||| Normal g = Normal (f ||| g)
instance (Adds cs) => Distributive (NORM cs) where
  distL @(N a) @(N b) @(N c) = primitive @cs (distL @_ @a @b @c)
  distR @(N a) @(N b) @(N c) = primitive @cs (distR @_ @a @b @c)
  absorbL @(N a) = primitive @cs (absorbL @_ @a)
  absorbR @(N a) = primitive @cs (absorbR @_ @a)

-- Read back from the common row language into the original signature.
-- Only a sum or zero witness introduces a distributivity requirement.
type In (a :: Syntax cs) = Lower (Rep (Embed :: Symbol +-> R.Formula)) a
type Out cs (x :: R.Formula) = Lower (Rep (Embed :: Symbol +-> Syntax cs)) x

data Shape cs x where
  Sh :: (R.Known x, Ob (Out cs x)) => Node cs x -> Shape cs x
data Node cs (x :: R.Formula) where
  I :: Node cs Unit
  Atom :: (KnownSymbol s) => Node cs (EMB s)
  Tensor :: Shape cs a -> Shape cs b -> Node cs (a ** b)
  Consumer :: Shape cs a -> Node cs (Dual a)
  ZeroOb :: (Adds cs) => Node cs InitialObject
  Sum :: (Adds cs) => Shape cs a -> Shape cs b -> Node cs (a || b)

class
  ( Theory cs
  , Ob a
  , Into cs a ~ N a
  , Out cs (In a) ~ a
  , Lower (Rep (Vars :: Symbol +-> D)) a ~ R.Fm (In a)
  , Lower (Rep (Vars :: Symbol +-> M.Forms)) a ~ M.Fm (In a)
  ) =>
  Object (a :: Syntax cs)
  where
  view :: Shape cs (In a)
instance (Theory cs) => Object (UnitF :: Syntax cs) where view = Sh I
instance (Theory cs, KnownSymbol s) => Object (EMB s :: Syntax cs) where view = Sh Atom
instance (Object (a :: Syntax cs), Object b) => Object (a **! b) where
  view = tensor (view @_ @a) (view @_ @b)
instance (Object (a :: Syntax cs)) => Object (DualF a) where
  view = case view @_ @a of s@Sh{} -> Sh (Consumer s)
instance (Adds cs) => Object (InitF :: Syntax cs) where view = Sh ZeroOb
instance (Adds cs, Object (a :: Syntax cs), Object b) => Object (a + b) where
  view = case (view @_ @a, view @_ @b) of (s@Sh{}, t@Sh{}) -> Sh (Sum s t)

tensor :: (Theory cs) => Shape cs a -> Shape cs b -> Shape cs (a ** b)
tensor a@Sh{} b@Sh{} = Sh (Tensor a b)

type Arr cs x y = Free (Out cs x) (Out cs y)

join :: (Theory cs) => Merge a b c -> Shape cs a -> Shape cs b -> (Shape cs c, Arr cs (a ** b) c)
join SkipL _ b@Sh{} = (b, leftUnitor)
join SkipR a@Sh{} _ = (a, rightUnitor)
join Keep a@Sh{} b@Sh{} = (tensor a b, id)

route :: (Theory cs) => Shape cs x -> Split x l r -> (Shape cs l, Shape cs r, Arr cs x (l ** r))
route _ Zero = (Sh I, Sh I, leftUnitorInv)
route x@Sh{} L = (x, Sh I, rightUnitorInv)
route x@Sh{} R = (Sh I, x, leftUnitorInv)
route (Sh (Tensor a b)) (Branch f g h i) =
  case (route a f, route b g) of
    ((l@Sh{}, r@Sh{}, p), (u@Sh{}, v@Sh{}, q)) -> case (join h l u, join i r v) of
      ((s, m), (t, n)) -> (s, t, (m ** n) . swapInner . (p ** q))

-- A tensor with no exposed choices is already its own row. In
-- particular no case analysis is needed anywhere in either
-- multiplicative signature. Stop at a consumer even if it hides sums.
unchanged :: Shape cs a -> Maybe (R.Row a a)
unchanged (Sh I) = Just R.RI
unchanged (Sh Atom) = Just R.RA
unchanged (Sh (Consumer Sh{})) = Just R.RD
unchanged (Sh (Tensor a@Sh{} b@Sh{})) = R.RP <$> unchanged a <*> unchanged b
unchanged (Sh ZeroOb) = Nothing
unchanged (Sh Sum{}) = Nothing

-- Reassemble a row-indexed family in a tensor context. In the tensor
-- case split the right argument first and carry its row past the left.
glue
  :: forall cs a x b
   . (Theory cs, Ob (b :: Syntax cs))
  => Shape cs a
  -> Shape cs x
  -> (forall r. (Ob r) => R.Row a r -> Shape cs r -> Free (Out cs (x ** r)) b)
  -> Free (Out cs (x ** a)) b
glue a@(Sh I) _ k = k R.RI a
glue a@(Sh Atom) _ k = k R.RA a
glue a@(Sh (Consumer Sh{})) _ k = k R.RD a
glue (Sh ZeroOb) Sh{} _ = initiate . absorbL
glue (Sh (Sum l@Sh{} r@Sh{})) x@Sh{} k =
  (glue l x (\i -> k (R.RL i)) ||| glue r x (\j -> k (R.RR j))) . distL
glue a@(Sh Tensor{}) _ k | Just i <- unchanged a = k i a
glue (Sh (Tensor l@Sh{} r@Sh{})) x@Sh{} k =
  glue
    r
    (tensor x l)
    ( \j y@Sh{} ->
        glue l (tensor x y) (\i z@Sh{} -> k (R.RP i j) (tensor z y) . associator . exchange) . exchange
    )
    . associatorInv
  where
    exchange :: (Ob (p :: Syntax cs), Ob q, Ob t) => Free ((p ** q) ** t) ((p ** t) ** q)
    exchange = associatorInv . (id ** swap) . associator

type Commands cs body = forall x. Shape cs x -> body x -> Arr cs x (Dual Unit)

value
  :: forall cs body sig x a
   . (Theory cs) => Commands cs body -> Shape cs x -> Shape cs a -> R.Value body sig x a -> Arr cs x a
value _ _ _ (R.Var L) = id
value _ _ _ (R.Star Zero) = id
value _ x _ (R.Var p) = case route x p of (Sh{}, _, w) -> rightUnitor . w
value _ x _ (R.Star p) = case route x p of (_, _, w) -> leftUnitor . w
value run x (Sh (Tensor a b)) (R.PairV p v u) = case route x p of
  (l, r, w) -> (value run l a v ** value run r b u) . w
value run x (Sh (Sum a@Sh{} Sh{})) (R.InL v) = lft . value run x a v
value run x (Sh (Sum Sh{} b@Sh{})) (R.InR v) = rgt . value run x b v
value run x (Sh (Consumer a@Sh{})) (R.Box p k) = case route x p of
  (captured@Sh{}, _, w) ->
    curryDual (glue a captured (\i y -> run (tensor captured y) (k i))) . rightUnitor . w

-- A call selects exactly one consumer. Its shape supplies the argument
-- type, so no search for a type or for a well-typed wiring is necessary.
invoke
  :: forall cs body sig x a r
   . (Theory cs)
  => Commands cs body -> Shape cs x -> Split x (Dual a) r -> R.Value body sig r a -> Arr cs x (Dual Unit)
invoke run x p v = case route x p of
  (Sh (Consumer a@Sh{}), r, w) -> applyDual @(Syntax cs) @(Out cs a) . (id ** value run r a v) . w

single :: (Theory cs) => Commands cs (R.Call Empty)
single x (R.Call Bound p v) = invoke single x p v

multiple :: (Theory cs, IsoMixStructures `Elems` cs) => Commands cs (M.Result Unit)
multiple x t = dualUnitInv . result x (Sh I) t

result :: (Theory cs, IsoMixStructures `Elems` cs) => Shape cs x -> Shape cs a -> M.Result a x -> Arr cs x a
result x a (M.Done v) = value multiple x a v
result x a@Sh{} (M.Run p (M.Call q v) t) = case route x p of
  (l, r, w) -> leftUnitor . ((dualUnit . invoke multiple l q v) ** result r a t) . w

assemble
  :: (Theory cs)
  => Shape cs a -> Shape cs b -> (forall r. (Ob r) => R.Row a r -> Shape cs r -> Shape cs b -> Arr cs r b) -> Arr cs a b
assemble x@Sh{} y@Sh{} row = case unchanged x of
  Just i -> row i x y
  Nothing -> glue x (Sh I) (\i r@Sh{} -> row i r y . leftUnitor) . leftUnitorInv

readSingle :: forall cs (x :: NORM cs) y. (Backend cs ~ D) => Norm x y -> Free (UN N x) (UN N y)
readSingle (Normal @a @b (R.NF k)) =
  assemble (view @cs @a) (view @cs @b) (\i r y -> value single r y (k i))

readMultiple
  :: forall cs (x :: NORM cs) y. (Backend cs ~ M.Forms, IsoMixStructures `Elems` cs) => Norm x y -> Free (UN N x) (UN N y)
readMultiple (Normal @a @b (M.NF k)) =
  assemble (view @cs @a) (view @cs @b) (\i r y -> result r y (k i))

-- Read back an equivalent representative. IsoMix can have several
-- representatives of the same arrow, distinguished by call placement.
denormalize :: forall cs (x :: NORM cs) y. Norm x y -> Free (UN N x) (UN N y)
denormalize f@Normal{} = readRows f

-- The terminal object is derived, with no additional FREE primitive.
instance (Adds cs) => HasTerminalObject (NORM cs) where
  type TerminalObject = Dual InitialObject
  terminate @x =
    withObDual @(NORM cs) @x $
      dual @(NORM cs) @InitialObject @(Dual x) initiate . doubleNegInv @(NORM cs) @x

-- Equality alone needs no readback dictionaries.
equivalent :: forall {cs} (a :: Syntax cs) b. (Theory cs) => Free a b -> Free a b -> Bool
equivalent f g = same @cs (retract @cs @(Interpret cs) f) (retract @cs @(Interpret cs) g)

instance (Theory cs) => FunctorForRep (Vars :: Symbol +-> NORM cs) where
  type Vars @ s = N (EMB s)
  fmap SymRefl = id

-- Mapping into a stronger theory may identify previously distinct arrows.
type Into ds (a :: Syntax cs) = Lower (Rep (Vars :: Symbol +-> NORM ds)) a
interpret
  :: forall ds {cs} (a :: NORM cs) b
   . (Theory ds, All cs (NORM ds))
  => Norm a b
  -> Norm (Into ds (UN N a)) (Into ds (UN N b))
interpret f = retract @cs @(Rep (Vars :: Symbol +-> NORM ds)) (denormalize f)

roundTrip :: forall {cs} (a :: NORM cs) b. Norm a b -> Bool
roundTrip f@Normal{} = normalize (denormalize f) == f

type X cs = N (EMB "a") :: NORM cs
type Y cs = N (EMB "b") :: NORM cs

structural :: forall cs. (Theory cs) => Bool
structural =
  let p = applyDual @(NORM cs) @(X cs)
      q = curryDual @(NORM cs) @(Dual (X cs)) @(X cs) p
      s = swap @(NORM cs) @(X cs) @(Y cs)
      t = tripleNeg @(X cs)
  in roundTrip p
       && roundTrip q
       && roundTrip s
       && roundTrip t
       && q == id
       && t . doubleNegInv @_ @(Dual (X cs)) == id
       && normalize (denormalize (s ** p)) == s ** p

additives :: forall cs. (Adds cs) => Bool
additives =
  let d = distL @(NORM cs) @(X cs || InitialObject) @(Y cs) @(Y cs)
      z = absorbR @(NORM cs) @(X cs)
      t = terminate @(NORM cs) @(X cs)
      b = applyDual @(NORM cs) @((X cs || InitialObject) ** (Y cs || Y cs))
      l = lft @(NORM cs) @(Y cs) @(Y cs)
      r = rgt @(NORM cs) @(Y cs) @(Y cs)
  in roundTrip d
       && roundTrip z
       && roundTrip t
       && roundTrip b
       && roundTrip (dual d)
       && roundTrip ((id ||| id) . l)
       && l /= r

-- Use two distinct projections with equal codomains so that swapping
-- the components also gives a nontrivial test of both beta equations.
negativeProduct :: forall cs. (Adds cs) => Bool
negativeProduct =
  let p = dual (lft @(NORM cs) @(X cs) @(X cs))
      q = dual (rgt @(NORM cs) @(X cs) @(X cs))
      s = pairDual @(X cs) @(X cs) q p
  in p /= q && p . s == q && q . s == p && pairDual @(X cs) @(X cs) p q == id && roundTrip s

-- A second interpretation checks readback independently of both
-- equality algorithms. Give every symbol two possible values.
instance FunctorForRep (Vars :: Symbol +-> FINREL) where
  type Vars @ s = Unit || Unit
  fmap SymRefl = id

preserves :: forall {cs} (a :: Syntax cs) b. (All cs FINREL, Theory cs, Ob (N a), Ob (N b)) => Free a b -> Bool
preserves f =
  retract @cs @(Rep (Vars :: Symbol +-> FINREL)) f
    == retract @cs @(Rep (Vars :: Symbol +-> FINREL)) (denormalize (normalize f))

test :: TestTree
test =
  testGroup
    "NORM"
    [ testProperty "Dialogue" $ check "structure" (structural @Plain)
    , testProperty "IsoMix" $ do
        check "structure" (structural @Mix)
        let e = dualityCounit @(NORM Mix) @(X Mix)
        check "parallel calls" (roundTrip (leftUnitor . (e ** e)))
    , testProperty "products of negated objects" $ do
        check "Dialogue" (negativeProduct @Sums)
        check "IsoMix" (negativeProduct @MixSums)
    , testProperty "additive Dialogue" $ check "structure" (structural @Sums && additives @Sums)
    , testProperty "additive IsoMix" $ do
        check "structure" (structural @MixSums && additives @MixSums)
        let e = dualityCounit @(NORM MixSums) @(X MixSums)
            t = terminate @(NORM MixSums) @Unit
            h = leftUnitor . (e ** t) . rightUnitorInv
        check "zero absorbs" (roundTrip h && h == terminate)
    , testProperty "strengthening Dialogue to IsoMix identifies the swap of poles" $ do
        let s = swap @(NORM Plain) @(Dual Unit) @(Dual Unit)
        check "distinct" (s /= id)
        check "equal after mix" (interpret @Mix s == id)
        check "the square commutes" (interpret @MixSums (interpret @Mix s) == interpret @MixSums (interpret @Sums s))
    , testProperty "readback preserves the finite relation" $ do
        let d = distL @(Syntax Sums) @(EMB "a" || InitialObject) @Unit @Unit
            e = dualityCounit @(Syntax MixSums) @(EMB "b" || Unit)
        check "wiring" (preserves (swap @(Syntax Plain) @(EMB "a") @(EMB "a")))
        check "higher order" (preserves (tripleNeg @(EMB "a" :: Syntax Mix)))
        check "case analysis" (preserves d && preserves (dual d))
        check "two calls" (preserves (leftUnitor . (e ** e)))
    , testProperty "normalization is compatible with FREE composition" $ do
        let s = swap @(Syntax Plain) @(EMB "a") @(EMB "a")
        check "symmetry" (equivalent (s . s) id && normalize (s . s) == normalize s . normalize s)
        let a = leftUnitor @(Syntax Plain) @(EMB "a") . leftUnitorInv
        check "unitors read back as the identity" (case denormalize (normalize a) of Nil -> True; _ -> False)
        check "different wiring" (not (equivalent s id))
    ]
