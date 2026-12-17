{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The distributive presentation of additive dialogue forms.
-- A row traverses sums and tensors but stops at a consumer.
module Examples.Duploid.Rows where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Examples.Duploid.Substitution
import Examples.Duploid.Typed hiding (Value)
import GHC.TypeLits (KnownSymbol)
import Proarrow.Category.Instance.Free (FREE (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..), UnitF, type (**!))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DualF)
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..), type (+))
import Proarrow.Colimit.Initial (HasInitialObject (..), InitF)
import Proarrow.Core (CategoryOf (..), Profunctor (..), Promonad (..), UN, WrappedOb, dimapDefault, type (+->))
import Proarrow.Limit.Terminal (HasTerminalObject (..))
import Prelude hiding (id, (**), (.), (||))

type Formula = Tree '[HasInitialObject, HasBinaryCoproducts, Distributive]

-- The first index remembers tags, even when two summands agree.
-- The second is the actual multiplicative context available in this row.
data Row (a :: Formula) (x :: Formula) where
  RI :: Row Unit Unit
  RA :: (KnownSymbol s) => Row (EMB s) (EMB s)
  RD :: (Known a) => Row (Dual a) (Dual a)
  RP :: (Ob l, Ob r) => Row a l -> Row b r -> Row (a ** b) (l ** r)
  RL :: Row a x -> Row (a || b) x
  RR :: Row b x -> Row (a || b) x

data Some a where
  Some :: (Ob x) => Row a x -> Some a

data Shape (a :: Formula) where
  SUnit :: Shape Unit
  SAtom :: (KnownSymbol s) => Shape (EMB s)
  SDual :: (Known a) => Shape (Dual a)
  STensor :: (Known a, Known b) => Shape (a ** b)
  SZero :: Shape InitialObject
  SSum :: (Known a, Known b) => Shape (a || b)

class (Ob a) => Known (a :: Formula) where
  shape :: Shape a
instance Known UnitF where shape = SUnit
instance (KnownSymbol s) => Known (EMB s) where shape = SAtom
instance (Known a) => Known (DualF a) where shape = SDual
instance (Known a, Known b) => Known (a **! b) where shape = STensor
instance Known InitF where shape = SZero
instance (Known a, Known b) => Known (a + b) where shape = SSum

rows :: forall a. (Known a) => [Some a]
rows = case shape @a of
  SUnit -> [Some RI]
  SAtom -> [Some RA]
  SDual -> [Some RD]
  STensor @l @r -> [Some (RP i j) | Some i <- rows @l, Some j <- rows @r]
  SZero -> []
  SSum @l @r -> [Some (RL i) | Some i <- rows @l] ++ [Some (RR j) | Some j <- rows @r]

-- A box owns its captures once. Even an empty table carries their
-- pruning witness. Every branch may split those captures differently.
type Entries (body :: Formula -> Type) x a = forall r. (Ob r) => Row a r -> body (x ** r)
type Cases sig x a = Entries (Call sig) x a
type Val sig = Value (Call sig) sig
data Value (body :: Formula -> Type) (sig :: Formula -> Type) (x :: Formula) (a :: Formula) where
  Var :: (KnownSymbol s) => Split x (EMB s) Unit -> Value body sig x (EMB s)
  Star :: Split x Unit Unit -> Value body sig x Unit
  PairV :: (Ob l, Ob r) => Split x l r -> Value body sig l a -> Value body sig r b -> Value body sig x (a ** b)
  InL :: Value body sig x a -> Value body sig x (a || b)
  InR :: Value body sig x b -> Value body sig x (a || b)
  Box :: (Ob z, Known a) => Split x z Unit -> Entries body z a -> Value body sig x (Dual a)

data Call (sig :: Formula -> Type) (x :: Formula) where
  Call :: (Ob r) => Head sig h a -> Split x h r -> Val sig r a -> Call sig x

instance Pack (Value body sig) where
  type Symbols (Value body sig) = sig
  pack (Var f) = case trim f of Trim i p -> Packed i (Var p)
  pack (Star f) = Packed f (Star Zero)
  pack (PairV f l r) = case trim f of Trim i p -> Packed i (PairV p l r)
  pack (InL v) = case pack v of Packed i u -> Packed i (InL u)
  pack (InR v) = case pack v of Packed i u -> Packed i (InR u)
  pack (Box i t) = Packed i (Box (everything (fst (clean i))) t)

-- Move a partition through a known pruning, in either direction.
shrink :: Split x z Unit -> Split x a b -> Split z a b
shrink Zero Zero = Zero
shrink L p = p
shrink (Branch i j m SkipL) (Branch p q h k) = combine m (shrink i p) (shrink j q) h k

expand :: Split x z Unit -> Split z a b -> Split x a b
expand Zero Zero = Zero
expand L p = p
expand (Branch i j m SkipL) p = case unmerge m p of
  Parts l r h k -> case (sizes l, sizes r) of
    ((a, b), (c, d)) ->
      withSize a $
        withSize b $
          withSize c $
            withSize d $
              Branch (expand i l) (expand j r) h k

-- Reading the tags also supplies the payload substitution for the
-- chosen row. The selected context may depend on the tags.
data Selected body sig x a where
  Selected :: (Ob r) => Row a r -> Sub (Value body sig) x r -> Selected body sig x a

select :: Value body sig x a -> Selected body sig x a
select (Var p) = Selected RA (Atom p)
select (Star p) = Selected RI (Nil p)
select (PairV p l r) = case (select l, select r) of
  (Selected a f, Selected b g) -> Selected (RP a b) (Pair (regroup p) f g)
select (InL v) = case select v of Selected i f -> Selected (RL i) f
select (InR v) = case select v of Selected i f -> Selected (RR i) f
select t@Box{} = Selected RD (Closure t)

replaceWith
  :: (forall l r. Sub (Value body sig) l r -> body r -> body l)
  -> Sub (Value body sig) x y
  -> Value body sig y a
  -> Value body sig x a
replaceWith _ env (Var f) = case pull env f of
  Divided p l r -> case clean p of
    (a, b) -> case unit b r of
      Refl -> case l of
        Same -> Var p
        Atom q -> case whole a q of Refl -> Var p
replaceWith _ env (Star f) = case pull env f of
  Divided p l r -> case clean p of
    (a, b) -> case (unit a l, unit b r) of (Refl, Refl) -> Star p
replaceWith reduce env (PairV f l r) = case pull env f of
  Divided p a b -> PairV p (replaceWith reduce a l) (replaceWith reduce b r)
replaceWith reduce env (InL v) = InL (replaceWith reduce env v)
replaceWith reduce env (InR v) = InR (replaceWith reduce env v)
replaceWith reduce env (Box f k) = case pull env f of
  Divided p l r -> case unit (snd (clean p)) r of
    Refl -> Box p (\i -> reduce (parallel l Same) (k i))

replace :: Sub (Val sig) x y -> Val sig y a -> Val sig x a
replace = replaceWith cutRow

cutRow :: Sub (Val sig) x y -> Call sig y -> Call sig x
cutRow env (Call hd f v) = case pull env f of
  Divided p l r ->
    let w = replace r v
    in case hd of
         Named e -> case unit (fst (clean p)) l of Refl -> Call (Named e) p w
         Bound -> case l of
           Same -> Call Bound p w
           Symbol e -> Call (Named e) p w
           Closure (Box i k) -> case whole (fst (clean p)) i of
             Refl -> case select w of
               Selected j args -> cutRow (Pair (regroup p) Same args) (k j)

-- Reindex only the outer split of each value. Tags add no ports.
change :: (forall l r. Split x l r -> Split y l r) -> Value body sig x a -> Value body sig y a
change f (Var p) = Var (f p)
change f (Star p) = Star (f p)
change f (PairV p l r) = PairV (f p) l r
change f (InL v) = InL (change f v)
change f (InR v) = InR (change f v)
change f (Box p k) = Box (f p) k

apart :: (Ob a, Ob b) => Split x a Unit -> Split y b Unit -> Split (x ** y) a b
apart i j = Branch i (flipSplit j) (skipRight (fst (sizes i))) SkipL

pair :: Value body sig x a -> Value body sig y b -> Value body sig (x ** y) (a ** b)
pair f g = case (pack f, pack g) of
  (Packed i l, Packed j r) -> PairV (apart i j) l r

etaWith
  :: (forall y b r. (Known b, Ob r) => Split y (Dual b) r -> Value body sig r b -> body y) -> Row a x -> Value body sig x a
etaWith _ RI = Star Zero
etaWith _ RA = Var L
etaWith invoke RD = Box L (\i -> case pack (etaWith invoke i) of Packed p v -> invoke (apart L p) v)
etaWith invoke (RP i j) = pair (etaWith invoke i) (etaWith invoke j)
etaWith invoke (RL i) = InL (etaWith invoke i)
etaWith invoke (RR i) = InR (etaWith invoke i)

eta :: Row a x -> Val sig x a
eta = etaWith (Call Bound)

-- Every input row has a canonical pruning, even when the answer
-- has no alternatives from which to recover it.
data Pruned x where
  Pruned :: (Ob z) => Split x z Unit -> Pruned x
prune :: Row a x -> Pruned x
prune RI = Pruned Zero
prune RA = Pruned L
prune RD = Pruned L
prune (RP l r) = case (prune l, prune r) of
  (Pruned i, Pruned j) -> case joinBlocks (fst (sizes i)) (fst (sizes j)) of
    Joined z m -> withSize z (Pruned (Branch i j m SkipL))
prune (RL i) = prune i
prune (RR i) = prune i

box :: (Known a) => Row b x -> Cases sig x a -> Val sig x (Dual a)
box i k = case prune i of
  Pruned p ->
    Box
      p
      ( \j -> case k j of
          Call h (Branch l r f g) v -> Call h (Branch (shrink p l) r f g) v
      )

open :: Val sig x (Dual Unit) -> Call sig x
open (Box p k) = case k RI of
  Call h f v -> Call h (expand p (dropRight f)) v

close :: Row a x -> Call sig x -> Val sig x (Dual Unit)
close i (Call h f v) = box i (\RI -> Call h (addRight f) v)

-- A finite table represented by its lookup function. The row argument
-- refines the source context. Equality visits every row, including both
-- tags of a repeated summand, and compares the resulting syntax.
type data Forms (sig :: Formula -> Type) = Fm Formula
data NF (a :: Forms sig) (b :: Forms sig) where
  NF :: (Known a, Known b) => (forall x. (Ob x) => Row a x -> Val sig x b) -> NF (Fm a :: Forms sig) (Fm b)

instance CategoryOf (Forms sig) where
  type (~>) = NF
  type Ob a = (WrappedOb Fm a, Known (UN Fm a))
instance Profunctor (NF :: Forms sig +-> Forms sig) where
  dimap = dimapDefault
  r \\ NF{} = r
instance Promonad (NF :: Forms sig +-> Forms sig) where
  id @(Fm _) = NF eta
  NF g . NF f = NF (\i -> case select (f i) of Selected j env -> replace env (g j))

instance MonoidalProfunctor (NF :: Forms sig +-> Forms sig) where
  one = id
  NF f ** NF g = NF (\(RP i j) -> pair (f i) (g j))
instance Monoidal (Forms sig) where
  type Unit = Fm Unit
  type a ** b = Fm (UN Fm a ** UN Fm b)
  withOb2 @(Fm _) @(Fm _) r = r
  leftUnitor @(Fm _) =
    NF (\(RP RI i) -> change (\p -> case sizes p of (l, r) -> withSize l $ withSize r $ Branch Zero p SkipL SkipL) (eta i))
  leftUnitorInv @(Fm _) = NF (\i -> change (\(Branch Zero p SkipL SkipL) -> p) (eta (RP RI i)))
  rightUnitor @(Fm _) = NF (\(RP i RI) -> change addRight (eta i))
  rightUnitorInv @(Fm _) = NF (\i -> change dropRight (eta (RP i RI)))
  associator @(Fm _) @(Fm _) @(Fm _) =
    NF
      ( \(RP (RP a b) c) -> case (pack (eta a), pack (eta b), pack (eta c)) of
          (Packed i x, Packed j y, Packed k z) -> case beside (fst (clean j)) (fst (clean k)) of
            Adjacent m p -> PairV (Branch (apart i j) (flipSplit k) (skipRight (fst (sizes i))) m) x (PairV p y z)
      )
  associatorInv @(Fm _) @(Fm _) @(Fm _) =
    NF
      ( \(RP a (RP b c)) -> case (pack (eta a), pack (eta b), pack (eta c)) of
          (Packed i x, Packed j y, Packed k z) -> case beside (fst (clean i)) (fst (clean j)) of
            Adjacent m p -> PairV (Branch i (apart j k) m SkipL) (PairV p x y) z
      )
instance SymMonoidal (Forms sig) where
  swap @(Fm _) @(Fm _) =
    NF
      ( \(RP a b) -> case (pack (eta a), pack (eta b)) of
          (Packed i x, Packed j y) -> PairV (flipSplit (apart i j)) y x
      )
instance Dialogue (Forms sig) where
  type Dual a = Fm (Dual (UN Fm a))
  withObDual @(Fm _) r = r
  applyDual @(Fm _) =
    NF
      ( \i@(RP RD a) -> case pack (eta a) of
          Packed p v -> close i (Call Bound (apart L p) v)
      )
  curryDual @(Fm _) @(Fm _) (NF f) = NF (\i -> box i (\j -> open (f (RP i j))))

instance HasInitialObject (Forms sig) where
  type InitialObject = Fm InitialObject
  initiate @(Fm _) = NF (\case {})
instance HasTerminalObject (Forms sig) where
  type TerminalObject = Fm (Dual InitialObject)
  terminate @(Fm _) = NF (\i -> box i (\case {}))
instance HasBinaryCoproducts (Forms sig) where
  type a || b = Fm (UN Fm a || UN Fm b)
  withObCoprod @(Fm _) @(Fm _) r = r
  lft @(Fm _) @(Fm _) = NF (\i -> InL (eta i))
  rgt @(Fm _) @(Fm _) = NF (\i -> InR (eta i))
  NF f ||| NF g = NF (\case RL i -> f i; RR i -> g i)
instance Distributive (Forms sig) where
  distL @(Fm _) @(Fm _) @(Fm _) = NF (\case RP x (RL i) -> InL (eta (RP x i)); RP x (RR i) -> InR (eta (RP x i)))
  distR @(Fm _) @(Fm _) @(Fm _) = NF (\case RP (RL i) x -> InL (eta (RP i x)); RP (RR i) x -> InR (eta (RP i x)))
  absorbL @(Fm _) = NF (\case {})
  absorbR @(Fm _) = NF (\case {})

command :: (Known a) => sig a -> NF (Fm a :: Forms sig) (Fm (Dual Unit))
command e = NF (\i -> case pack (eta i) of Packed p v -> close i (Call (Named e) (flipSplit p) v))

equal :: Match sig -> NF (a :: Forms sig) b -> NF a b -> Bool
equal match (NF @x f) (NF g) = and [same match (f i) (g i) | Some i <- rows @x]

same :: Match sig -> Val sig x a -> Val sig x a -> Bool
same _ Var{} Var{} = True
same _ Star{} Star{} = True
same match (PairV p l r) (PairV q s t) = case sameSplit p q of
  Just (Refl, Refl) -> same match l s && same match r t
  Nothing -> False
same match (InL l) (InL r) = same match l r
same match (InR l) (InR r) = same match l r
same _ InL{} InR{} = False
same _ InR{} InL{} = False
same match (Box @_ @a p f) (Box q g) = case sameSplit p q of
  Just (Refl, Refl) -> and [sameCall match (f i) (g i) | Some i <- rows @a]
  Nothing -> False

sameCall :: Match sig -> Call sig x -> Call sig x -> Bool
sameCall match (Call h p x) (Call k q y) = case sameSplit p q of
  Just (Refl, Refl) -> case (h, k) of
    (Bound, Bound) -> same match x y
    (Named e, Named d) -> case match e d of Just Refl -> same match x y; Nothing -> False
  Nothing -> False
