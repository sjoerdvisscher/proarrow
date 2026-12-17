{-# LANGUAGE DeriveFunctor #-}

-- | Intrinsic eta-long forms. Stable splits distribute context leaves
-- without reordering either output. There are no variable names, binder counts or arbitrary arrows
-- in the syntax. Tensor retains its parentheses until erasure.
module Examples.Duploid.Typed where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Examples.Duploid.Focused (NoArrows, Syntax)
import Examples.Duploid.Hereditary qualified as H
import Proarrow.Category.Instance.Free (FREE (..), Free)
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal, UnitF, swapInner)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), DualF)
import Proarrow.Core (CategoryOf (..), Promonad (..))
import Prelude hiding (id, (**), (.))

-- Allow object formers beyond the multiplicative dialogue fragment.
-- The rows presented to Split still contain only units, pairs and ports.
type Tree cs = FREE (Monoidal ': SymMonoidal ': Dialogue ': cs) NoArrows

-- A stable split on a tensor tree. Unit has no choice and every port
-- has exactly one choice. The two outputs inherit the input bracketing
-- after pruning empty branches, including the case of two empty inputs.
type family IsUnit (x :: Tree cs) :: Bool where
  IsUnit UnitF = True
  IsUnit x = False

type family IsPort (x :: Tree cs) :: Bool where
  IsPort (EMB s) = True
  IsPort (DualF a) = True
  IsPort x = False

data Merge (a :: Tree cs) (b :: Tree cs) (c :: Tree cs) where
  SkipL :: Merge Unit b b
  SkipR :: (IsUnit a ~ False) => Merge a Unit a
  Keep :: (IsUnit a ~ False, IsUnit b ~ False) => Merge a b (a ** b)

data Split (x :: Tree cs) (l :: Tree cs) (r :: Tree cs) where
  Zero :: Split Unit Unit Unit
  L :: (Ob a, IsUnit a ~ False, IsPort a ~ True) => Split a a Unit
  R :: (Ob a, IsUnit a ~ False, IsPort a ~ True) => Split a Unit a
  Branch
    :: (Ob l, Ob r, Ob u, Ob v)
    => Split x l r -> Split y u v -> Merge l u a -> Merge r v b -> Split (x ** y) a b

-- Structural terms have no opaque operations. The signature of a
-- generated term indexes each symbol by the block it consumes.
data NoOp (a :: Syntax)
type Value = Term NoOp
type Body sig x = Term sig x (Dual Unit)
type Command x = Body NoOp x

data Term (sig :: Syntax -> Type) (x :: Syntax) (a :: Syntax) where
  Variable :: (Ob (EMB s :: Syntax)) => Split x (EMB s) Unit -> Term sig x (EMB s)
  Trivial :: Split x Unit Unit -> Term sig x Unit
  Together :: (Ob l, Ob r, Ob a, Ob b) => Split x l r -> Term sig l a -> Term sig r b -> Term sig x (a ** b)
  MuTilde :: (Ob x, Ob a, Ob b, Ob r) => Head sig h b -> Split (x ** a) h r -> Term sig r b -> Term sig x (Dual a)

-- A bound head consumes a port. A named head takes no input
-- from the context, leaving every port for the argument.
data Head (sig :: Tree cs -> Type) (h :: Tree cs) (b :: Tree cs) where
  Bound :: Head sig (Dual b) b
  Named :: sig b -> Head sig Unit b

structural :: Value x a -> Term sig x a
structural (Variable f) = Variable f
structural (Trivial f) = Trivial f
structural (Together f l r) = Together f (structural l) (structural r)
structural (MuTilde Bound f args) = MuTilde Bound f (structural args)

-- An environment has exactly the leaves of its context. Dual introduces
-- one consumer regardless of the size of its argument block.
data Ports (x :: Tree cs) v where
  None :: Ports Unit v
  Port :: (IsPort x ~ True) => v -> Ports x v
  Fork :: Ports a v -> Ports b v -> Ports (a ** b) v
deriving instance Functor (Ports x)

merge :: Merge a b c -> Ports a v -> Ports b v -> Ports c v
merge SkipL None b = b
merge SkipR a None = a
merge Keep a b = Fork a b

split :: Split x l r -> Ports x v -> (Ports l v, Ports r v)
split Zero None = (None, None)
split L x = (x, None)
split R x = (None, x)
split (Branch f g h k) (Fork a b) =
  let (l, r) = split f a
      (u, v) = split g b
  in (merge h l u, merge k r v)

number :: Ports x () -> Int -> (Ports x Int, Int)
number None i = (None, i)
number (Port ()) i = (Port i, i + 1)
number (Fork a b) i =
  let (l, j) = number a i
      (r, k) = number b j
  in (Fork l r, k)

erase :: Ports x v -> Value x a -> [H.Term v]
erase = eraseWith (\case {})

eraseWith :: (forall a. sig a -> v) -> Ports x v -> Term sig x b -> [H.Term v]
eraseWith _ xs (Variable f) = case split f xs of (Port x, None) -> [H.Use x]
eraseWith _ _ (Trivial _) = []
eraseWith name xs (Together f l r) = case split f xs of
  (a, b) -> eraseWith name a l ++ eraseWith name b r
eraseWith name xs (MuTilde hd f@(Branch _ bound _ _) args) =
  let (ys, n) = number (layout bound) 0
      env = Fork (Right <$> xs) (Left <$> ys)
      (chosen, rest) = split f env
      target = case (hd, chosen) of
        (Bound, Port h) -> h
        (Named e, None) -> Right (name e)
  in [H.Bind n (H.Call target (eraseWith (Right . name) rest args))]

-- Only erasure needs port numbers. Every split already witnesses
-- the shape of its source, including the block under a binder.
layout :: Split x l r -> Ports x ()
layout Zero = None
layout L = Port ()
layout R = Port ()
layout (Branch p q _ _) = Fork (layout p) (layout q)

joining :: (Ob (a :: Tree cs), Ob b) => Merge a b c -> Free (a ** b) c
joining SkipL = leftUnitor
joining SkipR = rightUnitor
joining Keep = id

routing :: Split (x :: Tree cs) l r -> Free x (l ** r)
routing Zero = leftUnitorInv
routing L = rightUnitorInv
routing R = leftUnitorInv
routing (Branch f g h k) = (joining h ** joining k) . swapInner . (routing f ** routing g)

denote :: Value x a -> Free x a
denote (Variable f) = rightUnitor . routing f
denote (Trivial f) = rightUnitor . routing f
denote (Together shuffle l r) = (denote l ** denote r) . routing shuffle
denote (MuTilde @x @a @b Bound p v) =
  curryDual @Syntax @x @a (applyDual @Syntax @b . (id ** denote v) . routing p)

addRight :: Split x l r -> Split (x ** Unit) l r
addRight p = case sizes p of
  (l, r) -> withSize l $ withSize r $ Branch p Zero (skipRight l) (skipRight r)

dropRight :: Split (x ** Unit) l r -> Split x l r
dropRight (Branch p Zero h k) = case (h, k) of
  (SkipL, SkipL) -> p
  (SkipL, SkipR) -> p
  (SkipR, SkipL) -> p
  (SkipR, SkipR) -> p

-- Moving the bound block into the context leaves an empty binder.
expose :: Term sig x (Dual a) -> Body sig (x ** a)
expose (MuTilde h p v) = MuTilde h (addRight p) v

abstract :: (Ob x, Ob a) => Body sig (x ** a) -> Term sig x (Dual a)
abstract (MuTilde h p v) = MuTilde h (dropRight p) v

-- Evidence for pruning. Every output of a split is either the empty
-- block or a block with at least one leaf.
data Size (x :: Tree cs) where
  EmptyBlock :: Size Unit
  Nonempty :: (Ob a, IsUnit a ~ False) => Size a

data Joined a b where
  Joined :: Size c -> Merge a b c -> Joined a b

joinBlocks :: Size a -> Size b -> Joined a b
joinBlocks EmptyBlock b = Joined b SkipL
joinBlocks Nonempty EmptyBlock = Joined Nonempty SkipR
joinBlocks Nonempty Nonempty = Joined Nonempty Keep

sizeAfter :: Size a -> Size b -> Merge a b c -> Size c
sizeAfter _ b SkipL = b
sizeAfter a _ SkipR = a
sizeAfter Nonempty Nonempty Keep = Nonempty

sizes :: Split x l r -> (Size l, Size r)
sizes Zero = (EmptyBlock, EmptyBlock)
sizes L = (Nonempty, EmptyBlock)
sizes R = (EmptyBlock, Nonempty)
sizes (Branch f g h k) =
  let (l, r) = sizes f
      (u, v) = sizes g
  in (sizeAfter l u h, sizeAfter r v k)

-- Pull a request on a pruned block back into the original two children.
data Parts x y l r where
  Parts :: Split x a b -> Split y c d -> Merge a c l -> Merge b d r -> Parts x y l r

skipRight :: Size x -> Merge x Unit x
skipRight EmptyBlock = SkipL
skipRight Nonempty = SkipR

unmerge :: Merge x y z -> Split z l r -> Parts x y l r
unmerge SkipL s = Parts Zero s SkipL SkipL
unmerge SkipR s = case sizes s of
  (l, r) -> Parts s Zero (skipRight l) (skipRight r)
unmerge Keep (Branch f g h k) = Parts f g h k

-- Transpose the two levels of a binary partition. The two hidden
-- intermediate blocks retain the order induced by the original context.
data Regroup x a b c d where
  Regroup :: (Ob l, Ob r) => Split x l r -> Split l a c -> Split r b d -> Regroup x a b c d

regroup :: Split x l r -> Split l a b -> Split r c d -> Regroup x a b c d
regroup Zero Zero Zero = Regroup Zero Zero Zero
regroup L L Zero = Regroup L L Zero
regroup L R Zero = Regroup R Zero L
regroup R Zero L = Regroup L R Zero
regroup R Zero R = Regroup R Zero R
regroup (Branch f g h k) s t = case (unmerge h s, unmerge k t) of
  (Parts p q ma mb, Parts u v mc md) ->
    case (regroup f p u, regroup g q v) of
      (Regroup i i1 i2, Regroup j j1 j2) ->
        case (sizes i, sizes j) of
          ((il, ir), (jl, jr)) -> case (joinBlocks il jl, joinBlocks ir jr) of
            (Joined l ml, Joined r mr) ->
              withSize l (withSize r (Regroup (Branch i j ml mr) (combine ml i1 j1 ma mc) (combine mr i2 j2 mb md)))

withSize :: Size a -> ((Ob a) => r) -> r
withSize EmptyBlock r = r
withSize Nonempty r = r

combine :: Merge x y z -> Split x a b -> Split y c d -> Merge a c l -> Merge b d r -> Split z l r
combine SkipL Zero g SkipL SkipL = g
combine SkipR f Zero ma mb = case (ma, mb) of
  (SkipL, SkipL) -> f
  (SkipR, SkipL) -> f
  (SkipL, SkipR) -> f
  (SkipR, SkipR) -> f
combine Keep f g ma mb = case (sizes f, sizes g) of
  ((a, b), (c, d)) -> withSize a (withSize b (withSize c (withSize d (Branch f g ma mb))))

-- Substitute a normal tuple into the middle-four exchange. No term is
-- erased or traversed below its outer two pairs, even for binders.
interchange :: Term sig x ((a ** b) ** (c ** d)) -> Term sig x ((a ** c) ** (b ** d))
interchange (Together outer (Together first a b) (Together second c d)) =
  case regroup outer first second of
    Regroup whole left right -> Together whole (Together left a c) (Together right b d)

-- A partition is determined by the choices at its leaves. Matching
-- those choices recovers equality of the two existential child contexts.
sameMerge :: Merge x y a -> Merge x y b -> a :~: b
sameMerge SkipL SkipL = Refl
sameMerge SkipR SkipR = Refl
sameMerge Keep Keep = Refl

sameSplit :: Split x l r -> Split x u v -> Maybe (l :~: u, r :~: v)
sameSplit Zero Zero = Just (Refl, Refl)
sameSplit L L = Just (Refl, Refl)
sameSplit R R = Just (Refl, Refl)
sameSplit (Branch f g h k) (Branch p q m n) = do
  (Refl, Refl) <- sameSplit f p
  (Refl, Refl) <- sameSplit g q
  pure (sameMerge h m, sameMerge k n)
sameSplit _ _ = Nothing

type Match (sig :: Tree cs -> Type) = forall a b. sig a -> sig b -> Maybe (a :~: b)

equal :: Match sig -> Term sig x a -> Term sig x a -> Bool
equal _ Variable{} Variable{} = True
equal _ Trivial{} Trivial{} = True
equal match (Together f l r) (Together g u v) = case sameSplit f g of
  Just (Refl, Refl) -> equal match l u && equal match r v
  Nothing -> False
equal match (MuTilde h p x) (MuTilde k q y) = case sameSplit p q of
  Nothing -> False
  Just (Refl, Refl) -> case (h, k) of
    (Bound, Bound) -> equal match x y
    (Named e, Named d) -> case match e d of
      Just Refl -> equal match x y
      Nothing -> False
