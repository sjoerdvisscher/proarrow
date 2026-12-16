-- | Translate the shifted unary calculus into one-sided focused commands.
-- Edge labels name opaque heads. They are never substituted for ports.
module Examples.Duploid.Polarised
  ( Name (..)
  , translate
  , readCommand
  , mixed
  , Letter
  , Object (..)
  , Compiled
  , compileOpen
  , observeOpen
  , repeated
  , SomeEdge (..)
  , readPath
  , imageChecks
  ) where

import Data.List (sort)
import Data.Proxy (Proxy (..))
import Data.Typeable (Typeable, eqT, (:~:) (Refl))
import Examples.Duploid.Adjunction (Command, Edge, NEG (..), Op (..), POS (..), Shape (..), Term (..), encode)
import Examples.Duploid.Focused (Syntax, direct)
import Examples.Duploid.Games qualified as Games
import Examples.Duploid.Hereditary (Call (..), substitute)
import Examples.Duploid.Hereditary qualified as H
import GHC.TypeLits (KnownSymbol, Symbol)
import Proarrow.Category.Instance.Duploid (DUPLOID (..), IsPN (..), Neg, Pos, SDuploidObj (..))
import Proarrow.Category.Instance.Free (FREE (..), Free)
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..), SymMonoidal (..), swapInner)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Core (CategoryOf (..), Promonad (..))
import Prelude hiding (id, (**), (.))

data Name label = X | Y | Operation label deriving (Eq, Show)

-- Abstract a single port. The other port and all operations stay free.
abstract :: (Eq v) => v -> Call v -> H.Term v
abstract port body = H.Bind 1 (fmap (\v -> if v == port then Left 0 else Right v) body)

-- At positive cuts the first command receives a continuation.
-- At negative cuts the second receives a suspended computation.
translate
  :: forall s label x y
   . (Eq label)
  => (forall a b. Op s a b -> label) -> Term s x y -> Maybe (Call (Name label))
translate label = go
  where
    go :: forall i j. Term s i j -> Maybe (Call (Name label))
    go Identity = case pn @i of
      SP -> pure (Call Y [H.Use X])
      SN -> pure (Call X [H.Use Y])
    go (Generator e) = pure (Call (Operation (label (FromEdge e))) [H.Use X, H.Use Y])
    go Delay = pure (Call Y [H.Use X])
    go Force = pure (Call X [H.Use Y])
    go Wrap = pure (Call Y [H.Use X])
    go Unwrap = pure (Call X [H.Use Y])
    go (ThenP l r) = do
      f <- go l
      g <- go r
      substitute (\case Y -> Just (abstract X g); v -> Just (H.Use v)) f
    go (ThenN l r) = do
      f <- go l
      g <- go r
      substitute (\case X -> Just (abstract Y f); v -> Just (H.Use v)) g

-- Read the unary fragment back. The two universal heads give the two
-- eta contractions: boxing X(y) or stacking Y(x) yields an identity.
readCommand :: forall label. Call (Name label) -> Maybe (Shape label)
readCommand = readBody Just
  where
    readBody :: forall v. (v -> Maybe (Name label)) -> Call v -> Maybe (Shape label)
    readBody env (Call k args) = case (env k, args) of
      (Just Y, [v]) -> Input <$> value v
      (Just X, [w]) -> Output <$> stack w
      (Just (Operation op), [v, w]) -> Node <$> value v <*> pure op <*> stack w
      _ -> Nothing
      where
        open port (Left 0) = Just port
        open _ (Left _) = Nothing
        open port (Right u) = case (port, env u) of
          (X, Just X) -> Nothing
          (Y, Just Y) -> Nothing
          (_, other) -> other
        value (H.Use u) = case env u of
          Just X -> Just Nothing
          _ -> Nothing
        value (H.Bind 1 c) = do
          t <- readBody (open Y) c
          pure (case t of Output Nothing -> Nothing; _ -> Just t)
        value _ = Nothing
        stack (H.Use u) = case env u of
          Just Y -> Just Nothing
          _ -> Nothing
        stack (H.Bind 1 c) = do
          t <- readBody (open X) c
          pure (case t of Input Nothing -> Nothing; _ -> Just t)
        stack _ = Nothing

-- Abstract each occurrence of a generator as an extra consumer input.
-- Keep these parameters in execution order, independently of bracketing.
type Open (ops :: Syntax) x y = Free (ops ** (x ** y)) (Dual Unit)

edge :: forall (x :: Syntax) y. (Ob x, Ob y) => Open (Dual (x ** y)) x y
edge = applyDual @Syntax @(x ** y)

positive
  :: forall (l :: Syntax) r x a y
   . (Ob l, Ob r, Ob x, Ob a, Ob y)
  => Open l x (Dual a) -> Open r a y -> Open (l ** r) x y
positive f g =
  let k = curryDual @Syntax @(r ** y) @a (g . (id ** swap) . associator)
  in f . associator . (id ** k) . swapInner

negative
  :: forall (l :: Syntax) r x a y
   . (Ob l, Ob r, Ob x, Ob a, Ob y)
  => Open l x a -> Open r (Dual a) y -> Open (l ** r) x y
negative f g =
  let v = curryDual @Syntax @(l ** x) @a (f . associator)
  in g . (id ** swap) . associator . (id ** v) . swap . swapInner

type A = EMB "positive" :: Syntax
type B = EMB "negative" :: Syntax
type F = Dual (A ** Dual A)
type G = Dual (A ** B)
type K = Dual (Dual B ** B)

-- Compare at the same five inputs. All residual data variables are
-- atomic, so even the eta-long structural answers can be compared literally.
mixed :: forall label. (Eq label) => label -> label -> label -> Call (Name label) -> Call (Name label) -> Bool
mixed f g k first second =
  let front = edge @A @(Dual A)
      middle = edge @A @B
      back = edge @(Dual B) @B
      lhs = positive front (negative middle back)
      rhs = negative (positive front middle) back . (associatorInv ** id)
      check :: Open (F ** (G ** K)) A B -> Call (Name label) -> Bool
      check term expected =
        let result = direct term
        in Games.syntax term == Just result && fill [f, g, k] result == Just expected
  in first /= second && check lhs first && check rhs second

-- Only the atomic vertices need a choice of distinct object names.
type Graph s = DUPLOID (Command s)
type family Letter (x :: Graph s) :: Symbol
type family V (p :: POS s) :: Syntax where
  V (BaseP a :: POS s) = EMB (Letter (P (BaseP a) :: Graph s))
  V (Thunk n) = Dual (KPort n)
type family KPort (n :: NEG s) :: Syntax where
  KPort (BaseN b :: NEG s) = EMB (Letter (N (BaseN b) :: Graph s))
  KPort (Return p) = Dual (V p)

data Object (x :: Graph s) where
  AtomP :: forall {s} a. (Typeable a, KnownSymbol (Letter (P (BaseP a) :: Graph s))) => Object (P (BaseP a) :: Graph s)
  AtomN :: forall {s} b. (Typeable b, KnownSymbol (Letter (N (BaseN b) :: Graph s))) => Object (N (BaseN b) :: Graph s)
  Thunked :: Object (N n :: Graph s) -> Object (P (Thunk n) :: Graph s)
  Returned :: Object (P p :: Graph s) -> Object (N (Return p) :: Graph s)

type Ports x = (Games.KnownShape (V (Pos x)), Games.KnownShape (KPort (Neg x)))

withPorts :: Object x -> ((Ports x) => r) -> r
withPorts AtomP r = r
withPorts AtomN r = r
withPorts (Thunked x) r = withPorts x r
withPorts (Returned x) r = withPorts x r

-- Hide only the parameter block. The input and output types of the
-- original path still determine its two data ports.
data Compiled label (x :: Graph s) (y :: Graph s) where
  Compiled
    :: (Games.KnownShape ops, Ports x, Ports y)
    => Object y -> [label] -> Open ops (V (Pos x)) (KPort (Neg y)) -> Compiled label x y

compileOpen
  :: forall s label (x :: Graph s) y
   . (forall a b. Edge s a b -> Object b)
  -> (forall a b. Op s a b -> label)
  -> Object x
  -> Term s x y
  -> Compiled label x y
compileOpen target label = go
  where
    go :: forall i j. Object i -> Term s i j -> Compiled label i j
    go x term = withPorts x $ case term of
      Identity -> case pn @i of
        SP -> Compiled x [] (applyDual . swap . leftUnitor)
        SN -> Compiled x [] (applyDual . leftUnitor)
      Generator e ->
        let y = target e
        in withPorts y $
             Compiled y [label (FromEdge e)] (edge @(V (Pos i)) @(KPort (Neg j)))
      Delay -> Compiled (Returned x) [] (applyDual . swap . leftUnitor)
      Wrap -> Compiled (Thunked x) [] (applyDual . swap . leftUnitor)
      Force -> case x of
        Returned y -> withPorts y (Compiled y [] (applyDual . leftUnitor))
      Unwrap -> case x of
        Thunked y -> withPorts y (Compiled y [] (applyDual . leftUnitor))
      ThenP l r -> case go x l of
        Compiled mid ls f -> case go mid r of
          Compiled y rs g -> Compiled y (ls ++ rs) (positive f g)
      ThenN l r -> case go x l of
        Compiled mid ls f -> case go mid r of
          Compiled y rs g -> Compiled y (ls ++ rs) (negative f g)

-- Only after normalisation may two distinct linear slots receive the
-- same name. The arguments of each call remain in their original order.
fill :: [label] -> [H.Term Int] -> Maybe (Call (Name label))
fill labels [v] = H.send v [] >>= substitute (\i -> H.Use <$> H.lookupSlot slots i)
  where
    slots = map Operation labels ++ [X, Y]
fill _ _ = Nothing

-- Compare the two structural folds before forgetting the slot numbers.
-- readCommand then contracts eta-expansions at shifted ports.
observeOpen :: Compiled label x y -> Maybe (Shape label)
observeOpen (Compiled _ labels f) = do
  let result = direct f
  if Games.syntax f == Just result then fill labels result >>= readCommand else Nothing

-- The two slots have the same object. Exchanging them must matter
-- until both are filled by the same label.
repeated :: (Eq label) => label -> label -> Bool
repeated a b =
  let f = edge @A @(Dual A)
      term = positive f f
      flipped = term . (swap ** id)
      u = direct term
      v = direct flipped
  in u /= v
       && Games.syntax term == Just u
       && Games.syntax flipped == Just v
       && fill [a, b] u /= Nothing
       && fill [a, a] u /= Nothing
       && fill [a, a] u == fill [a, a] v
       && fill [a, b] u /= fill [a, b] v
       && fill [a, b] u == fill [b, a] v

-- A signature entry retains the original endpoints even when shifts
-- give two edges the same command type.
data SomeEdge s where
  SomeEdge :: (IsPN i, IsPN j) => Object i -> Edge s i j -> Object j -> SomeEdge s

positivePort :: Object (x :: Graph s) -> Object (P (Pos x) :: Graph s)
positivePort x@AtomP = x
positivePort x@Thunked{} = x
positivePort x@AtomN = Thunked x
positivePort x@Returned{} = Thunked x

negativePort :: Object (x :: Graph s) -> Object (N (Neg x) :: Graph s)
negativePort y@AtomN = y
negativePort y@Returned{} = y
negativePort y@AtomP = Returned y
negativePort y@Thunked{} = Returned y

sameObject :: Object i -> Object j -> Maybe (i :~: j)
sameObject (AtomP @a) (AtomP @b) = do
  Refl <- eqT @a @b
  pure Refl
sameObject (AtomN @a) (AtomN @b) = do
  Refl <- eqT @a @b
  pure Refl
sameObject (Returned a) (Returned b) = do
  Refl <- sameObject a b
  pure Refl
sameObject (Thunked a) (Thunked b) = do
  Refl <- sameObject a b
  pure Refl
sameObject _ _ = Nothing

-- Invert a labelled command at the given endpoints. A value with a
-- nontrivial body must end in a thunk, a stack must start at a return.
recover
  :: forall s label (x :: Graph s) y
   . (label -> Maybe (SomeEdge s)) -> Object x -> Object y -> Shape label -> Maybe (Term s x y)
recover resolve x y tree = do
  c <- command (positivePort x) (negativePort y) tree
  let start :: Term s x (P (Pos x))
      start = case x of
        AtomP -> Identity
        Thunked{} -> Identity
        AtomN -> Wrap
        Returned{} -> Wrap
      end :: Term s (N (Neg y)) y
      end = case y of
        AtomN -> Identity
        Returned{} -> Identity
        AtomP -> Force
        Thunked{} -> Force
  pure (ThenN (ThenP start c) end)
  where
    command :: Object (P p :: Graph s) -> Object (N n :: Graph s) -> Shape label -> Maybe (Term s (P p) (N n))
    command a (Returned b) (Input v) = (\f -> ThenP f Delay) <$> value a b v
    command (Thunked a) b (Output k) = ThenN Unwrap <$> stack a b k
    command a b (Node v label k) = do
      SomeEdge u e w <- resolve label
      f <- value a (positivePort u) v
      g <- stack (negativePort w) b k
      pure (ThenN (ThenP f (encode e)) g)
    command _ _ _ = Nothing

    value :: Object (P p :: Graph s) -> Object (P q :: Graph s) -> Maybe (Shape label) -> Maybe (Term s (P p) (P q))
    value a b Nothing = same a b
    value a (Thunked b) (Just t) = (\f -> ThenN f Wrap) <$> command a b t
    value _ _ _ = Nothing

    stack :: Object (N p :: Graph s) -> Object (N q :: Graph s) -> Maybe (Shape label) -> Maybe (Term s (N p) (N q))
    stack a b Nothing = same a b
    stack (Returned a) b (Just t) = ThenP Force <$> command a b t
    stack _ _ _ = Nothing

    same :: forall i j. (IsPN i) => Object i -> Object j -> Maybe (Term s i j)
    same a b = do
      Refl <- sameObject a b
      pure Identity

-- Operation order in a path is the inorder traversal of the command.
order :: Shape label -> [label]
order (Input v) = maybe [] order v
order (Output k) = maybe [] order k
order (Node v e k) = maybe [] order v ++ [e] ++ maybe [] order k

-- Input is a focused pairing at the translated boundary with the
-- operation slots followed by X and Y. Return the path and the order in
-- which it consumes the original slots. An identity order needs no exchange.
readPath
  :: forall s (x :: Graph s) (y :: Graph s)
   . Object x -> Object y -> [SomeEdge s] -> [H.Term Int] -> Maybe ([Int], Term s x y)
readPath x y es normal = do
  let indices = [0 .. length es - 1]
  tree <- fill indices normal >>= readCommand
  let perm = order tree
  if sort perm /= indices
    then Nothing
    else do
      path <- recover (H.lookupSlot es) x y tree
      pure (perm, path)

data Block where
  Block :: (Games.KnownShape ops) => Proxy (ops :: Syntax) -> Block

parameters :: [SomeEdge s] -> Block
parameters [] = Block (Proxy @Unit)
parameters (SomeEdge (x :: Object u) _ (y :: Object v) : es) =
  withPorts x $ withPorts y $ case parameters es of
    Block @ops _ -> Block (Proxy @(Dual (V (Pos u) ** KPort (Neg v)) ** ops))

-- Start with every structural arrow at this boundary, independently
-- of the source calculus. The round trip must preserve even occurrence
-- numbers, after undoing the permutation into path order.
imageChecks
  :: forall s label (x :: Graph s) (y :: Graph s)
   . (Eq label)
  => (forall a b. Edge s a b -> Object b)
  -> (forall a b. Op s a b -> label)
  -> Object x
  -> Object y
  -> [SomeEdge s]
  -> [Maybe [Int]]
imageChecks target label x y es =
  withPorts x $ withPorts y $ case parameters es of
    Block @ops _ -> map check (Games.arrows @(ops ** (V (Pos x) ** KPort (Neg y))) @(Dual Unit))
  where
    indices = [0 .. length es - 1]
    labels = [label (FromEdge e) | SomeEdge _ e _ <- es]
    check :: Free (a :: Syntax) (Dual Unit) -> Maybe [Int]
    check f = do
      let normal = direct f
      original <- fill indices normal
      (perm, path) <- readPath x y es normal
      case compileOpen target label x path of
        Compiled _ names g
          | traverse (H.lookupSlot labels) perm == Just names
          , fill perm (direct g) == Just original ->
              Just perm
        _ -> Nothing
