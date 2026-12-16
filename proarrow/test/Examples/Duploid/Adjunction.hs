{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Candidate free adjunction on a signature of heteromorphisms.
-- Keep the constructors private so transposing a universal arrow always
-- gives an identity. No associativity is assumed for duploid cuts.
module Examples.Duploid.Adjunction
  ( POS (..)
  , NEG (..)
  , Edge
  , Op (..)
  , Term (..)
  , compile
  , encode
  , reify
  , Command
  , generator
  , Shape (..)
  , observe
  , InterpretP
  , InterpretN
  , interpret
  ) where

import Data.Kind (Type)
import Proarrow.Adjunction (Adjunction)
import Proarrow.Category.Instance.Duploid
  ( DUPLOID (..)
  , Duploid (..)
  , IsPN (..)
  , Neg
  , Pos
  , SDuploidObj (..)
  , down
  , undown
  , unup
  , up
  , (•)
  , (◦)
  )
import Proarrow.Core (Any, CategoryOf (..), Profunctor (..), Promonad (..), dimapDefault, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (Eq, Maybe (..), Ord, Show)

type data POS (s :: Type) = BaseP Type | Thunk (NEG s)
type data NEG (s :: Type) = BaseN Type | Return (POS s)

-- Keep the original endpoints even when shifting identifies their images.
type D s = DUPLOID (Command s)
data family Edge s (x :: DUPLOID (Command s)) (y :: DUPLOID (Command s))
data Op s (a :: POS s) (b :: NEG s) where
  FromEdge :: (IsPN x, IsPN y) => Edge s x y -> Op s (Pos x) (Neg y)

data Value (a :: POS s) (b :: POS s) where
  VId :: Value a a
  Box :: Command s a b -> Value a (Thunk b)

data Context (a :: NEG s) (b :: NEG s) where
  KId :: Context b b
  Stack :: Command s a b -> Context (Return a) b

type Command :: forall (s :: Type) -> POS s -> NEG s -> Type
data Command s (a :: POS s) (b :: NEG s) where
  AtValue :: Value a x -> Command s a (Return x)
  AtContext :: Context y b -> Command s (Thunk y) b
  Call :: Value a x -> Op s x y -> Context y b -> Command s a b

generator :: (IsPN x, IsPN y) => Edge s x y -> Command s (Pos x) (Neg y)
generator op = Call VId (FromEdge op) KId

instance CategoryOf (POS s) where
  type (~>) = Value
  type Ob a = Any a
instance CategoryOf (NEG s) where
  type (~>) = Context
  type Ob a = Any a

instance Profunctor (Value :: POS s +-> POS s) where
  dimap = dimapDefault
instance Promonad (Value :: POS s +-> POS s) where
  id = VId
  VId . v = v
  w . VId = w
  Box c . v = index (lmap v c)

instance Profunctor (Context :: NEG s +-> NEG s) where
  dimap = dimapDefault
instance Promonad (Context :: NEG s +-> NEG s) where
  id = KId
  KId . k = k
  h . KId = h
  h . Stack c = coindex (rmap h c)

instance Representable (Command s) where
  type Command s % n = Thunk n
  index (AtContext KId) = VId
  index c = Box c
  repUniv = AtContext KId
  tabulate VId = repUniv
  tabulate (Box c) = c

instance Corepresentable (Command s) where
  type Command s %% p = Return p
  coindex (AtValue VId) = KId
  coindex c = Stack c
  corepUniv = AtValue VId
  cotabulate KId = corepUniv
  cotabulate (Stack c) = c

-- At a generator the actions are independent. At a universal arrow
-- the opposite action consumes a transpose and continues on its body.
instance Profunctor (Command s) where
  lmap VId c = c
  lmap v (Call w f k) = Call (w . v) f k
  lmap v (AtValue w) = AtValue (w . v)
  lmap (Box c) (AtContext k) = rmap k c
  rmap KId c = c
  rmap k (Call v f h) = Call v f (k . h)
  rmap k (AtContext h) = AtContext (k . h)
  rmap (Stack c) (AtValue v) = lmap v c

-- A first-order observation for comparing terms in a fixed test
-- signature. The caller supplies distinct labels for its generators.
data Shape label
  = Input (Maybe (Shape label))
  | Output (Maybe (Shape label))
  | Node (Maybe (Shape label)) label (Maybe (Shape label))
  deriving (Eq, Ord, Show)

observe :: forall s label a b. (forall x y. Op s x y -> label) -> Command s a b -> Shape label
observe name = go
  where
    go :: Command s i j -> Shape label
    go (AtValue v) = Input (value v)
    go (AtContext k) = Output (context k)
    go (Call v op k) = Node (value v) (name op) (context k)
    value :: Value (i :: POS s) j -> Maybe (Shape label)
    value VId = Nothing
    value (Box c) = Just (go c)
    context :: Context (i :: NEG s) j -> Maybe (Shape label)
    context KId = Nothing
    context (Stack c) = Just (go c)

-- Interpret the atomic types as themselves in an adjunction on Hask.
type family InterpretP (p :: Type +-> Type) (a :: POS s) :: Type where
  InterpretP p (BaseP a) = a
  InterpretP p (Thunk n) = p % InterpretN p n

type family InterpretN (p :: Type +-> Type) (b :: NEG s) :: Type where
  InterpretN p (BaseN b) = b
  InterpretN p (Return a) = p %% InterpretP p a

interpret
  :: forall (p :: Type +-> Type) s a b
   . (Adjunction p)
  => (forall x y. Op s x y -> p (InterpretP p x) (InterpretN p y))
  -> Command s a b
  -> p (InterpretP p a) (InterpretN p b)
interpret op = go
  where
    go :: Command s i j -> p (InterpretP p i) (InterpretN p j)
    go (Call v f k) = dimap (value v) (context k) (op f)
    go (AtValue v) = lmap (value v) (corepUniv @p)
    go (AtContext k) = rmap (context k) (repUniv @p)
    value :: Value (i :: POS s) j -> InterpretP p i -> InterpretP p j
    value VId = id
    value (Box c) = index (go c)
    context :: Context (i :: NEG s) j -> InterpretN p i -> InterpretN p j
    context KId = id
    context (Stack c) = coindex (go c)

-- Raw syntax has no conversion between bracketings. The polarity of
-- the shared endpoint selects the cut rule.
data Term s (x :: D s) (y :: D s) where
  Identity :: (IsPN a) => Term s a a
  Generator :: (IsPN a, IsPN b) => Edge s a b -> Term s a b
  ThenP :: Term s a (P p) -> Term s (P p) b -> Term s a b
  ThenN :: Term s a (N n) -> Term s (N n) b -> Term s a b
  Delay :: Term s (P p) (N (Return p))
  Force :: Term s (N (Return p)) (P p)
  Wrap :: Term s (N n) (P (Thunk n))
  Unwrap :: Term s (P (Thunk n)) (N n)

compile :: Term s x y -> Duploid x y
compile Identity = id
compile (Generator e) = Duploid (generator e)
compile (ThenP f g) = compile g • compile f
compile (ThenN f g) = compile g ◦ compile f
compile Delay = up
compile Force = unup
compile Wrap = down
compile Unwrap = undown

-- Convert an edge to a positive-to-negative command. The cases
-- insert only the shifts demanded by the original endpoints.
encode :: forall s x y. (IsPN x, IsPN y) => Edge s x y -> Term s (P (Pos x)) (N (Neg y))
encode e = case (pn @x, pn @y) of
  (SP, SN) -> Generator e
  (SP, SP) -> ThenP (Generator e) Delay
  (SN, SN) -> ThenN Unwrap (Generator e)
  (SN, SP) -> ThenP (ThenN Unwrap (Generator e)) Delay

reify :: forall {s} (x :: D s) y. Duploid x y -> Term s x y
reify (Duploid c) = case (pn @x, pn @y) of
  (SP, SN) -> command c
  (SP, SP) -> ThenN (command c) Force
  (SN, SN) -> ThenP Wrap (command c)
  (SN, SP) -> ThenN (ThenP Wrap (command c)) Force
  where
    command :: Command s p n -> Term s (P p) (N n)
    command (AtValue v) = ThenP (value v) Delay
    command (AtContext k) = ThenN Unwrap (context k)
    command (Call v (FromEdge e) k) = ThenN (ThenP (value v) (encode e)) (context k)
    value :: Value (p :: POS s) q -> Term s (P p) (P q)
    value VId = Identity
    value (Box t) = ThenN (command t) Wrap
    context :: Context (m :: NEG s) n -> Term s (N m) (N n)
    context KId = Identity
    context (Stack t) = ThenP Force (command t)
