{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RebindableSyntax #-}
{-# LANGUAGE RecursiveDo #-}

-- | Examples of "Proarrow.Tools.Sequent". They are compiled at @k = 'Data.Kind.Type'@, where the result
-- can be run.
module Proarrow.Tools.Sequent.Examples
  ( swapT
  , applyT
  , curryT
  , rotT
  , traceT
  , loopT
  , coLoopT
  , loopCC
  , snakeT
  , combineDualT
  , distT
  , swapEitherT
  , bothWaysT
  , dniT
  , dneT
  , bindT
  , contraT
  , parSwapT
  , weakDistT
  , matMulT
  , traceIdxT
  , hadamardT
  , snakeDualT

    -- * Call-by-push-value
  , Bit
  , Choose
  , BitState
  , twice
  , flipBit
  , both
  , delayed
  , alternatives

    -- * Open ports
  , through
  , checkout
  , foldShared
  , foldOrdered
  ) where

import Data.Kind (Type)
import Proarrow.Adjunction (PositiveBind)
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal, Tensor)
import Proarrow.Category.Monoidal.Closed (RightClosed (..))
import Proarrow.Category.Monoidal.Closed qualified as Closed
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Par)
import Proarrow.Category.Monoidal.Distributive (Distributive (..))
import Proarrow.Category.Monoidal.Hypergraph (Frobenius)
import Proarrow.Category.Monoidal.IsoMix (IsoMix)
import Proarrow.Category.Monoidal.Rev (RightTensor)
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Category.Monoidal.Strength (Costrong, TracedMonoidal)
import Proarrow.Colimit.BinaryCoproduct (HasBinaryCoproducts (..))
import Proarrow.Core (CategoryOf (..), Hom, type (+->))
import Proarrow.Limit.BinaryProduct (HasBinaryProducts (..))
import Proarrow.Monoid (CommutativeMonoid)
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Representable (Rep (..))
import Prelude qualified as P

import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Tools.Sequent
import Proarrow.Tools.Sequent qualified as Sqt

-- | Swap a tensor.
--
-- >>> import Prelude (Bool (..))
-- >>> swapT @Bool @Bool (True, False)
-- (False,True)
swapT :: forall {k} (a :: k) b. (SymMonoidal k, Ob a, Ob b) => a ** b ~> b ** a
swapT = runSqt @(F a :** F b) \(a, b) -> (b, a)

-- | Apply a function to an argument, both in a tensor.
--
-- >>> import Prelude (Bool (..), not)
-- >>> applyT @Bool @Bool (not, True)
-- False
applyT :: forall {k} (a :: k) b. (RightClosed k, Ob a, Ob b) => (a ~~> b) ** a ~> b
applyT = runSqt @((F a :-> F b) :** F a) (P.uncurry (!))

-- | Curry the tensor.
--
-- >>> import Prelude (Bool (..))
-- >>> curryT @Bool @Bool True False
-- (True,False)
curryT :: forall {k} (a :: k) b. (RightClosed k, Ob a, Ob b) => a ~> b ~~> a ** b
curryT = runSqt @(F a) @(F b :-> F a :** F b) \x -> lam (x,)

-- | Rotate a triple, with a triple pattern.
--
-- >>> import Prelude (Bool (..), Int)
-- >>> rotT @Int @Bool @Int ((1, True), 2)
-- ((True,2),1)
rotT :: forall {k} (a :: k) b c. (SymMonoidal k, Ob a, Ob b, Ob c) => a ** b ** c ~> b ** c ** a
rotT = runSqt @(F a :** F b :** F c) \((a, b), c) -> (b, c, a)

-- | Trace out @u@ with a @rec@ block. In 'Data.Kind.Type' the trace is a lazy fixed point.
--
-- >>> import Prelude (Int, take)
-- >>> traceT @Int @[Int] @[Int] (\(a, u) -> (take 3 u, a : u)) 1
-- [1,1,1]
traceT :: forall {k} (a :: k) b u. (TracedMonoidal k, Ob a, Ob b, Ob u) => (a ** u ~> b ** u) -> a ~> b
traceT h = runSqt @(F a) @(F b) \a -> Sqt.do
  rec (b, u) <- liftExpr @(F b :** F u) h (a, u)
  b

-- | Trace out @u@ with 'loop'.
--
-- >>> import Prelude (Int, take)
-- >>> loopT @Int @[Int] @[Int] (\(a, u) -> (take 3 u, a : u)) 1
-- [1,1,1]
loopT
  :: forall {k} (a :: k) b u. (Monoidal k, Costrong RightTensor (Hom k), Ob a, Ob b, Ob u) => (a ** u ~> b ** u) -> a ~> b
loopT h = runSqt @(F a) @(F b) \a -> loop @(F u) @(F b) \u -> h -< (a, u)

-- | Feed back the left output with 'coLoop'. Like 'loopT', this needs no swap.
--
-- >>> import Prelude (Int, take)
-- >>> coLoopT @Int @[Int] @[Int] (\(u, a) -> (a : u, take 3 u)) 1
-- [1,1,1]
coLoopT
  :: forall {k} (a :: k) b u. (Monoidal k, Costrong Tensor (Hom k), Ob a, Ob b, Ob u) => (u ** a ~> u ** b) -> a ~> b
coLoopT h = unId P.$ runCoexpr @Id @(Dn (G a)) @(G b) (\b -> coLoop @(G u) @(G a) \u -> (u, b) >- h)

-- | A trace from the duality alone, so for any compact closed category: feed @u@ in along one
-- end of a new pair and join its new value with the other end.
loopCC :: forall {k} (a :: k) b u. (CompactClosed k, Ob a, Ob b, Ob u) => (a ** u ~> b ** u) -> a ~> b
loopCC h = toPole1 \a -> Sqt.do
  (u, u') <- create
  (b, v) <- liftExpr @(F b :** F u) h (a, u)
  annihilate u' v
  b

-- | A snake: create a pair, join its dual with the input, and continue with the other end. By the
-- zigzag law it is the identity. The input is older than the pair, so it sits to the left of it,
-- and the join needs a swap.
snakeT :: forall {k} (a :: k). (CompactClosed k, Ob a) => a ~> a
snakeT = toPole @(F a) \x -> Sqt.do
  (a, a') <- create
  annihilate a' x
  a

-- | Combine two consumers by giving each its input. In a compact
-- closed category this is the inverse of 'distribDual'.
combineDualT :: forall {k} (a :: k) b. (IsoMix k, Ob a, Ob b) => Dual a ** Dual b ~> Dual (a ** b)
combineDualT = toPole @(Receiver (F a) :** Receiver (F b)) @(Receiver (F a :** F b)) \(da, db) ->
  thunk
    ( cont \(a, b) -> Sqt.do
        send da a
        send db b
    )

-- | The tensor distributes over the coproduct: the shared @a@ goes to whichever branch is taken.
--
-- >>> import Prelude (Bool (..), Char, Either (..), Int)
-- >>> distT @Int @Bool @Char (1, Left True)
-- Left (1,True)
distT
  :: forall {k} (a :: k) b c. (Distributive k, Ob a, Ob b, Ob c) => a ** (b || c) ~> (a ** b) || (a ** c)
distT = runSqt @(F a :** (F b :|| F c)) \(a, bc) ->
  if bc
    then \b -> inl (a ** b)
    else \c -> inr (a ** c)

-- | Swap a coproduct, with nothing to share.
--
-- >>> import Prelude (Bool (..), Either (..), Int)
-- >>> swapEitherT @Int @Bool (Left 1)
-- Right 1
swapEitherT :: forall {k} (a :: k) b. (Distributive k, Ob a, Ob b) => a || b ~> b || a
swapEitherT = runSqt @(F a :|| F b) \x -> caseOf x (\a -> inr a) (\b -> inl b)

-- | A pair both as it is and swapped: the second alternative takes the pair apart.
--
-- >>> import Prelude (Bool (..), Int)
-- >>> bothWaysT @Int @Bool (1, True)
-- ((1,True),(True,1))
bothWaysT
  :: forall {k} (a :: k) b. (SymMonoidal k, HasBinaryProducts k, Ob a, Ob b) => a ** b ~> (a ** b) && (b ** a)
bothWaysT = runSqt @(F a :** F b) \(x, y) -> (x ** y) `with` (y ** x)

-- | Double negation introduction. 'give' hands the input to its consumer.
dniT :: forall {k} (a :: k). (Dialogue k, Ob a) => a ~> Dual (Dual a)
dniT = toPole @(F a) \x -> thunk (give x)

-- | Double negation elimination, the classical direction: a computation is its value. Binding its
-- consumer with 'cont' and cutting would only give the computation back.
dneT :: forall {k} (a :: k). (StarAutonomous k, Ob a) => Dual (Dual a) ~> a
dneT = toPole @(Thunk (F a)) \nn -> classical (force nn)

-- | Sequencing: run the input computation, and continue with @f@ on its value. In a category with
-- @'Dual' a = a ~~> r@ this is the bind of the continuation monad.
bindT :: forall {k} (a :: k) b. (Dialogue k, Ob a, Ob b) => (a ~> Dual (Dual b)) -> Dual (Dual a) ~> Dual (Dual b)
bindT f = toPole @(Thunk (F a)) \m -> thunk Sqt.do
  x <- force m
  force (liftExpr @(Thunk (F b)) f x)

-- | Contraposition: a consumer of @b@ consumes @a@ through @f@.
contraT :: forall {k} (a :: k) b. (Dialogue k, Ob a, Ob b) => (a ~> b) -> Dual b ~> Dual a
contraT f = toPole \nb ->
  thunk (cont @(F a) \x -> send nb (f -< x))

-- A stored consumer accepts a value when forced. A consumer of a pair
-- of consumers represents a par.
type Outputs a b = Receiver (Receiver a :** Receiver b)

send
  :: forall {sc} {k} (a :: DialogueForm k P) d g h t e d'
   . (Dialogue k, Merge g h, KnownObj a, ToExpr t sc e h a)
  => Expr sc d g (Receiver a) -> t -> Expr sc d' (Union g h) (I :: DialogueForm k N)
send k x = cut @a @d @g @h @t @e (force k) x

-- | Par is symmetric: bind both outputs and hand them to the input the other way round. This is
-- 'Proarrow.Category.Monoidal.Dialogue.parSwap'.
parSwapT :: forall {k} (a :: k) b. (Dialogue k, Ob a, Ob b) => Par a b ~> Par b a
parSwapT = toPole @(Dn (Up (F a) :** Up (F b))) @(Dn (Up (F b) :** Up (F a))) \p ->
  thunk (mu \(kb, ka) -> (ka, kb) <| force p)

-- | Linear (weak) distributivity, @a ⊗ (b ⅋ c) ⊸ (a ⊗ b) ⅋ c@: the @b@ the input emits is paired
-- with @a@ and sent to the first output, and its @c@ goes to the second. This is
-- 'Proarrow.Category.Monoidal.Dialogue.weakDistL'.
weakDistT
  :: forall {k} (a :: k) b c
   . (Dialogue k, Ob a, Ob b, Ob c)
  => a ** Par b c ~> Par (a ** b) c
weakDistT = toPole @(F a :** Outputs (F b) (F c)) @(Outputs (F a :** F b) (F c)) \(a, bc) ->
  thunk
    ( cont \(kab, kc) -> Sqt.do
        kb <- thunk (cont \b -> send kab (a, b))
        send bc (kb, kc)
    )

-- | Composition in index notation, as matrix multiplication: the entry at @i@ and @k@ is the sum over
-- @j@ of the entries of @f@ and @g@. It is @g . f@.
matMulT :: forall {k} (a :: k) b c. (Frobenius b, Frobenius c, Ob a) => (a ~> b) -> (b ~> c) -> a ~> c
matMulT f g = runSqt1 \i -> sumOver @(F c) \k -> sumOver @(F b) \j ->
  delta (liftExpr f i) j *^ delta (liftExpr g j) k *^ k

-- | The trace in index notation: the sum of the diagonal entries.
traceIdxT :: forall {k} (a :: k). (Frobenius a) => (a ~> a) -> Unit ~> (Unit :: k)
traceIdxT f = runSqt @I @I \() -> sumOver @(F a) \i -> delta (liftExpr f i) i

-- | The entrywise product of two morphisms: two boxes that produce the same index.
hadamardT :: forall {k} (a :: k) b. (Frobenius a, Frobenius b) => (a ~> b) -> (a ~> b) -> a ~> b
hadamardT f g = runSqt1 \i -> sumOver @(F b) \j ->
  delta (liftExpr f i) j *^ delta (liftExpr g i) j *^ j

-- | The snake on the dual: join the input with the first end of a new pair, and continue with the
-- second. Here the wires meet in the order they come, so no swap is needed.
snakeDualT :: forall {k} (a :: k). (CompactClosed k, Ob a) => Dual a ~> Dual a
snakeDualT = toPole @(Receiver (F a)) \x -> Sqt.do
  (a, a') <- create
  annihilate x a
  a'

-- | A Boolean value in the input category.
type Bit = F P.Bool

-- | A closed computation returning a bit at binding depth @d@.
type Choose p sc d = Monadic @p sc d '[] Bit

-- | Run the same operation twice, carrying the first result across the
-- second bind. The interpretation determines how often the body runs.
-- 'runExpr' compiles the program to an arrow from @()@. For a representable
-- interpretation, apply @index@ to that arrow and supply the unit input.
--
-- >>> import Proarrow.Profunctor.Representable (index)
-- >>> index (twice flipBit) () P.False
-- (False,(False,True))
-- >>> index (twice both) () (: [])
-- [(False,False),(False,True),(True,False),(True,True)]
twice
  :: forall {c} (p :: c +-> Type)
   . (PositiveBind p) => (forall sc d. Choose p sc d) -> p () (C @p (Up (Bit :** Bit)))
twice choose = runExpr @p @I \() -> Sqt.do
  x <- choose
  y <- choose
  (x, y)

-- | Boolean state. A computation receives the state alongside its input.
type BitState = Costar ((,) P.Bool)

-- | Return the old bit and flip the state.
flipBit :: Choose BitState sc d
flipBit = operation (Costar \(s, ()) -> (P.not s, s))

-- | Explore both answers by calling the continuation once for each bit.
both :: Choose (Rep (Closed.Not [(P.Bool, P.Bool)])) sc d
both = operation (Rep \() k -> k P.False P.++ k P.True)

-- | Store a flip in a tuple. Matching the tuple leaves the flip suspended
-- until 'force', so the intervening flip gets the second turn.
--
-- >>> import Proarrow.Profunctor.Representable (index)
-- >>> index delayed () P.False
-- (True,((False,True),False))
delayed :: BitState () (C @BitState (Up ((Bit :** Bit) :** Bit)))
delayed = runExpr @BitState @I \() -> Sqt.do
  x <- flipBit
  (first, later, ()) <- (x, thunk flipBit, ())
  y <- flipBit
  z <- force later
  (first, y, z)

-- | Offer a choice of two results after one bind. A negative product
-- gives the caller both results in state and a choice of exits in CPS.
--
-- >>> import Proarrow.Profunctor.Representable (index)
-- >>> index (alternatives flipBit) () P.False
-- ((True,Left False),(True,Right False))
alternatives
  :: forall {c} (p :: c +-> Type)
   . (PositiveBind p, HasBinaryProducts c)
  => (forall sc. Choose p sc 0) -> p () (C @p (Up (Bit :|| Bit) :&& Up (Bit :|| Bit)))
alternatives choose = runExpr @p @I @(Up (Bit :|| Bit) :&& Up (Bit :|| Bit)) \() -> Sqt.do
  x <- choose
  with (give (inl x)) (give (inr x))

-- | Keep one output and capture one input across the two cuts.
through :: (P.Bool, P.Bool) -> (P.Bool, P.Bool)
through = Sqt.runExpr @(->) @(Bit :** Bit) @(Up Bit :** G P.Bool) \(x, z) ->
  mu @(Up Bit :** G P.Bool) \(kept, done) -> Sqt.do
    a <- Sqt.produce \next ->
      (kept, next) <| Sqt.liftExpr @(Up Bit :** Up Bit) (\b -> (b, P.not b)) x
    k <- Sqt.consume \q ->
      done <| Sqt.liftExpr @(G P.Bool) (\(b, c) -> b P.&& P.not c) (q, z)
    Sqt.give a |> k

-- | Send each receipt to its own destination and both payments to the same till.
-- The two uses of @till@ require a commutative monoid on amounts.
checkout :: forall r m. (CommutativeMonoid m) => (r, m) -> (r, m) -> ((r, r), m)
checkout a b =
  runCoexpr @(->) @((G r :** G m) :** (G r :** G m)) @((G r :** G r) :** G m)
    (\((first, second), till) -> ((first, till), (second, till)))
    (a, b)

-- | Allocate one covariable for the entire recursion.
foldShared :: forall m. (CommutativeMonoid m) => [m] -> m
foldShared xs = Sqt.runClosed @(->) @(Up (F m)) (mu (go xs)) ()
  where
    go
      :: [m]
      -> Sqt.Coexpr @(->) sc d (Local 0 (Up (F m))) (Up (F m))
      -> Sequent (->) sc d ('[] :: Context (->)) (Local 0 (Up (F m)))
    go [] k = Sqt.empty @(Up (F m)) k <| Sqt.operation P.id
    go (y : ys) k = (k <| Sqt.give (P.const y)) Sqt.** go ys k

-- | Explicit multiplication uses k once and fixes the order of the inputs.
foldOrdered :: forall m. (P.Monoid m) => [m] -> m
foldOrdered xs = Sqt.runCoexpr @(->) @I @(G m) (go xs) ()
  where
    go :: [m] -> Sqt.Coexpr @(->) sc d (Local 0 (G m)) (G m) -> Sqt.Coexpr @(->) sc d (Local 0 (G m)) (I :: Form (->) N)
    go [] k = Sqt.empty k
    go (y : ys) k = go ys (Sqt.liftCoexpr @(G m) (y,) (Sqt.append k))
