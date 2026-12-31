{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.Sequent": term assembly, lifting and shifts. It
-- exports everything, also what the public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Term where

import Data.Kind (Constraint, Type)
import Data.Type.Equality (type (~~))
import GHC.TypeNats (Nat)
import Proarrow.Category.Monoidal (Premonoidal (..))
import Proarrow.Core (CategoryOf (..), Ob', Profunctor (..), Promonad (..), lmap, obj, rmap)
import Proarrow.Monoid (Comonoid (..), Monoid (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (type (~))

import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax

infixl 7 **

-- | Assemble a tuple using the tensor of its leaves. The side selects
-- the unit for @()@ and the direction of a constant arrow. On the value
-- side use @Unit ~> b@, and on the stack side use @a ~> Unit@.
type Assemble
  :: forall {c} {v} {u}. forall (p :: Model c v) -> SIDE p u -> Type -> Nat -> Type -> Type -> Constraint
class Assemble p side sc d t r | p side sc d t -> r, r -> p sc d where
  assemble :: t -> r

-- | Build a term in the interpretation determined by its context and formula.
type ToExpr :: forall {v} {c} (p :: Model c v) {s}. Type -> Type -> Nat -> Context p -> Form p s -> Constraint
type ToExpr @p t sc d g a = Assemble p P sc d t (Expr @p sc d g a)

-- | Assemble a coexpression with the given output context and focus.
type ToCoexpr :: forall {v} {c} (p :: Model c v) {s}. Type -> Type -> Nat -> CoContext p -> Form p s -> Constraint
type ToCoexpr @p t sc d delta b = Assemble p N sc d t (Coexpr @p sc d delta b)

instance
  (sc ~ sc2, q ~~ p, e ~ d, r ~ Judgement q sc e h l)
  => Assemble p side sc d (Judgement q sc2 e (h :: Interface q i) (l :: Interface q j)) r
  where
  assemble x = x

-- A value has its context on the input side, a stack on the output side.
-- Constants have an empty context and variables a singleton.
type TermPort :: SIDE p u -> Ports p s -> Form p s -> Interface p s
type family TermPort end g a where
  TermPort s (g :: Ports p s) a = Open g
  TermPort end g a = Single a

-- A known tuple selects its own instance. For a constant at abstract k,
-- Hom k may still unify with a tuple constructor. Allow the constant
-- instance to proceed without waiting for k to become concrete.
instance
  {-# INCOHERENT #-}
  ( IsArrow (Arrow p side side)
  , q x y ~ hom a b
  , hom ~ Native (Arrow p side side)
  , g ~ TermPort P ('[] :: Ports p side) (Atom a)
  , delta ~ TermPort N ('[] :: Ports p side) (Atom b)
  , a ~ ObjectOf g
  , b ~ ObjectOf delta
  , r ~ Judgement p sc d g delta
  )
  => Assemble (p :: Model c v) side sc d (q x y) r
  where
  assemble x = Sequent x

instance (Premonoidal v, r ~ Expr @p sc d '[] (I :: Form p P)) => Assemble (p :: Model c v) P sc d () r where
  assemble () = Sequent id

instance (Premonoidal c, r ~ Coexpr @p sc d '[] (I :: Form p N)) => Assemble (p :: Model c v) N sc d () r where
  assemble () = Sequent id

-- The open context determines the assembly side. Unlike 'TermPort', this
-- also covers commands whose context and focus have different polarities.
-- Two open contexts leave the choice undecided.
type family AssemblySide (side :: SIDE p u) (t :: Type) :: Constraint where
  AssemblySide side (Judgement q sc d (Open (g :: Ports q i)) (Single a)) = (side ~~ i)
  AssemblySide side (Judgement q sc d (Single a) (Open (delta :: Ports q s))) = (side ~~ s)
  AssemblySide side t = ()

-- Check each component before combining them. In (x, ()) the unit needs
-- the side of x before we can infer the interfaces of the pair.
instance
  ( AssemblySide side (Judgement p sc d g a)
  , AssemblySide side (Judgement p sc d h b)
  , Assemble p side sc d x (Judgement p sc d (g :: Interface p i) (a :: Interface p s))
  , Assemble p side sc d y (Judgement p sc d h b)
  , Inputs g h gh
  , Outputs a b ab
  , PairTerms p i s
  , r ~ Judgement p sc d gh ab
  )
  => Assemble p side sc d (x, y) r
  where
  {-# INLINE assemble #-}
  assemble (x, y) = assemble @p @side @sc @d x ** assemble @p @side @sc @d y

instance (Assemble p side sc d ((x, y), z) r) => Assemble p side sc d (x, y, z) r where
  {-# INLINE assemble #-}
  assemble (x, y, z) = assemble @p @side @sc @d ((x, y), z)

instance (Assemble p side sc d ((w, x, y), z) r) => Assemble p side sc d (w, x, y, z) r where
  {-# INLINE assemble #-}
  assemble (w, x, y, z) = assemble @p @side @sc @d ((w, x, y), z)

instance (Assemble p side sc d ((v, w, x, y), z) r) => Assemble p side sc d (v, w, x, y, z) r where
  {-# INLINE assemble #-}
  assemble (v, w, x, y, z) = assemble @p @side @sc @d ((v, w, x, y), z)

instance (Assemble p side sc d ((u, v, w, x, y), z) r) => Assemble p side sc d (u, v, w, x, y, z) r where
  {-# INLINE assemble #-}
  assemble (u, v, w, x, y, z) = assemble @p @side @sc @d ((u, v, w, x, y), z)

infixl 1 |>
infixr 1 <|

-- Both notations accept tuples of terms at the source and tuples of
-- stacks at the target. The two sides share one focused formula.
type Connect
  :: forall p -> Type -> Nat -> Type -> Type -> Context p -> CoContext p -> forall {s}. Form p s -> Constraint
type Connect p sc depth f k g d (a :: Form p s) =
  ( Profunctor p
  , ToExpr @p f sc depth g a
  , ToCoexpr @p k sc depth d a
  )

-- | Compose at a single formula, from left to right.
{-# INLINE (|>) #-}
(|>)
  :: forall {sc} p f k depth g d {s} a. (Connect p sc depth f k g d (a :: Form p s)) => f -> k -> Sequent p sc depth g d
f |> k = plug (assemble @p @P @sc @depth f) (assemble @p @N @sc @depth k)

-- | Compose at a single formula, in the order of categorical composition.
{-# INLINE (<|) #-}
(<|) :: (Connect p sc depth f k g d (a :: Form p s)) => k -> f -> Sequent p sc depth g d
k <| f = f |> k

-- | Copy a term whose type is a comonoid: @(x1, x2) <- dup x@. Using a variable twice copies it too,
-- but needs a 'Proarrow.Monoid.CocommutativeComonoid'; 'dup' needs only a 'Comonoid', and its two copies come out
-- in the order of 'comult'.
{-# INLINE dup #-}
dup
  :: forall {sc} {v} {c} {p :: Model c v} (a :: Form p P) d g
   . (Comonoid (V a)) => Expr sc d g a -> Expr sc d g (a :** a)
dup (Sequent f) = Sequent (rmap comult f)

-- | Discard a value explicitly.
{-# INLINE drop #-}
drop
  :: forall {sc} {v} {c} {p :: Model c v} (a :: Form p P) d g
   . (Comonoid (V a)) => Expr sc d g a -> Expr sc d g (I :: Form p P)
drop (Sequent f) = Sequent (rmap counit f)

-- | Feed two results to a stack in order, using the monoid multiplication.
-- Sharing a stack implicitly requires a commutative monoid.
{-# INLINE append #-}
append
  :: forall {sc} {v} {c} {p :: Model c v} (b :: Form p N) d delta
   . (Monoid (C b)) => Coexpr sc d delta b -> Coexpr sc d delta (b :** b)
append (Sequent k) = Sequent (lmap mappend k)

-- | Feed the monoid unit to a stack. The destination stays in scope.
{-# INLINE empty #-}
empty
  :: forall {sc} {v} {c} {p :: Model c v} (b :: Form p N) d delta
   . (Monoid (C b)) => Coexpr sc d delta b -> Coexpr sc d delta (I :: Form p N)
empty (Sequent k) = Sequent (lmap mempty k)

-- | Apply a morphism between formulas. The input and result polarities
-- select a value morphism, a profunctor arrow or a computation morphism.
{-# INLINE liftExpr #-}
liftExpr
  :: forall {sc} {v} {c} {p :: Model c v} {s} {i} (b :: Form p s) (a :: Form p i) t d g e
   . (Profunctor p, IsArrow (Arrow p i s), ToExpr t sc e g a)
  => Native (Arrow p i s) (Interp a) (Interp b) -> t -> Expr sc d g b
liftExpr f t = case assemble @p @P @sc @e t of
  Judged x -> Judged (compose x (inject f))

-- | Precompose a coexpression with a morphism. Specify the new input
-- formula first, just as 'liftExpr' takes the new output formula first.
{-# INLINE liftCoexpr #-}
liftCoexpr
  :: forall {sc} {v} {c} {p :: Model c v} {i} {j} (a :: Form p i) (b :: Form p j) t d delta e
   . (Profunctor p, IsArrow (Arrow p i j), ToCoexpr @p t sc e delta b)
  => Native (Arrow p i j) (Interp a) (Interp b) -> t -> Coexpr sc d delta a
liftCoexpr f t = case assemble @p @N @sc @e t of
  Judged k -> Judged (compose (inject f) k)

-- | Pair two expressions of the same polarity by merging their input contexts.
type TensorTerms
  :: forall {v} {c} (p :: Model c v) {s}. Context p -> Context p -> Form p s -> Form p s -> Constraint
type TensorTerms @p g h (a :: Form p s) b =
  ( Merge g h
  , PairTerms p P s
  )

class Inputs (x :: Interface p i) (y :: Interface p i) (z :: Interface p i) | x y -> z where
  pairInputs :: (Ob' (ObjectOf x ** ObjectOf y)) => ObjectOf z ~> (ObjectOf x ** ObjectOf y)
instance (Merge g h, gh ~ Union g h) => Inputs (Open (g :: Context p)) (Open h) (Open gh) where
  pairInputs = merge @p @g @h
instance Inputs (Single a) (Single b) (Single (a :** b)) where
  pairInputs = obj

class Outputs (x :: Interface p s) (y :: Interface p s) (z :: Interface p s) | x y -> z where
  pairOutputs :: (Ob' (ObjectOf x ** ObjectOf y)) => (ObjectOf x ** ObjectOf y) ~> ObjectOf z
instance (Unmerge g h, gh ~ Union g h) => Outputs (Open (g :: CoContext p)) (Open h) (Open gh) where
  pairOutputs = unmerge @p @g @h
instance Outputs (Single a) (Single b) (Single (a :** b)) where
  pairOutputs = obj

-- | Pair expressions, coexpressions or open commands. Open ports are merged
-- by name and single foci are tensored in argument order.
{-# INLINE (**) #-}
(**)
  :: forall {sc} p {i} {s} d (x :: Interface p i) y z (a :: Interface p s) b c
   . (Inputs x y z, Outputs a b c, PairTerms p i s)
  => Judgement p sc d x a -> Judgement p sc d y b -> Judgement p sc d z c
(**) = zipJudgement \u v ->
  let w = pairTerms u v
  in dimap (pairInputs @p @i @x @y @z) (pairOutputs @p @s @a @b @c) w \\ w

-- | The tensor unit in the value category.
unitV :: forall {sc} {v} {c} (p :: Model c v) d. (Premonoidal v) => Expr sc d '[] (I :: Form p P)
unitV = Sequent id

-- | The unit, which uses no variables.
{-# INLINE unit #-}
unit :: forall {sc} {k} d. (Premonoidal k) => Expr sc d '[] (I :: POS k)
unit = unitV

-- | The same morphism at another type expression for the same object, and at any depth: between
-- @'F' (a '**' b)@ and @'F' a ':**' 'F' b@, say, so that a pattern can take it apart, or between a
-- type and its 'Dn'. The polarity may change, the morphism does not.
{-# INLINE recast #-}
recast :: forall {sc} {k} (a :: POS k) b d d' g. (V a ~ V b) => Expr sc d g a -> Expr sc d' g b
recast = reindexTerm

type DepthOf :: Type -> Nat
type family DepthOf t where
  DepthOf (Judgement p sc d g delta) = d

-- | The empty command. The surrounding type fixes the ports to leave unused.
-- Discard each input with its comonoid and fill each output with its monoid unit.
skip
  :: forall {sc} {p} {d} (g :: Context p) (delta :: CoContext p)
   . (PairTerms p P N, Thin g '[], Thin delta '[]) => Sequent p sc d g delta
skip = Judged (dimap (thin @p @g @'[]) (thin @p @delta @'[]) unitTerm)

-- | Introduce a primitive computation with no free variables.
operation :: p Unit (C b) -> Expr @p sc d '[] b
operation = Sequent

-- | Introduce a primitive consumer with no free destinations.
cooperation :: p (V a) Unit -> Coexpr @p sc d '[] a
cooperation = Sequent

-- | Return a value or tuple as a computation. As with 'liftExpr', captured
-- values may be used at a deeper binding site.
{-# INLINE give #-}
give :: forall {sc} p a d g t e. (Corepresentable p, ToExpr t sc e g a) => t -> Expr @p sc d g (Up a)
give t = case assemble @p @P @sc @e t of
  Sequent x -> Sequent (lmap x corepUniv \\ x)

-- | Resume a suspended computation and pass its result to a stack
-- or tuple of stacks. Like 'give', this can be used at any depth.
{-# INLINE receive #-}
receive
  :: forall {sc} p b d delta t e
   . (Representable p, ToCoexpr @p t sc e delta b)
  => t -> Coexpr @p sc d delta (Dn b)
receive t = case assemble @p @N @sc @e t of
  Sequent x -> Sequent (rmap x repUniv \\ x)

-- | Apply a computation arrow to the return of a value. Its input is
-- shifted by the model, so the supplied arrow lives in the stack category.
liftUp
  :: forall {sc} {c} {v} {p :: Model c v} (b :: Form p N) (a :: Form p P) t d g e
   . (Corepresentable p, ToExpr t sc e g a)
  => (C (Up a) ~> C b) -> t -> Expr sc d g b
liftUp f t = case assemble @p @P @sc @e t of
  Sequent x -> Sequent (lmap x (cotabulate f) \\ x)

-- | Precompose a stack with a value arrow returning a suspended computation.
liftDn
  :: forall {sc} {c} {v} {p :: Model c v} (a :: Form p P) (b :: Form p N) t d delta e
   . (Representable p, ToCoexpr @p t sc e delta b)
  => (V a ~> V (Dn b)) -> t -> Coexpr sc d delta a
liftDn f t = case assemble @p @N @sc @e t of
  Sequent k -> Sequent (rmap k (tabulate f) \\ k)

-- | Specify the positive formula returned by a computation.
-- @lift \@(F b :** F c) f x@ exposes both factors of a tensor.
{-# INLINE lift #-}
lift
  :: forall {sc} {c} {v} {p :: Model c v} (b :: Form p P) t d g e (a :: Form p P)
   . (Corepresentable p, ToExpr t sc e g a)
  => (C (Up a) ~> C (Up b)) -> t -> Expr sc d g (Up b)
lift = liftUp @(Up b) @a @t @d @g @e

infixr 2 -<

-- | A pure value arrow. For a structured result use 'liftExpr'. Disable @Arrows@ to use this syntax.
(-<)
  :: forall {sc} {v} {c} {p :: Model c v} (b :: v) t d g e (a :: Form p P)
   . (Profunctor p, ToExpr t sc e g a)
  => (V a ~> b) -> t -> Expr sc d g (F b)
(-<) = liftExpr @(F b :: Form p P) @a @t @d @g @e

infixr 2 -$

-- | @f -$ x@ is @lift \@(F _) f x@.
{-# INLINE (-$) #-}
(-$)
  :: forall {sc} {c} {v} {p :: Model c v} {b} t d g e (a :: Form p P)
   . (Corepresentable p, ToExpr t sc e g a)
  => (C (Up a) ~> C (Up (F b :: Form p P))) -> t -> Expr @p sc d g (Up (F b))
(-$) = lift @(F b :: Form p P) @t @d @g @e @a

infixl 2 >-

-- | A pure stack arrow. For a structured input use 'liftCoexpr'.
(>-)
  :: forall {sc} {c} {v} {p :: Model c v} (a :: c) (b :: Form p N) t d delta e
   . (Profunctor p, ToCoexpr @p t sc e delta b)
  => t -> (a ~> C b) -> Coexpr sc d delta (G a)
k >- f = liftCoexpr @(G a :: Form p N) @b @t @d @delta @e f k

infixl 2 $-

-- | Apply a value arrow backwards to a stack expecting a shifted input.
($-)
  :: forall {sc} {c} {v} {p :: Model c v} (a :: c) (b :: Form p N) t d delta e
   . (Representable p, ToCoexpr @p t sc e delta b)
  => t -> (V (Dn (G a :: Form p N)) ~> V (Dn b)) -> Coexpr sc d delta (Dn (G a :: Form p N))
k $- f = liftDn @(Dn (G a :: Form p N)) @b @t @d @delta @e f k

-- | Store a computation as a value.
{-# INLINE thunk #-}
thunk :: (Representable p) => Expr @p sc d g b -> Expr sc d g (Dn b)
thunk (Sequent f) = Sequent (index f)

-- | Resume a stored computation, including under a later binder.
{-# INLINE force #-}
force
  :: forall {sc} {c} {v} (p :: Model c v) b d g e
   . (Representable p, KnownObj b) => Expr @p sc e g (Dn b) -> Expr sc d g b
force (Sequent f) = withSynOb @p @b (Sequent (tabulate @p @(C b) f))

-- | Use a consumer of @a@ as a stack for computations returning @a@.
-- The output context stays open. This is the dual of 'thunk'.
{-# INLINE asStack #-}
asStack :: (Corepresentable p) => Coexpr @p sc d delta a -> Coexpr sc d delta (Up a)
asStack (Sequent k) = Sequent (coindex k)

-- | Use a stack for @Up a@ as a consumer of @a@, including under a later binder.
-- This is the dual of 'force'.
{-# INLINE asConsumer #-}
asConsumer
  :: forall {sc} {c} {v} (p :: Model c v) a d delta e
   . (Corepresentable p, KnownObj a) => Coexpr @p sc e delta (Up a) -> Coexpr sc d delta a
asConsumer (Sequent k) =
  withSynOb @p @a (Sequent (cotabulate @p @(V a) k))

-- | Interpret a closed computation as a value morphism from the unit.
runClosedExpr
  :: forall {c} {v} {p :: Model c v} (b :: Form p N) model
   . (model ~ p, Representable p) => (forall sc. Expr @p sc 0 '[] b) -> Unit ~> V (Dn b)
runClosedExpr m = index (unSequent (m @()))

-- | Interpret a closed consumer as a stack morphism to the unit.
runClosedCoexpr
  :: forall {c} {v} {p :: Model c v} (a :: Form p P) model
   . (model ~ p, Corepresentable p) => (forall sc. Coexpr @p sc 0 '[] a) -> C (Up a) ~> Unit
runClosedCoexpr k = coindex (unSequent (k @()))
