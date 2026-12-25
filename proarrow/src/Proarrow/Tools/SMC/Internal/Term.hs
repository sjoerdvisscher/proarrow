{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": term assembly, lifting and shifts. It
-- exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Term where

import Data.Kind (Constraint, Type)
import Data.Type.Equality (type (~~))
import GHC.TypeNats (Nat)
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal.Strength (PremonoidalProfunctor (..))
import Proarrow.Core (CAT, CategoryOf (..), Hom, Ob', Profunctor (..), Promonad (..), arr, lmap, obj, rmap, type (+->))
import Proarrow.Monoid (Comonoid (..), Monoid (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted (Restricted, ViaForget)
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (type (~))

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Sequent
import Proarrow.Tools.SMC.Internal.Syntax

infixl 7 **

-- | A computation returning a value.
type Monadic :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). Nat -> Context p -> SYN p P -> Type
type Monadic d g a = Expr d g (Up a)

-- | A promonad action is a computation returning a value in the Kleisli interpretation.
type TermP p d g a = Monadic @(ViaForget p) d g a

-- | A positive expression in the interpretation used by @toSMC@.
type Term d g (a :: POS k) = Expr d g a

-- | Assemble a tuple using the tensor of its leaves. The side selects
-- the unit for @()@ and the direction of a constant arrow. On the value
-- side use @Unit ~> b@, and on the stack side use @a ~> Unit@.
type Assemble :: forall {c} {v} {cc} {vv}. Model @c @v cc vv -> SIDE -> Nat -> Type -> Type -> Constraint
class Assemble p side d t r | p side d t -> r, r -> p d where
  assemble :: t -> r

-- | Build a term in the interpretation determined by its context and formula.
type ToExpr :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Type -> Nat -> Context p -> SYN p s -> Constraint
type ToExpr @p t d g a = Assemble p P d t (Expr @p d g a)

instance (q ~~ p, e ~ d, r ~ Judgement q e h l) => Assemble p side d (Judgement q e h l) r where
  assemble x = x

-- An arrow constant leaves the context on its own side empty.
type ConstantPort
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). SIDE -> forall s -> Target v c s -> Interface p s
type family ConstantPort end side a where
  ConstantPort s s a = Open '[]
  ConstantPort end side a = Single (Atom a)

-- Select the tuple shape before interpreting a constant. A tuple of
-- three or more fields also matches the applied-arrow form.
instance
  {-# OVERLAPPABLE #-}
  ( q x y ~ hom a b
  , hom ~ Hom (Target v c side)
  , Promonad (Arrow p side side)
  , g ~ ConstantPort @p P side a
  , delta ~ ConstantPort @p N side b
  , a ~ ObjectOf g
  , b ~ ObjectOf delta
  , r ~ Judgement p d g delta
  )
  => Assemble (p :: Model @c @v cc vv) side d (q x y) r
  where
  assemble x = Judged (arr x)

instance (Monoidal v, Promonad vv, r ~ Expr @p d '[] (I :: SYN p P)) => Assemble (p :: Model @c @v cc vv) P d () r where
  assemble () = Sequent id

instance (Monoidal c, Promonad cc, r ~ Coexpr @p d '[] Bottom) => Assemble (p :: Model @c @v cc vv) N d () r where
  assemble () = Sequent id

instance
  {-# INCOHERENT #-}
  ( Assemble p side d x (Judgement p d (g :: Interface p i) (a :: Interface p s))
  , Assemble p side d y (Judgement p d h b)
  , Inputs g h gh
  , Outputs a b ab
  , PremonoidalProfunctor (Arrow p i s)
  , r ~ Judgement p d gh ab
  )
  => Assemble p side d (x, y) r
  where
  {-# INLINE assemble #-}
  assemble (x, y) = assemble @p @side @d x ** assemble @p @side @d y

instance {-# INCOHERENT #-} (Assemble p side d ((x, y), z) r) => Assemble p side d (x, y, z) r where
  {-# INLINE assemble #-}
  assemble (x, y, z) = assemble @p @side @d ((x, y), z)

instance {-# INCOHERENT #-} (Assemble p side d ((w, x, y), z) r) => Assemble p side d (w, x, y, z) r where
  {-# INLINE assemble #-}
  assemble (w, x, y, z) = assemble @p @side @d ((w, x, y), z)

instance {-# INCOHERENT #-} (Assemble p side d ((v, w, x, y), z) r) => Assemble p side d (v, w, x, y, z) r where
  {-# INLINE assemble #-}
  assemble (v, w, x, y, z) = assemble @p @side @d ((v, w, x, y), z)

instance {-# INCOHERENT #-} (Assemble p side d ((u, v, w, x, y), z) r) => Assemble p side d (u, v, w, x, y, z) r where
  {-# INLINE assemble #-}
  assemble (u, v, w, x, y, z) = assemble @p @side @d ((u, v, w, x, y), z)

infixl 1 |>
infixr 1 <|

-- Both notations accept tuples of terms at the source and tuples of
-- stacks at the target. The two sides share one focused formula.
type Connect p depth f k g d (a :: SYN p s) =
  ( Profunctor p
  , Assemble p P depth f (Expr @p depth g a)
  , Assemble p N depth k (Coexpr @p depth d a)
  )

-- | Compose at a single formula, from left to right.
{-# INLINE (|>) #-}
(|>) :: forall p f k depth g d a. (Connect p depth f k g d a) => f -> k -> Sequent p depth g d
f |> k = plug (assemble @p @P @depth f) (assemble @p @N @depth k)

-- | Compose at a single formula, in the order of categorical composition.
{-# INLINE (<|) #-}
(<|) :: (Connect p depth f k g d a) => k -> f -> Sequent p depth g d
k <| f = f |> k

-- | Copy a term whose type is a comonoid: @(x1, x2) <- dup x@. Using a variable twice copies it too,
-- but needs a 'Proarrow.Monoid.CocommutativeComonoid'; 'dup' needs only a 'Comonoid', and its two copies come out
-- in the order of 'comult'.
{-# INLINE dup #-}
dup
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) d g
   . (Profunctor vv, Comonoid (V a)) => Expr d g a -> Expr d g (a :** a)
dup (Sequent f) = Sequent (rmap comult f)

-- | Discard a value explicitly.
{-# INLINE drop #-}
drop
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) d g
   . (Profunctor vv, Comonoid (V a)) => Expr d g a -> Expr d g (I :: SYN p P)
drop (Sequent f) = Sequent (rmap counit f)

-- | Feed two results to a stack in order, using the monoid multiplication.
-- Sharing a stack implicitly requires a commutative monoid.
{-# INLINE append #-}
append
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p N) d delta
   . (Profunctor cc, Monoid (C b)) => Coexpr d delta b -> Coexpr d delta (b :** b)
append (Sequent k) = Sequent (lmap mappend k)

-- | Feed the monoid unit to a stack. The destination stays in scope.
{-# INLINE empty #-}
empty
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p N) d delta
   . (Profunctor cc, Monoid (C b)) => Coexpr d delta b -> Coexpr d delta Bottom
empty (Sequent k) = Sequent (lmap mempty k)

-- Commands must match exactly, even when both endpoint categories coincide.
-- Within one polarity we also accept base maps via arr. For abstract k,
-- Hom k may be the target promonad itself, in which case arr is the identity.
type AsArrow :: forall {c} {v}. SIDE -> SIDE -> (c +-> v) -> (c +-> v) -> Constraint
class AsArrow i j p q where
  asArrow :: p a b -> q a b
instance (p ~ q) => AsArrow P N p q where
  asArrow f = f
instance {-# INCOHERENT #-} AsArrow s s (p :: CAT k) p where
  asArrow f = f
instance {-# OVERLAPPABLE #-} (p ~ Hom k, Promonad q) => AsArrow s s (p :: CAT k) q where
  asArrow = arr

-- | Apply a morphism between formulas. The input and result polarities
-- select a value morphism, a profunctor arrow or a computation morphism.
{-# INLINE liftExpr #-}
liftExpr
  :: forall {v} {c} {s} {i} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p s) (a :: SYN p i) t d g e {q}
   . (Profunctor p, IsArrow (Arrow p i s), AsArrow i s q (Native (Arrow p i s)), ToExpr t e g a)
  => q (Interp a) (Interp b) -> t -> Expr d g b
liftExpr f t = case assemble @p @P @e t of
  Judged x -> Judged (compose x (inject (asArrow @i @s f)))

-- | Precompose a coexpression with a morphism. Specify the new input
-- formula first, just as 'liftExpr' takes the new output formula first.
{-# INLINE liftCoexpr #-}
liftCoexpr
  :: forall {v} {c} {i} {j} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p i) (b :: SYN p j) t d delta e {q}
   . (Profunctor p, IsArrow (Arrow p i j), AsArrow i j q (Native (Arrow p i j)), Assemble p N e t (Coexpr @p e delta b))
  => q (Interp a) (Interp b) -> t -> Coexpr d delta a
liftCoexpr f t = case assemble @p @N @e t of
  Judged k -> Judged (compose (inject (asArrow @i @j f)) k)

type TensorTerms
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Context p -> Context p -> SYN p s -> SYN p s -> Constraint
type TensorTerms @p g h (_ :: SYN p s) _ =
  ( Merge g h
  , PremonoidalProfunctor (Arrow p P s)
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
  :: forall {i} {s} p d (x :: Interface p i) y z (a :: Interface p s) b c
   . (Inputs x y z, Outputs a b c, PremonoidalProfunctor (Arrow p i s))
  => Judgement p d x a -> Judgement p d y b -> Judgement p d z c
(**) = zipJudgement \u v ->
  let w = premon u v
  in dimap (pairInputs @p @i @x @y @z) (pairOutputs @p @s @a @b @c) w \\ w

-- | The tensor unit in the value category.
unitV :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) d. (Monoidal v, Promonad vv) => Expr d '[] (I :: SYN p P)
unitV = Sequent id

-- | The unit, which uses no variables.
{-# INLINE unit #-}
unit :: forall {k} d. (Monoidal k) => Expr d '[] (I :: POS k)
unit = unitV

-- | The same morphism at another type expression for the same object, and at any depth: between
-- @'F' (a '**' b)@ and @'F' a ':**' 'F' b@, say, so that a pattern can take it apart, or between a
-- type and its 'Dn'. The polarity may change, the morphism does not.
{-# INLINE recast #-}
recast :: forall {k} (a :: POS k) b d d' g. (V a ~ V b) => Expr d g a -> Expr d' g b
recast = reindexTerm

type DepthOf :: Type -> Nat
type family DepthOf t where
  DepthOf (Judgement p d g delta) = d

-- | Use an ordinary SMC variable in any interpretation.
value
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) d g a
   . (Env @p (Reindex g) ~ Env g, Promonad vv) => Term d g (F a) -> Expr @p d (Reindex g) (F a)
value (Sequent (Id f)) = Sequent (arr f)

-- | Introduce a primitive computation with no free variables.
operation :: Restricted p Unit (C b) -> Expr @p d '[] b
operation = Sequent

-- | Return a value or tuple as a computation. As with 'liftExpr', captured
-- values may be used at a deeper binding site.
{-# INLINE give #-}
give :: forall p a d g t e. (Corepresentable p, ToExpr t e g a, Profunctor (Arrow p P P)) => t -> Monadic @p d g a
give t = case assemble @p @P @e t of
  Judged u -> Judged (compose u (Command (returnV @p @(V a))) \\ u)

-- | Resume a suspended computation and pass its result to a stack
-- or tuple of stacks. Like 'give', this can be used at any depth.
{-# INLINE receive #-}
receive
  :: forall p b d delta t e
   . (Representable p, Assemble p N e t (Coexpr @p e delta b), Profunctor (Arrow p N N))
  => t -> Coexpr @p d delta (Dn b)
receive t = case assemble @p @N @e t of
  Judged u -> Judged (compose (Command (resumeC @p @(C b))) u \\ u)

-- | Apply a computation arrow to the return of a value. Its input is
-- shifted by the model, so the supplied arrow lives in the stack category.
liftUp
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p N) (a :: SYN p P) t d g e
   . (Corepresentable p, Profunctor vv, ToExpr t e g a)
  => cc (C (Up a)) (C b) -> t -> Expr d g b
liftUp f t = case assemble @p @P @e t of
  u@(Sequent x) -> liftExpr @b @a (cotabulateC @p @(V a) f) u \\ x

-- | Precompose a stack with a value arrow returning a suspended computation.
liftDn
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) (b :: SYN p N) t d delta e
   . (Representable p, Profunctor cc, Assemble p N e t (Coexpr @p e delta b))
  => vv (V a) (V (Dn b)) -> t -> Coexpr d delta a
liftDn f t = case assemble @p @N @e t of
  u@(Sequent k) -> liftCoexpr @a @b (tabulateV @p @(C b) f) u \\ k

-- | Specify the positive formula returned by a computation.
-- @lift \@(F b :** F c) f x@ exposes both factors of a tensor.
{-# INLINE lift #-}
lift
  :: forall {c} {v} {cc} {vv} {q :: Model @c @v cc vv} (b :: SYN q P) (p :: CAT c) t d g e (a :: SYN q P)
   . (Corepresentable q, Profunctor vv, ToExpr t e g a, AsArrow N N p cc)
  => p (C (Up a)) (C (Up b)) -> t -> Monadic d g b
lift f = liftUp @(Up b) @a @t @d @g @e (asArrow @N @N f)

infixr 2 -$

-- | A pure value arrow. For a structured result use 'liftExpr'.
(-$)
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (b :: v) t d g e (a :: SYN p P)
   . (Profunctor p, Promonad vv, ToExpr t e g a)
  => (V a ~> b) -> t -> Expr d g (F b)
(-$) = liftExpr @(F b :: SYN p P) @a @t @d @g @e

infixr 2 -<

-- | @f -< x@ is @lift \@(F _) f x@. Disable @Arrows@ to use this syntax.
{-# INLINE (-<) #-}
(-<)
  :: forall {c} {v} (p :: CAT c) {cc} {vv} {q :: Model @c @v cc vv} {b} t d g e (a :: SYN q P)
   . (Corepresentable q, Profunctor vv, ToExpr t e g a, AsArrow N N p cc)
  => p (C (Up a)) (C (Up (F b :: SYN q P))) -> t -> Monadic @q d g (F b)
(-<) = lift @(F b :: SYN q P) @p @t @d @g @e @a

infixl 2 $-

-- | A pure stack arrow. For a structured input use 'liftCoexpr'.
($-)
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} (a :: c) (b :: SYN p N) t d delta e
   . (Profunctor p, Promonad cc, Assemble p N e t (Coexpr @p e delta b))
  => t -> (a ~> C b) -> Coexpr d delta (G a)
k $- f = liftCoexpr @(G a :: SYN p N) @b @t @d @delta @e f k

infixl 2 >-

-- | Apply a value arrow backwards to a stack. In @ViaFree p@ the arrow
-- is simply @p a (C b)@ and the resulting coexpression expects @Dn (G a)@.
(>-)
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} (a :: c) (b :: SYN p N) (q :: CAT v) t d delta e
   . (AsArrow P P q vv, Representable p, Profunctor cc, Assemble p N e t (Coexpr @p e delta b))
  => t -> q (V (Dn (G a :: SYN p N))) (V (Dn b)) -> Coexpr d delta (Dn (G a :: SYN p N))
k >- f = liftDn @(Dn (G a :: SYN p N)) @b @t @d @delta @e (asArrow @P @P f) k

-- | Store a computation as a value.
{-# INLINE thunk #-}
thunk :: (Representable p) => Expr @p d g b -> Expr d g (Dn b)
thunk (Sequent f) = Sequent (indexV f)

-- | Resume a stored computation, including under a later binder.
{-# INLINE force #-}
force
  :: forall {c} {v} {cc} {vv} (p :: Model @c @v cc vv) b d g e
   . (Representable p, KnownObj b) => Expr @p e g (Dn b) -> Expr d g b
force (Sequent f) = withSynOb @p @b (Sequent (tabulateV @p @(C b) f))

-- | Index a closed command in the base category, including any
-- effect of the value endpoint in the represented result.
runClosed
  :: forall {c} {v} {cc :: CAT c} {vv :: CAT v} (p :: Model cc vv) b
   . (Representable (Restricted p)) => Expr @p 0 '[] (b :: SYN p N) -> Unit ~> Restricted p % C b
runClosed (Sequent f) = index f
