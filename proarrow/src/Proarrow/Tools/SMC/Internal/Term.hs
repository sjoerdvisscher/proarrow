{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeData #-}

-- | Internal module of "Proarrow.Tools.SMC": terms, sequents and their cuts. It
-- exports everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Term where

import Data.Kind (Constraint, Type)
import Data.Type.Equality (type (~~))
import GHC.TypeNats (Nat)
import Proarrow.Category.Instance.Kleisli qualified as K
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (..), turn)
import Proarrow.Category.Monoidal.Cut (NegativeCut (..), PositiveCut (..))
import Proarrow.Category.Monoidal.Strength (PremonoidalProfunctor (..))
import Proarrow.Core (CAT, CategoryOf (..), Hom, Ob', Profunctor (..), Promonad (..), arr, lmap, obj, rmap, type (+->))
import Proarrow.Monoid (Comonoid (..), Monoid (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Initial (InitialProfunctor)
import Proarrow.Profunctor.Instance.Restricted (Restricted (..), ViaForget)
import Proarrow.Profunctor.Representable (Representable (..), withObRep)
import Prelude (($), type (~))

import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Syntax

infixl 7 **

-- | The homs of the collage of @p@. A sequent stays in either
-- category or crosses from values to computations via @p@.
-- Values and stacks may carry effects in their respective categories.
-- Structural maps such as port permutations are built separately.
-- There is no arrow in the reverse direction.
type Arrow :: forall {v} {c} {cc} {vv}. Model @c @v cc vv -> forall i o -> Target v c o +-> Target v c i
type family Arrow p i o where
  Arrow (p :: Model @c @v cc vv) P P = vv
  Arrow p P N = Restricted p
  Arrow (p :: Model @c @v cc vv) N N = cc
  Arrow p N P = InitialProfunctor

-- | Open ports have names. A focus sits outside that context, on the
-- right of the inputs or the left of the outputs.
type data Interface p s = Focused (SYN p s) (Ports p s) | Open (Ports p s)

type Single a = Focused a '[]
type ObjectOf :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {s}. Interface p s -> Target v c s
type family ObjectOf x where
  ObjectOf (Single a) = Interp a
  ObjectOf (Open g) = Env g
  ObjectOf (Focused (a :: SYN p P) (x ': xs)) = Env (x ': xs) ** V a
  ObjectOf (Focused (b :: SYN p N) (x ': xs)) = C b ** Env (x ': xs)

-- | The depth supplies the next free id for either polarity.
-- Start above all free ports. Only a binder advances the depth.
-- Quantify the polarity just before the outputs. Otherwise the two
-- context arguments can have the same kind and GHC considers a term
-- a possible match for a polymorphic constant @Unit ~> b@ in ToExpr.
type Judgement
  :: forall {c} {v} {i} {cc} {vv}
   . forall (p :: Model @c @v cc vv) -> Nat -> Interface p i -> forall {s}. Interface p s -> Type
newtype Judgement p depth (g :: Interface p i) (delta :: Interface p s)
  = Sequent {unSequent :: Arrow p i s (ObjectOf g) (ObjectOf delta)}

-- | A judgement with two open interfaces and no focus.
type Sequent p d g e = Judgement p d (Open g) (Open e)

-- | Exchange the inputs and outputs of a command. Mirrored ports keep
-- their ids and rotate their formulas with 'OpSyn'.
{-# INLINE opSequent #-}
opSequent
  :: forall {c} {v} {cc} {vv} {p :: Model @c @v cc vv} {g :: Context p} {d :: CoContext p} {depth}
   . (KnownCtx g, KnownCtx d)
  => Sequent p depth g d -> Sequent (OpModel p) depth (Mirrored d) (Mirrored g)
opSequent (Sequent h) = withMirror @p @g (withMirror @p @d (Sequent (rotate h)))

-- | An expression has value inputs and one focused output.
-- A positive output gives a value and a negative output gives a computation.
type Expr :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Nat -> Context p -> SYN p s -> Type
type Expr @p d g a = Judgement p d (Open g) (Single a)

-- | A coexpression has one focused input and computation
-- outputs. A positive input gives a command and a negative input gives a stack.
type Coexpr :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Nat -> CoContext p -> SYN p s -> Type
type Coexpr @p d delta a = Judgement p d (Single a) (Open delta)

-- | An empty value context.
type NoInputs :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). Context p
type NoInputs @p = '[]

-- | An empty computation context.
type NoOutputs :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). CoContext p
type NoOutputs @p = '[]

type Denote (g :: Context p) (a :: SYN p s) = Arrow p P s (Env g) (Interp a)

-- | A command with a focused output to the left of the named outputs.
type Out p depth g d b = Judgement p depth (Open (g :: Context p)) (Focused (b :: SYN p N) d)

-- | A command with a focused input to the right of the named inputs.
type In p depth h e a = Judgement p depth (Focused (a :: SYN p P) h) (Open (e :: CoContext p))

type Wiring p g d h e = (Merge @p h g, Unmerge @p e d)

{-# INLINE cutPositive #-}
cutPositive
  :: forall {v} {c} (p :: Model c v) depth g d h e a
   . (PositiveCut p, Wiring p g d h e, KnownObj a)
  => Out p depth g d (Up a) -> In p depth h e a -> Sequent p depth (Union h g) (Union e d)
cutPositive =
  withSynOb @p @a
    ( connect @p @g @d @h @e @a @(Up a)
        (cutP @p @(V a) @(Env g) @(Env d) @(Env h) @(Env e))
    )

{-# INLINE cutNegative #-}
cutNegative
  :: forall {v} {c} (p :: Model c v) depth g d h e b
   . (NegativeCut p, Wiring p g d h e, KnownObj b)
  => Out p depth g d b -> In p depth h e (Dn b) -> Sequent p depth (Union h g) (Union e d)
cutNegative =
  withSynOb @p @b
    ( connect @p @g @d @h @e @(Dn b) @b
        (cutN @p @(C b) @(Env g) @(Env d) @(Env h) @(Env e))
    )

{-# INLINE connect #-}
connect
  :: forall {i} {j} {v :: CAT i} {c :: CAT j} (p :: Model c v) (g :: Context p) (d :: CoContext p) h e a b depth
   . (Wiring p g d h e, Profunctor (Restricted p), Monoidal i, Monoidal j, KnownObj a, KnownObj b)
  => ( (Ob (Env g), Ob (Env h), Ob (Env d), Ob (Env e))
       => Restricted p (Env g) (C b ** Env d)
       -> Restricted p (Env h ** V a) (Env e)
       -> Restricted p (Env h ** Env g) (Env e ** Env d)
     )
  -> Out p depth g d b
  -> In p depth h e a
  -> Sequent p depth (Union h g) (Union e d)
connect cutHere (Sequent f) (Sequent k) =
  withCtxOb @p @g $
    withCtxOb @p @h $
      withCtxOb @p @d $
        withCtxOb @p @e $
          withSynOb @p @a $
            withSynOb @p @b $
              Sequent
                ( dimap
                    (merge @p @h @g)
                    (unmerge @p @e @d)
                    (cutHere (ctxCase @p @d (rmap rightUnitorInv f) f) (ctxCase @p @h (lmap leftUnitor k) k))
                )

-- | The positive identity. Return the input at the focus.
{-# INLINE var #-}
var
  :: forall n {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {depth} (a :: SYN p P)
   . (Corepresentable p, Ob (V a)) => Expr @p depth (Local n a) (Up a)
var = withObCorep @p @(K.KL (V a)) (Sequent (Restricted corepUniv))

-- | The negative identity. Resume the suspended input at the focus.
{-# INLINE covar #-}
covar
  :: forall n {v} {c} {cc} {vv} {p :: Model @c @v cc vv} {depth} (b :: SYN p N)
   . (Representable p, Ob (C b)) => Coexpr @p depth (Local n b) (Dn b)
covar = withObRep @p @(K.KL (C b)) (Sequent (Restricted repUniv))

-- Change only the indices. The two interpretations must give exactly
-- the same arrow type, even when the formulas or contexts differ.
reindexTerm
  :: (Denote g a ~ Denote h b)
  => Expr d g a -> Expr d' h b
reindexTerm (Sequent f) = Sequent f

-- | A computation returning a value.
type Monadic :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). Nat -> Context p -> SYN p P -> Type
type Monadic d g a = Expr d g (Up a)

-- | A promonad action is a computation returning a value in the Kleisli interpretation.
type TermP p d g a = Monadic @(ViaForget p) d g a

-- | A positive expression in the interpretation used by @toSMC@.
type Term d g (a :: POS k) = Expr d g a

-- | Assemble a tuple using the tensor of its leaves. Only the empty
-- tuple needs to know whether to supply a value unit or a stack unit.
type Assemble :: forall {c} {v} {cc} {vv}. Model @c @v cc vv -> SIDE -> Nat -> Type -> Type -> Constraint
class Assemble p side d t r | p side d t -> r where
  assemble :: t -> r

-- | Build a term in the interpretation determined by its context and formula.
type ToExpr :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Type -> Nat -> Context p -> SYN p s -> Constraint
type ToExpr @p t d g a = Assemble p P d t (Expr @p d g a)

{-# INLINE toExpr #-}
toExpr :: forall p t d g a. (ToExpr @p t d g a) => t -> Expr @p d g a
toExpr = assemble @p @P @d

instance (q ~~ p, e ~ d, r ~ Judgement q e h l) => Assemble p side d (Judgement q e h l) r where
  assemble x = x

-- Select the tuple shape before interpreting a constant. A tuple of
-- three or more fields also matches the applied-arrow form.
instance
  {-# OVERLAPPABLE #-}
  (q x y ~ hom Unit (b :: v), hom ~ Hom v, Promonad vv, r ~ Expr @p d '[] (F b))
  => Assemble (p :: Model @c @v cc vv) side d (q x y) r
  where
  assemble x = Sequent (arr x)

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

-- A value can feed a value morphism or a profunctor arrow.
-- A computation can only be followed by a computation morphism.
class LiftArrow (a :: SYN p i) (b :: SYN p j) where
  type Morphism a b :: Type
  applyArrowT :: (Profunctor (Arrow p P i)) => Morphism a b -> Arrow p P i x (Interp a) -> Arrow p P j x (Interp b)
  applyCoarrowT :: (Profunctor (Arrow p j N)) => Morphism a b -> Arrow p j N (Interp b) x -> Arrow p i N (Interp a) x

instance LiftArrow (a :: SYN (p :: Model @c @v cc vv) P) (b :: SYN p P) where
  type Morphism a b = V a ~> V b
  {-# INLINE applyArrowT #-}
  applyArrowT = rmap
  {-# INLINE applyCoarrowT #-}
  applyCoarrowT = lmap

instance (Profunctor p) => LiftArrow (a :: SYN (p :: Model @c0 @v cc vv) P) (b :: SYN p N) where
  type Morphism (a :: SYN p P) b = Restricted p (V a) (C b)
  {-# INLINE applyArrowT #-}
  applyArrowT (Restricted f) x = Restricted (lmap (K.Kleisli x) f)
  {-# INLINE applyCoarrowT #-}
  applyCoarrowT (Restricted f) k = Restricted (rmap (K.Kleisli k) f)

instance LiftArrow (a :: SYN p N) (b :: SYN p N) where
  type Morphism a b = C a ~> C b
  {-# INLINE applyArrowT #-}
  applyArrowT = rmap
  {-# INLINE applyCoarrowT #-}
  applyCoarrowT = lmap

-- | Apply a morphism between formulas. The input and result polarities
-- select a value morphism, a profunctor arrow or a computation morphism.
{-# INLINE liftExpr #-}
liftExpr
  :: forall {v} {c} {s} {i} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p s) (a :: SYN p i) t d g e
   . (LiftArrow a b, Profunctor (Arrow p P i), ToExpr t e g a)
  => Morphism a b -> t -> Expr d g b
liftExpr f t = case toExpr @p @t @e @g @a t of
  Sequent x -> Sequent (applyArrowT @p @i @s @a @b f x)

-- | Precompose a coexpression with a morphism. Specify the new input
-- formula first, just as 'liftExpr' takes the new output formula first.
{-# INLINE liftCoexpr #-}
liftCoexpr
  :: forall {v} {c} {i} {j} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p i) (b :: SYN p j) t d delta e
   . (LiftArrow a b, Profunctor (Arrow p j N), Assemble p N e t (Coexpr @p e delta b))
  => Morphism a b -> t -> Coexpr d delta a
liftCoexpr f t = case assemble @p @N @e t of
  Sequent k -> Sequent (applyCoarrowT @p @i @j @a @b f k)

-- Reverse an arrow between the underlying formulas, then use the same
-- application as 'liftExpr'. The profunctor case exchanges both ports.
class ContraArrow (a :: SYN p i) (b :: SYN p j) where
  type Reversed a b :: Type
  reverseArrow :: Reversed a b -> Morphism a b

instance (Corepresentable (Negation (Restricted p))) => ContraArrow (Neg b :: SYN p N) (Neg a) where
  type Reversed (Neg b) (Neg a) = Morphism a b
  reverseArrow f = case corepMap @(Negation (Restricted p)) f of Op g -> g

instance (Chirality (Restricted p)) => ContraArrow (CoNeg n :: SYN p P) (Neg a) where
  type Reversed (CoNeg n) (Neg a) = Morphism a n
  reverseArrow x = turn @(Restricted p) x \\ x

instance (Representable (Negation (Restricted p))) => ContraArrow (CoNeg n :: SYN p P) (CoNeg m) where
  type Reversed (CoNeg n) (CoNeg m) = Morphism m n
  reverseArrow f = repMap @(Negation (Restricted p)) (Op f)

-- | Lift an arrow backwards on consumers and covalues.
{-# INLINE contraLiftAs #-}
contraLiftAs
  :: forall {v} {c} {s} {i} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p s) (a :: SYN p i) t d g e
   . (ContraArrow a b, LiftArrow a b, Profunctor (Arrow p P i), ToExpr t e g a)
  => Reversed a b -> t -> Expr d g b
contraLiftAs f = liftExpr @b @a @t @d @g @e (reverseArrow @p @i @s @a @b f)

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
instance Inputs (Single (a :: SYN p N)) (Single b) (Single (a :** b)) where
  pairInputs = obj

class Outputs (x :: Interface p s) (y :: Interface p s) (z :: Interface p s) | x y -> z where
  pairOutputs :: (Ob' (ObjectOf x ** ObjectOf y)) => (ObjectOf x ** ObjectOf y) ~> ObjectOf z
instance (Unmerge g h, gh ~ Union g h) => Outputs (Open (g :: CoContext p)) (Open h) (Open gh) where
  pairOutputs = unmerge @p @g @h
instance Outputs (Single a) (Single b) (Single (a :** b)) where
  pairOutputs = obj

-- | Pair expressions, stacks or open commands. Open ports are merged
-- by name and single foci are tensored in argument order.
{-# INLINE (**) #-}
(**)
  :: forall {i} {s} p d (x :: Interface p i) y z (a :: Interface p s) b c
   . (Inputs x y z, Outputs a b c, PremonoidalProfunctor (Arrow p i s))
  => Judgement p d x a -> Judgement p d y b -> Judgement p d z c
Sequent u ** Sequent v =
  let w = premon u v
  in Sequent (dimap (pairInputs @p @i @x @y @z) (pairOutputs @p @s @a @b @c) w) \\ w

-- | Pair covalues using the lax monoidal structure of negation.
{-# INLINE (##) #-}
(##)
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} d g h (a :: SYN p N) b
   . (PremonoidalProfunctor vv, M.LaxMonoidal (Negation (Restricted p)), Merge g h, KnownObj a, KnownObj b)
  => Expr d g (CoNeg a) -> Expr d h (CoNeg b) -> Expr d (Union g h) (CoNeg (a :## b))
x ## y =
  withSynOb @p @a $
    withSynOb @p @b $
      liftExpr (M.parRep @(Negation (Restricted p)) @(OP (C a)) @(OP (C b))) (x, y)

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
   . (Env @p (Atoms g) ~ Env g, Promonad vv) => Expr d g (F a) -> Expr @p d (Atoms g) (F a)
value (Sequent (Id f)) = Sequent (arr f)

-- | Introduce a primitive computation with no free variables.
operation :: Restricted p Unit (C b) -> Expr @p d '[] b
operation = Sequent

-- | Return a value or tuple as a computation. As with 'liftExpr', captured
-- values may be used at a deeper binding site.
{-# INLINE give #-}
give :: forall p a d g t e. (Corepresentable p, ToExpr t e g a, Profunctor (Arrow p P P)) => t -> Monadic @p d g a
give t = case toExpr @p @t @e @g @a t of
  Sequent x -> Sequent (withObCorep @p @(K.KL (V a)) (Restricted (lmap (K.Kleisli x) corepUniv)) \\ x)

-- | Resume a suspended computation and pass its result to a stack
-- or tuple of stacks. Like 'give', this can be used at any depth.
{-# INLINE receive #-}
receive
  :: forall p b d delta t e
   . (Representable p, Assemble p N e t (Coexpr @p e delta b), Profunctor (Arrow p N N))
  => t -> Coexpr @p d delta (Dn b)
receive t = case assemble @p @N @e t of
  Sequent k -> Sequent (withObRep @p @(K.KL (C b)) (Restricted (rmap (K.Kleisli k) repUniv)) \\ k)

-- | Store a computation as a value.
{-# INLINE thunk #-}
thunk :: (Representable p) => Expr @p d g b -> Expr d g (Dn b)
thunk (Sequent (Restricted f)) = case index f of K.Kleisli x -> Sequent x

-- | Resume a stored computation, including under a later binder.
{-# INLINE force #-}
force
  :: forall {c} {v} {cc} {vv} (p :: Model @c @v cc vv) b d g e
   . (Representable p, KnownObj b) => Expr @p e g (Dn b) -> Expr d g b
force (Sequent f) = withSynOb @p @b (withObRep @p @(K.KL (C b)) (Sequent (Restricted (tabulate @p @(K.KL (C b)) (K.Kleisli f)))))

-- | Index a closed command in the base category, including any
-- effect of the value endpoint in the represented result.
runClosed
  :: forall {c} {v} {cc :: CAT c} {vv :: CAT v} (p :: Model cc vv) b
   . (Representable (Restricted p)) => Expr @p 0 '[] (b :: SYN p N) -> Unit ~> Restricted p % C b
runClosed (Sequent f) = index f
