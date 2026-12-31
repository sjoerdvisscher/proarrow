{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.Sequent": the contexts of terms, and the operations on them that
-- reorder, copy and discard variables. It exports everything, also what the public module keeps
-- hidden.
module Proarrow.Tools.Sequent.Internal.Context where

import Data.Kind (Constraint, Type)
import Data.Type.Equality (type (~~))
import GHC.TypeLits (Symbol)
import GHC.TypeNats (CmpNat, Nat, type (+))
import Proarrow.Category.Monoidal
  ( Premonoidal (..)
  , SymMonoidal (..)
  , associator'
  , associatorInv'
  , leftUnitorInvWith
  , rightUnitorWith
  , swapInner
  )
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Core (CategoryOf (..), Promonad (..), obj)
import Proarrow.Monoid (CocommutativeComonoid, Comonoid (..), Monoid (..))
import Proarrow.Object (Obj)
import Prelude (Ordering (..), type (~))

import Proarrow.Tools.Sequent.Internal.Syntax

-- | Ports of one polarity, ordered by descending id.
type Ports p s = [(Nat, Form p s)]

-- | The input variables of a term.
type Context p = Ports p P

-- | Output ports in the same descending id order. A positive output
-- appears here as 'Up', just as a negative input appears as 'Dn'.
type CoContext p = Ports p N

-- | A single bound port.
type Local d a = '[ '(d, a)]

-- | Tensor the ports in id order, with the newest input on the right and newest
-- output on the left. Singletons need no unitor.
type Env :: forall {v} {c} (p :: Model c v) {s}. Ports p s -> Base s
type family Env g where
  Env '[] = Unit
  Env '[ '(n, a)] = Interp a
  Env ('(n, a :: Form p P) ': g) = Env g ** V a
  Env ('(n, b :: Form p N) ': g) = C b ** Env g

-- | An id above every port, with a default for the empty context.
type NextId :: Nat -> Ports p s -> Nat
type family NextId d g where
  NextId d '[] = d
  NextId d ('(n, a) ': g) = n + 1

-- | Exchange inputs and outputs, preserving ids and rotating each formula.
type Mirrored :: forall {c} {v} {p :: Model c v} {s}. Ports p s -> Ports (OpModel p) (Mirror s)
type family Mirrored g where
  Mirrored '[] = '[]
  Mirrored ('(n, a) ': g) = '(n, OpSyn (ToOp a)) ': Mirrored g

-- A known nonempty context exposes the head formula and its tail.
type family KnownPorts (g :: Ports p s) :: Constraint where
  KnownPorts '[] = ()
  KnownPorts ('(n, a) ': g) = (KnownObj a, KnownCtx g)

-- | A context that is known to be empty or not, all the way down.
type KnownCtx :: forall {v} {c} (p :: Model c v) {s}. Ports p s -> Constraint
class (KnownPorts g, Union g g ~ g) => KnownCtx @(p :: Model c v) (g :: Ports p s) where
  -- | Case analysis on the context, which is what lets @'Env' ('(n, a) ': g)@ reduce.
  ctxCase :: ((g ~ '[]) => r) -> (forall n a g'. (g ~ ('(n, a) ': g')) => r) -> r

  -- | Mirroring reverses the tensor order and preserves the port ids.
  withMirror
    :: ((KnownCtx (Mirrored g), Env (Mirrored g) ~~ Rot (Env g)) => r) -> r

  -- | The tensor of a context is an object. A method rather than a function over 'ctxCase', so that
  -- at a known context it is not recursive and can be inlined.
  withCtxOb :: (Premonoidal (Base s)) => ((Ob (Env g)) => r) -> r

instance KnownCtx @(p :: Model c v) ('[] :: Ports p s) where
  {-# INLINE ctxCase #-}
  {-# INLINE withMirror #-}
  {-# INLINE withCtxOb #-}
  ctxCase e _ = e
  withMirror r = r
  withCtxOb r = r

instance (KnownObj (a :: Form p P), KnownCtx g) => KnownCtx @p ('(n, a) ': g) where
  {-# INLINE ctxCase #-}
  {-# INLINE withMirror #-}
  {-# INLINE withCtxOb #-}
  ctxCase _ c = c
  withMirror r = withOpSyn @p @(ToOp a) (withMirror @p @g (ctxCase @p @g r r))
  withCtxOb r =
    ctxCase @p @g (withSynOb @p @a r) (withCtxOb @p @g (withSynOb @p @a (withOb2 @_ @(Env g) @(Interp a) r)))

instance (KnownObj (a :: Form p N), KnownCtx g) => KnownCtx @p ('(n, a) ': g) where
  {-# INLINE ctxCase #-}
  {-# INLINE withMirror #-}
  {-# INLINE withCtxOb #-}
  ctxCase _ c = c
  withMirror r = withOpSyn @p @(ToOp a) (withMirror @p @g (ctxCase @p @g r r))
  withCtxOb r =
    ctxCase @p @g (withSynOb @p @a r) (withCtxOb @p @g (withSynOb @p @a (withOb2 @_ @(Interp a) @(Env g) r)))

-- | The identity on the tensor of a context.
{-# INLINE ctxOb #-}
ctxOb
  :: forall {v} {c} (p :: Model c v) {s} (g :: Ports p s)
   . (Premonoidal (Base s), KnownCtx g) => Obj (Env g)
ctxOb = withCtxOb @p @g (obj @(Env g))

-- | Append an input to its context.
{-# INLINE snoc #-}
snoc
  :: forall {v} {c} (p :: Model c v) n (a :: Form p P) g
   . (Premonoidal v, KnownObj a, KnownCtx g) => Env g ** Interp a ~> Env ('(n, a) ': g)
snoc = ctxCase @p @g (withSynOb @p @a leftUnitor) (ctxOb @p @('(n, a) ': g))

-- | Prepend an output to its context.
{-# INLINE cons #-}
cons
  :: forall {v} {c} (p :: Model c v) n (a :: Form p N) g
   . (Premonoidal c, KnownObj a, KnownCtx g) => Interp a ** Env g ~> Env ('(n, a) ': g)
cons = ctxCase @p @g (withSynOb @p @a rightUnitor) (ctxOb @p @('(n, a) ': g))

-- | The context of two terms used side by side.
type Union :: [(Nat, a)] -> [(Nat, a)] -> [(Nat, a)]
type family Union g1 g2 where
  Union '[] g2 = g2
  Union g1 '[] = g1
  Union ('(n, a) ': g1) ('(m, b) ': g2) = UnionBy (CmpNat n m) ('(n, a) ': g1) ('(m, b) ': g2)

type UnionBy :: Ordering -> [(Nat, a)] -> [(Nat, a)] -> [(Nat, a)]
type family UnionBy o g1 g2 where
  UnionBy GT (x ': g1) g2 = x ': Union g1 g2
  UnionBy LT g1 (y ': g2) = y ': Union g1 g2
  UnionBy EQ (x ': g1) (y ': g2) = x ': Union g1 g2

-- | The newest variable split off the tensor of a context, the inverse of 'snoc'.
{-# INLINE unsnoc #-}
unsnoc
  :: forall {v} {c} (p :: Model c v) n (a :: Form p P) g
   . (Premonoidal v, KnownObj a, KnownCtx g) => Env ('(n, a) ': g) ~> Env g ** Interp a
unsnoc = ctxCase @p @g (withSynOb @p @a leftUnitorInv) (ctxOb @p @('(n, a) ': g))

-- | Inverse of 'cons'.
{-# INLINE uncons #-}
uncons
  :: forall {v} {c} (p :: Model c v) n (a :: Form p N) g
   . (Premonoidal c, KnownObj a, KnownCtx g) => Env ('(n, a) ': g) ~> Interp a ** Env g
uncons = ctxCase @p @g (withSynOb @p @a rightUnitorInv) (ctxOb @p @('(n, a) ': g))

-- | Split a context into two. A shared input is copied using its
-- cocommutative comonoid. The dual operation combines shared outputs with their commutative monoid.
type Merge :: forall {v} {c} (p :: Model c v) {s}. Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => Merge @(p :: Model c v) g1 g2 where
  merge :: Env (Union g1 g2) ~> Env g1 ** Env g2

-- Both empty cases reduce even when the other context is abstract.
-- Mirroring swaps the two, so neither should need to see the other head.
type family Mergeable (g :: Ports p s) (h :: Ports p s) :: Constraint where
  Mergeable '[] h = ()
  Mergeable g '[] = ()
  Mergeable ('(n, a) ': g) ('(m, b) ': h) = MergeBy (CmpNat n m) ('(n, a) ': g) ('(m, b) ': h)

instance
  (Premonoidal (Base s), KnownCtx g, KnownCtx h, Mergeable g h)
  => Merge @(p :: Model c v) (g :: Ports p s) h
  where
  {-# INLINE merge #-}
  merge =
    ctxCase @p @g
      (withCtxOb @p @h leftUnitorInv)
      ( \ @n @_ @_ ->
          ctxCase @p @h
            (withCtxOb @p @g rightUnitorInv)
            (\ @m @_ @_ -> mergeBy @p @(CmpNat n m) @g @h)
      )

-- | 'merge' for two non-empty contexts, by which of the two has the larger head id.
type MergeBy :: forall {v} {c} (p :: Model c v) {s}. Ordering -> Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => MergeBy @(p :: Model c v) o g1 g2 where
  mergeBy :: Env (UnionBy o g1 g2) ~> Env g1 ** Env g2

-- The union of two non-empty contexts is not empty, so its tensor splits off the newest variable
-- as is, which the equality says for GHC. If the newest variable is alone on its side, merging is
-- one swap or nothing.
instance
  ( Premonoidal c
  , Merge g1 ('(m, b) ': g2)
  , KnownObj (a :: Form (p :: Model c v) N)
  , Env ('(n, a) ': Union g1 ('(m, b) ': g2)) ~ (Interp a ** Env (Union g1 ('(m, b) ': g2)))
  )
  => MergeBy @p GT ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE mergeBy #-}
  mergeBy =
    ctxCase @p @g1
      (ctxOb @p @('(n, a) ': '(m, b) ': g2))
      ( associatorInv' (synOb @p @a) (ctxOb @p @g1) (ctxOb @p @('(m, b) ': g2))
          . withSynOb @p @a (wireLeft (merge @p @g1 @('(m, b) ': g2)) @(Interp a))
      )

instance
  ( Premonoidal v
  , Merge ('(n, a) ': g1) g2
  , KnownObj (b :: Form (p :: Model c v) P)
  , Env ('(m, b) ': Union ('(n, a) ': g1) g2) ~ (Env (Union ('(n, a) ': g1) g2) ** Interp b)
  )
  => MergeBy @p LT ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE mergeBy #-}
  mergeBy =
    ctxCase @p @g2
      (ctxOb @p @('(m, b) ': '(n, a) ': g1))
      ( associator' (ctxOb @p @('(n, a) ': g1)) (ctxOb @p @g2) (synOb @p @b)
          . withSynOb @p @b (wireRight (merge @p @('(n, a) ': g1) @g2) @(Interp b))
      )

instance
  (SymMonoidal c, KnownCtx g, KnownCtx h, MergeBy @p GT h g, UnionBy LT g h ~ UnionBy GT h g)
  => MergeBy @(p :: Model c v) LT (g :: Ports p N) h
  where
  {-# INLINE mergeBy #-}
  mergeBy = withCtxOb @p @g (withCtxOb @p @h (swap @c @(Env h) @(Env g) . mergeBy @p @GT @h @g))

instance
  (SymMonoidal v, KnownCtx g, KnownCtx h, MergeBy @p LT h g, UnionBy GT g h ~ UnionBy LT h g)
  => MergeBy @(p :: Model c v) GT (g :: Ports p P) h
  where
  {-# INLINE mergeBy #-}
  mergeBy = withCtxOb @p @g (withCtxOb @p @h (swap @v @(Env h) @(Env g) . mergeBy @p @LT @h @g))

-- | A variable both contexts have is copied, one copy for each side.
instance
  ( SymMonoidal v
  , CocommutativeComonoid (Interp a)
  , KnownObj (a :: Form (p :: Model c v) P)
  , a ~ b
  , Merge g1 g2
  , KnownCtx (Union g1 g2)
  )
  => MergeBy @p EQ ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE mergeBy #-}
  mergeBy = ctxCase @p @g1 (ctxCase @p @g2 (comult @(Interp a)) withRest) withRest
    where
      -- When the variable is all both sides have, this is just the copy.
      withRest :: Env ('(n, a) ': Union g1 g2) ~> Env ('(n, a) ': g1) ** Env ('(m, b) ': g2)
      withRest =
        withCtxOb @p @g1
          ( withCtxOb @p @g2
              ( withSynOb @p @a
                  ( (snoc @p @n @a @g1 M.** snoc @p @m @a @g2)
                      . swapInner @(Env g1) @(Env g2) @(Interp a) @(Interp a)
                      . (merge @p @g1 @g2 M.** comult @(Interp a))
                      . unsnoc @p @n @a @(Union g1 g2)
                  )
              )
          )

-- | Join two contexts. Input contexts must be disjoint, as required by
-- feedback. Outputs may share a port with a commutative monoid.
type Unmerge :: forall {v} {c} (p :: Model c v) {s}. Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => Unmerge @(p :: Model c v) g1 g2 where
  unmerge :: Env g1 ** Env g2 ~> Env (Union g1 g2)

-- Reversing the arguments compensates for the reversed tensor.
-- Check agreement on shared formulas before interpreting them.
instance
  ( KnownCtx g
  , KnownCtx h
  , KnownCtx (Union g h)
  , Union g h ~ Union h g
  , x ~~ Mirrored h
  , y ~~ Mirrored g
  , (KnownCtx x, KnownCtx y) => Merge @(OpModel p) (x :: Ports (OpModel p) t) y
  , Union x y ~~ Mirrored (Union g h)
  )
  => Unmerge @(p :: Model c v) (g :: Ports p s) h
  where
  {-# INLINE unmerge #-}
  unmerge =
    withMirror @p @g
      ( withMirror @p @h
          ( withMirror @p @(Union g h)
              (unRotArrow (merge @(OpModel p) @x @y))
          )
      )

-- | An alternative may use only a subset of the available ports.
-- Discard unused inputs before the branch, or fill unused outputs after it.
type Thin :: forall {v} {c} (p :: Model c v) {s}. Ports p s -> Ports p s -> Constraint
class (KnownCtx g, KnownCtx h) => Thin @p g h where
  thin :: Weakening g h

type Weakening :: Ports p s -> Ports p s -> Type
type family Weakening g h where
  Weakening (g :: Context p) h = Env g ~> Env h
  Weakening (g :: CoContext p) h = Env h ~> Env g

instance (Premonoidal v) => Thin @(p :: Model c v) ('[] :: Context p) '[] where
  {-# INLINE thin #-}
  thin = obj @(Unit :: v)

instance (Premonoidal c) => Thin @(p :: Model c v) ('[] :: CoContext p) '[] where
  {-# INLINE thin #-}
  thin = obj @(Unit :: c)

-- Binding a wire permits an embedded F (V a). Two branches using the
-- same id, however, must agree on its formula.
type SamePort :: Nat -> Form p s -> Ports p s -> Constraint
type family SamePort n a h where
  SamePort n a ('(n, b) ': h) = a ~ b
  SamePort n a h = ()

instance
  (Premonoidal v, KnownObj a, KnownCtx h, SamePort n a h, BindVar n a h r, Thin g r)
  => Thin @(p :: Model c v) ('(n, a) ': g :: Context p) h
  where
  {-# INLINE thin #-}
  thin = bindVar @p @n @a @h @r . withSynOb @p @a (wireRight (thin @p @g @r) @(Interp a)) . unsnoc @p @n @a @g

instance
  (Premonoidal c, KnownObj a, KnownCtx h, BindVar n a h r, Thin g r)
  => Thin @(p :: Model c v) ('(n, a) ': g :: CoContext p) h
  where
  {-# INLINE thin #-}
  thin = cons @p @n @a @g . withSynOb @p @a (wireLeft (thin @p @g @r) @(Interp a)) . bindVar @p @n @a @h @r

-- | A binding supplies a value to the body or receives a computation
-- from it. The newest input is on the right, the newest output on the left.
type Binding :: forall {c} {v} {k} {p :: Model c v} {s :: SIDE p k}. k -> Ports p s -> Ports p s -> Type
type family Binding a g r where
  Binding a (g :: Context p) r = Env r ** a ~> Env g
  Binding b (g :: CoContext p) r = Env g ~> b ** Env r

-- | Remove the newest id from the body context when used. When unused,
-- discard its input or introduce its output. The dependency computes
-- the remaining context in one comparison, just as for Sequent patterns.
type BindVar
  :: forall {v} {c} (p :: Model c v) {s}. Nat -> Form p s -> Ports p s -> Ports p s -> Constraint
class (KnownCtx r) => BindVar @p n (a :: Form p s) g r | n g -> r where
  bindVar :: Binding (Interp a) g r

instance (BindVarBy @p GT n a '[] '[]) => BindVar @p n (a :: Form p s) '[] '[] where
  {-# INLINE bindVar #-}
  bindVar = bindVarBy @p @GT @n @a @'[] @'[]

instance
  (KnownCtx r, BindVarBy @p (CmpNat n m) n a ('(m, b) ': g) r)
  => BindVar @p n (a :: Form p s) ('(m, b) ': g) r
  where
  {-# INLINE bindVar #-}
  bindVar = bindVarBy @p @(CmpNat n m) @n @a @('(m, b) ': g) @r

type BindVarBy
  :: forall {v} {c} (p :: Model c v) {s}
   . Ordering -> Nat -> Form p s -> Ports p s -> Ports p s -> Constraint
class BindVarBy @p o n a g r | o n g -> r where
  bindVarBy :: Binding (Interp a) g r

-- A wire may have embedded the variable as F (V a). Its id
-- and interpreted object must still agree with the binder.
instance
  (Premonoidal v, KnownObj (b :: Form (p :: Model c v) P), V a ~ V b, KnownCtx g)
  => BindVarBy @p EQ n a ('(m, b) ': g) g
  where
  {-# INLINE bindVarBy #-}
  bindVarBy = snoc @p @m @b @g

instance
  (Premonoidal c, KnownObj (b :: Form (p :: Model c v) N), a ~ b, KnownCtx g)
  => BindVarBy @p EQ n a ('(m, b) ': g) g
  where
  {-# INLINE bindVarBy #-}
  bindVarBy = uncons @p @m @b @g

-- Keep the port in GHC's error context even when solving Comonoid
-- or Monoid fails several instances deeper. The premise is always
-- available, so it adds no requirement on the model.
type UnusedPort :: Nat -> k -> Symbol -> Constraint
class UnusedPort n a hint
instance UnusedPort n a hint

instance
  (x ~ V a, ((UnusedPort n a "Use this input or provide a Comonoid to discard it.") => Comonoid x), KnownCtx g)
  => BindVarBy @p GT n (a :: Form (p :: Model c v) P) g g
  where
  {-# INLINE bindVarBy #-}
  bindVarBy = withCtxOb @p @g (rightUnitorWith @(Env g) (counit @(V a)))

instance
  (x ~ C b, ((UnusedPort n b "Use this output or provide a Monoid to fill it.") => Monoid x), KnownCtx g)
  => BindVarBy @p GT n (b :: Form (p :: Model c v) N) g g
  where
  {-# INLINE bindVarBy #-}
  bindVarBy = withCtxOb @p @g (leftUnitorInvWith @(Env g) (mempty @(C b)))

-- | The variables of @g@ whose ids are not in @h@.
type Minus :: Ports p s -> Ports p s -> Ports p s
type family Minus g h where
  Minus '[] h = '[]
  Minus g '[] = g
  Minus ('(n, a) ': g) ('(m, b) ': h) = MinusBy (CmpNat n m) ('(n, a) ': g) ('(m, b) ': h)

type MinusBy :: Ordering -> Ports p s -> Ports p s -> Ports p s
type family MinusBy o g h where
  MinusBy GT (x ': g) h = x ': Minus g h
  MinusBy EQ (x ': g) (y ': h) = Minus g h
  MinusBy LT g (y ': h) = Minus g h

-- | The variables of @g@ whose ids are in @h@.
type Inter :: Ports p s -> Ports p s -> Ports p s
type Inter g h = Minus g (Minus g h)
