{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": the contexts of terms, and the operations on them that
-- reorder, copy and discard variables. It exports everything, also what the public module keeps
-- hidden.
module Proarrow.Tools.SMC.Internal.Context where

import Data.Kind (Constraint, Type)
import Data.Type.Equality (type (~~))
import GHC.TypeNats (CmpNat, Nat, type (+))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , SymMonoidal (..)
  , associator'
  , associatorInv'
  , leftUnitorInvWith
  , rightUnitorWith
  , swapInner
  )
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Core (CategoryOf (..), Promonad (..), obj)
import Proarrow.Monoid (CocommutativeComonoid, Comonoid (..), Monoid (..))
import Proarrow.Object (Obj)
import Proarrow.Profunctor.Instance.Restricted (Plain)
import Prelude (Ordering (..), type (~))

import Proarrow.Tools.SMC.Internal.Syntax

-- | Ports of one polarity, ordered by descending id.
type Ports p s = [(Nat, SYN p s)]

-- | The input variables of a term.
type Context p = Ports p P

-- | Output ports in the same descending id order. A positive output
-- appears here as 'Up', just as a negative input appears as 'Dn'.
type CoContext p = Ports p N

-- | Ordinary wires use the dialogue interpretation.
type Ctx k = Context (Plain (Pole @k))

-- | Interpret variables as embedded objects, preserving their ids.
type Reindex
  :: forall {v} {c} {j} {cc} {vv} {dd} {ww} {p :: Model @c @v cc vv} {q :: Model @j @v dd ww}. Context p -> Context q
type family Reindex g where
  Reindex '[] = '[]
  Reindex ('(n, a) ': g) = '(n, F (V a)) ': Reindex g

type Wires :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv). Context p -> Ctx v
type Wires g = Reindex g

type Atoms :: forall {v} {j} {dd} {ww} {q :: Model @j @v dd ww}. Ctx v -> Context q
type Atoms g = Reindex g

-- | A single bound port.
type Local d a = '[ '(d, a)]

-- | Tensor the ports in id order, with the newest input on the right and newest
-- output on the left. Singletons need no unitor.
type Env :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Ports p s -> Target v c s
type family Env g where
  Env '[] = Unit
  Env '[ '(n, a)] = Interp a
  Env ('(n, a :: SYN p P) ': g) = Env g ** V a
  Env ('(n, b :: SYN p N) ': g) = C b ** Env g

-- | An id above every variable in the context, with a default for the empty context.
type NextId :: Nat -> Context p -> Nat
type family NextId d g where
  NextId d '[] = d
  NextId d ('(n, a) ': g) = n + 1

-- | Exchange inputs and outputs, preserving ids and rotating each formula.
type Mirrored :: forall {c} {k} {cc} {vv} {p :: Model @c @k cc vv} {s}. Ports p s -> Ports (OpModel p) (Flip s)
type family Mirrored g where
  Mirrored '[] = '[]
  Mirrored ('(n, a) ': g) = '(n, OpSyn a) ': Mirrored g

-- A known nonempty context exposes the head formula and its tail.
type family KnownPorts (g :: Ports p s) :: Constraint where
  KnownPorts '[] = ()
  KnownPorts ('(n, a) ': g) = (KnownObj a, KnownCtx g)

-- | A context that is known to be empty or not, all the way down.
type KnownCtx :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ports p s -> Constraint
class (KnownPorts g) => KnownCtx @(p :: Model @c @k cc vv) (g :: Ports p s) where
  -- | Case analysis on the context, which is what lets @'Env' ('(n, a) ': g)@ reduce.
  ctxCase :: ((g ~ '[]) => r) -> (forall n a g'. (g ~ ('(n, a) ': g')) => r) -> r

  -- | Mirroring reverses the tensor order and preserves the port ids.
  withMirror
    :: (Mirrorable k c s)
    => ((KnownCtx (Mirrored g), Env (Mirrored g) ~~ Rot (Env g)) => r) -> r

  -- | The tensor of a context is an object. A method rather than a function over 'ctxCase', so that
  -- at a known context it is not recursive and can be inlined.
  withCtxOb :: (Monoidal (Target k c s)) => ((Ob (Env g)) => r) -> r

instance KnownCtx @(p :: Model @c @k cc vv) '[] where
  {-# INLINE ctxCase #-}
  {-# INLINE withMirror #-}
  {-# INLINE withCtxOb #-}
  ctxCase e _ = e
  withMirror r = r
  withCtxOb r = r

instance (KnownObj (a :: SYN p P), KnownCtx g) => KnownCtx @p ('(n, a) ': g) where
  {-# INLINE ctxCase #-}
  {-# INLINE withMirror #-}
  {-# INLINE withCtxOb #-}
  ctxCase _ c = c
  withMirror r = withOpSyn @p @a (withMirror @p @g (ctxCase @p @g r r))
  withCtxOb r =
    ctxCase @p @g (withSynOb @p @a r) (withCtxOb @p @g (withSynOb @p @a (withOb2 @_ @(Env g) @(Interp a) r)))

instance (KnownObj (a :: SYN p N), KnownCtx g) => KnownCtx @p ('(n, a) ': g) where
  {-# INLINE ctxCase #-}
  {-# INLINE withMirror #-}
  {-# INLINE withCtxOb #-}
  ctxCase _ c = c
  withMirror r = withOpSyn @p @a (withMirror @p @g (ctxCase @p @g r r))
  withCtxOb r =
    ctxCase @p @g (withSynOb @p @a r) (withCtxOb @p @g (withSynOb @p @a (withOb2 @_ @(Interp a) @(Env g) r)))

-- | The identity on the tensor of a context.
{-# INLINE ctxOb #-}
ctxOb
  :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv) (g :: Ports p s)
   . (Monoidal (Target k c s), KnownCtx g) => Obj (Env g)
ctxOb = withCtxOb @p @g (obj @(Env g))

-- | Append an input to its context.
{-# INLINE snoc #-}
snoc
  :: forall {k} {c} {cc} {vv} (p :: Model @c @k cc vv) n (a :: SYN p P) g
   . (Monoidal k, KnownObj a, KnownCtx g) => Env g ** Interp a ~> Env ('(n, a) ': g)
snoc = ctxCase @p @g (withSynOb @p @a leftUnitor) (ctxOb @p @('(n, a) ': g))

-- | Prepend an output to its context.
{-# INLINE cons #-}
cons
  :: forall {k} {c} {cc} {vv} (p :: Model @c @k cc vv) n (a :: SYN p N) g
   . (Monoidal c, KnownObj a, KnownCtx g) => Interp a ** Env g ~> Env ('(n, a) ': g)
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
  :: forall {k} {c} {cc} {vv} (p :: Model @c @k cc vv) n (a :: SYN p P) g
   . (Monoidal k, KnownObj a, KnownCtx g) => Env ('(n, a) ': g) ~> Env g ** Interp a
unsnoc = ctxCase @p @g (withSynOb @p @a leftUnitorInv) (ctxOb @p @('(n, a) ': g))

-- | Inverse of 'cons'.
{-# INLINE uncons #-}
uncons
  :: forall {k} {c} {cc} {vv} (p :: Model @c @k cc vv) n (a :: SYN p N) g
   . (Monoidal c, KnownObj a, KnownCtx g) => Env ('(n, a) ': g) ~> Interp a ** Env g
uncons = ctxCase @p @g (withSynOb @p @a rightUnitorInv) (ctxOb @p @('(n, a) ': g))

-- | Split a context into two. A shared input is copied using its
-- cocommutative comonoid. Output contexts must be disjoint.
type Merge :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => Merge @(p :: Model @c @k cc vv) g1 g2 where
  merge :: Env (Union g1 g2) ~> Env g1 ** Env g2

-- Both empty cases reduce even when the other context is abstract.
-- Mirroring swaps the two, so neither should need to see the other head.
type family Mergeable (g :: Ports p s) (h :: Ports p s) :: Constraint where
  Mergeable '[] h = ()
  Mergeable g '[] = ()
  Mergeable ('(n, a) ': g) ('(m, b) ': h) = MergeBy (CmpNat n m) ('(n, a) ': g) ('(m, b) ': h)

instance
  (Monoidal (Target k c s), KnownCtx g, KnownCtx h, Mergeable g h)
  => Merge @(p :: Model @c @k cc vv) (g :: Ports p s) h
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
type MergeBy :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ordering -> Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => MergeBy @(p :: Model @c @k cc vv) o g1 g2 where
  mergeBy :: Env (UnionBy o g1 g2) ~> Env g1 ** Env g2

-- The union of two non-empty contexts is not empty, so its tensor splits off the newest variable
-- as is, which the equality says for GHC. If the newest variable is alone on its side, merging is
-- one swap or nothing.
instance
  ( Monoidal c
  , Merge g1 ('(m, b) ': g2)
  , KnownObj (a :: SYN (p :: Model @c @k cc vv) N)
  , Env ('(n, a) ': Union g1 ('(m, b) ': g2)) ~ (Interp a ** Env (Union g1 ('(m, b) ': g2)))
  )
  => MergeBy @p GT ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE mergeBy #-}
  mergeBy =
    ctxCase @p @g1
      (ctxOb @p @('(n, a) ': '(m, b) ': g2))
      ( associatorInv' (synOb @p @a) (ctxOb @p @g1) (ctxOb @p @('(m, b) ': g2))
          . (synOb @p @a M.** merge @p @g1 @('(m, b) ': g2))
      )

instance
  ( Monoidal k
  , Merge ('(n, a) ': g1) g2
  , KnownObj (b :: SYN (p :: Model @c @k cc vv) P)
  , Env ('(m, b) ': Union ('(n, a) ': g1) g2) ~ (Env (Union ('(n, a) ': g1) g2) ** Interp b)
  )
  => MergeBy @p LT ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE mergeBy #-}
  mergeBy =
    ctxCase @p @g2
      (ctxOb @p @('(m, b) ': '(n, a) ': g1))
      ( associator' (ctxOb @p @('(n, a) ': g1)) (ctxOb @p @g2) (synOb @p @b)
          . (merge @p @('(n, a) ': g1) @g2 M.** synOb @p @b)
      )

instance
  (SymMonoidal c, KnownCtx g, KnownCtx h, MergeBy @p GT h g, UnionBy LT g h ~ UnionBy GT h g)
  => MergeBy @(p :: Model @c @k cc vv) LT (g :: Ports p N) h
  where
  {-# INLINE mergeBy #-}
  mergeBy = withCtxOb @p @g (withCtxOb @p @h (swap @c @(Env h) @(Env g) . mergeBy @p @GT @h @g))

instance
  (SymMonoidal k, KnownCtx g, KnownCtx h, MergeBy @p LT h g, UnionBy GT g h ~ UnionBy LT h g)
  => MergeBy @(p :: Model @c @k cc vv) GT (g :: Ports p P) h
  where
  {-# INLINE mergeBy #-}
  mergeBy = withCtxOb @p @g (withCtxOb @p @h (swap @k @(Env h) @(Env g) . mergeBy @p @LT @h @g))

-- | A variable both contexts have is copied, one copy for each side.
instance
  ( SymMonoidal k
  , CocommutativeComonoid (Interp a)
  , KnownObj (a :: SYN (p :: Model @c @k cc vv) P)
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
type Unmerge :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => Unmerge @(p :: Model @c @k cc vv) g1 g2 where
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
  , (KnownCtx x, KnownCtx y) => Merge @q x y
  , Union x y ~~ Mirrored (Union g h)
  , Mirrorable k c s
  )
  => Unmerge @(p :: Model @c @k cc vv) (g :: Ports p s) h
  where
  {-# INLINE unmerge #-}
  unmerge =
    withMirror @p @g
      ( withMirror @p @h
          ( withMirror @p @(Union g h)
              (unRotArrow (merge @q @x @y))
          )
      )

-- | An alternative may use only a subset of the available ports.
-- Discard unused inputs before the branch, or fill unused outputs after it.
type Thin :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ports p s -> Ports p s -> Constraint
class (KnownCtx g, KnownCtx h) => Thin @p g h where
  thin :: Weakening g h

type Weakening :: Ports p s -> Ports p s -> Type
type family Weakening g h where
  Weakening (g :: Context p) h = Env g ~> Env h
  Weakening (g :: CoContext p) h = Env h ~> Env g

instance (Monoidal k) => Thin @(p :: Model @c @k cc vv) ('[] :: Context p) '[] where
  {-# INLINE thin #-}
  thin = obj @(Unit :: k)

instance (Monoidal c) => Thin @(p :: Model @c @k cc vv) ('[] :: CoContext p) '[] where
  {-# INLINE thin #-}
  thin = obj @(Unit :: c)

-- Binding a wire permits an embedded F (V a). Two branches using the
-- same id, however, must agree on its formula.
type SamePort :: Nat -> SYN p s -> Ports p s -> Constraint
type family SamePort n a h where
  SamePort n a ('(n, b) ': h) = a ~ b
  SamePort n a h = ()

instance
  (Monoidal k, KnownObj a, KnownCtx h, SamePort n a h, BindVar n a h r, Thin g r)
  => Thin @(p :: Model @c @k cc vv) ('(n, a) ': g :: Context p) h
  where
  {-# INLINE thin #-}
  thin = bindVar @p @n @a @h @r . (thin @p @g @r M.** synOb @p @a) . unsnoc @p @n @a @g

instance
  (Monoidal c, KnownObj a, KnownCtx h, BindVar n a h r, Thin g r)
  => Thin @(p :: Model @c @k cc vv) ('(n, a) ': g :: CoContext p) h
  where
  {-# INLINE thin #-}
  thin = cons @p @n @a @g . (synOb @p @a M.** thin @p @g @r) . bindVar @p @n @a @h @r

-- | A binding supplies a value to the body or receives a computation
-- from it. The newest input is on the right, the newest output on the left.
type Binding :: SYN p s -> Ports p s -> Ports p s -> Type
type family Binding a g r where
  Binding (a :: SYN p P) g r = Env r ** V a ~> Env g
  Binding (b :: SYN p N) g r = Env g ~> C b ** Env r

-- | Remove the newest id from the body context when used. When unused,
-- discard its input or introduce its output. The dependency computes
-- the remaining context in one comparison, just as for SMC patterns.
type BindVar
  :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Nat -> SYN p s -> Ports p s -> Ports p s -> Constraint
class (KnownCtx r) => BindVar @p n a g r | n g -> r where
  bindVar :: Binding a g r

instance (BindVarBy @p GT n a '[] '[]) => BindVar @p n a '[] '[] where
  {-# INLINE bindVar #-}
  bindVar = bindVarBy @p @GT @n @a @'[] @'[]

instance
  (KnownCtx r, BindVarBy @p (CmpNat n m) n a ('(m, b) ': g) r)
  => BindVar @p n a ('(m, b) ': g) r
  where
  {-# INLINE bindVar #-}
  bindVar = bindVarBy @p @(CmpNat n m) @n @a @('(m, b) ': g) @r

type BindVarBy
  :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv)
   . Ordering -> Nat -> SYN p s -> Ports p s -> Ports p s -> Constraint
class BindVarBy @p o n a g r | o n g -> r where
  bindVarBy :: Binding a g r

-- A wire may have embedded the variable as F (V a). Its id
-- and interpreted object must still agree with the binder.
instance
  (Monoidal k, KnownObj (b :: SYN (p :: Model @c @k cc vv) P), V a ~ V b, KnownCtx g)
  => BindVarBy @p EQ n a ('(m, b) ': g) g
  where
  {-# INLINE bindVarBy #-}
  bindVarBy = snoc @p @m @b @g

instance
  (Monoidal c, KnownObj (b :: SYN (p :: Model @c @k cc vv) N), a ~ b, KnownCtx g)
  => BindVarBy @p EQ n a ('(m, b) ': g) g
  where
  {-# INLINE bindVarBy #-}
  bindVarBy = uncons @p @m @b @g

instance
  (Comonoid (V a), KnownCtx g)
  => BindVarBy @p GT n (a :: SYN (p :: Model @c @k cc vv) P) g g
  where
  {-# INLINE bindVarBy #-}
  bindVarBy = withCtxOb @p @g (rightUnitorWith @(Env g) (counit @(V a)))

instance
  (Monoid (C b), KnownCtx g)
  => BindVarBy @p GT n (b :: SYN (p :: Model @c @k cc vv) N) g g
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
