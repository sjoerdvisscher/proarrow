{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": the contexts of terms, and the operations on them that
-- reorder, copy and discard variables. It exports everything, also what the public module keeps
-- hidden.
module Proarrow.Tools.SMC.Internal.Context where

import Data.Kind (Constraint, Type)
import GHC.TypeNats (CmpNat, Nat, type (+))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , SymMonoidal (..)
  , associator'
  , associatorInv'
  , rightUnitorInvWith
  , rightUnitorWith
  , swapInner
  )
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Core (CategoryOf (..), Promonad (..), obj)
import Proarrow.Monoid (CocommutativeComonoid, CommutativeMonoid, Comonoid (..), Monoid (..))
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

-- | Tensor the ports in id order, newest on the right. A singleton
-- needs no unitor, so a variable is the identity.
type Env :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Ports p s -> Target v c s
type family Env g where
  Env '[] = Unit
  Env '[ '(n, a)] = Interp a
  Env ('(n, a) ': g) = Env g ** Interp a

-- | An id above every variable in the context, with a default for the empty context.
type NextId :: Nat -> Context p -> Nat
type family NextId d g where
  NextId d '[] = d
  NextId d ('(n, a) ': g) = n + 1

-- | A context that is known to be empty or not, all the way down.
type KnownCtx :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ports p s -> Constraint
class KnownCtx @(p :: Model @c @k cc vv) (g :: Ports p s) where
  -- | Case analysis on the context, which is what lets @'Env' ('(n, a) ': g)@ reduce.
  ctxCase :: ((g ~ '[]) => r) -> (forall n a g'. (g ~ ('(n, a) ': g'), KnownObj a, KnownCtx g') => r) -> r

  -- | The tensor of a context is an object. A method rather than a function over 'ctxCase', so that
  -- at a known context it is not recursive and can be inlined.
  withCtxOb :: (Monoidal (Target k c s)) => ((Ob (Env g)) => r) -> r

instance KnownCtx @(p :: Model @c @k cc vv) '[] where
  {-# INLINE ctxCase #-}
  {-# INLINE withCtxOb #-}
  ctxCase e _ = e
  withCtxOb r = r

instance (KnownObj a, KnownCtx g) => KnownCtx @p ('(n, a) ': g) where
  {-# INLINE ctxCase #-}
  {-# INLINE withCtxOb #-}
  ctxCase _ c = c
  withCtxOb r =
    ctxCase @p @g (withSynOb @p @a r) (withCtxOb @p @g (withSynOb @p @a (withOb2 @_ @(Env g) @(Interp a) r)))

-- | The identity on the tensor of a context.
{-# INLINE ctxOb #-}
ctxOb
  :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv) (g :: Ports p s)
   . (Monoidal (Target k c s), KnownCtx g) => Obj (Env g)
ctxOb = withCtxOb @p @g (obj @(Env g))

-- | A new variable on the right of a context: a unitor if the context was empty, and nothing
-- otherwise.
{-# INLINE snoc #-}
snoc
  :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv) n (a :: SYN p s) g
   . (Monoidal (Target k c s), KnownObj a, KnownCtx g) => Env g ** Interp a ~> Env ('(n, a) ': g)
snoc = ctxCase @p @g (withSynOb @p @a leftUnitor) (ctxOb @p @('(n, a) ': g))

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
  :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv) n (a :: SYN p s) g
   . (Monoidal (Target k c s), KnownObj a, KnownCtx g) => Env ('(n, a) ': g) ~> Env g ** Interp a
unsnoc = ctxCase @p @g (withSynOb @p @a leftUnitorInv) (ctxOb @p @('(n, a) ': g))

-- | Split a context into two. A shared input is copied using its
-- cocommutative comonoid. Output contexts must be disjoint.
type Merge :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => Merge @(p :: Model @c @k cc vv) g1 g2 where
  merge :: Env (Union g1 g2) ~> Env g1 ** Env g2

instance (Monoidal (Target k c s), KnownCtx g2) => Merge @(p :: Model @c @k cc vv) '[] (g2 :: Ports p s) where
  {-# INLINE merge #-}
  merge = withCtxOb @p @g2 leftUnitorInv

instance (Monoidal (Target k c s), KnownCtx ('(n, a) ': g1 :: Ports p s)) => Merge @(p :: Model @c @k cc vv) ('(n, a) ': g1) '[] where
  {-# INLINE merge #-}
  merge = withCtxOb @p @('(n, a) ': g1) rightUnitorInv

instance
  ( Monoidal (Target k c s)
  , KnownObj a
  , KnownObj b
  , KnownCtx g1
  , KnownCtx g2
  , MergeBy @p (CmpNat n m) ('(n, a) ': g1 :: Ports (p :: Model @c @k cc vv) s) ('(m, b) ': g2)
  )
  => Merge @(p :: Model @c @k cc vv) ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE merge #-}
  merge = mergeBy @p @(CmpNat n m) @('(n, a) ': g1) @('(m, b) ': g2)

-- | 'merge' for two non-empty contexts, by which of the two has the larger head id.
type MergeBy :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ordering -> Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => MergeBy @(p :: Model @c @k cc vv) o g1 g2 where
  mergeBy :: Env (UnionBy o g1 g2) ~> Env g1 ** Env g2

-- The union of two non-empty contexts is not empty, so its tensor splits off the newest variable
-- as is, which the equality says for GHC. If the newest variable is alone on its side, merging is
-- one swap or nothing.
instance
  ( SymMonoidal (Target k c s)
  , Merge g1 ('(m, b) ': g2)
  , KnownObj (a :: SYN (p :: Model @c @k cc vv) s)
  , Env ('(n, a) ': Union g1 ('(m, b) ': g2)) ~ (Env (Union g1 ('(m, b) ': g2)) ** Interp a)
  )
  => MergeBy @p GT ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE mergeBy #-}
  mergeBy =
    withCtxOb @p @('(m, b) ': g2)
      ( withSynOb @p @a
          ( ctxCase @p @g1
              (swap @(Target k c s) @(Env ('(m, b) ': g2)) @(Interp a))
              ( associatorInv' (ctxOb @p @g1) (synOb @p @a) (ctxOb @p @('(m, b) ': g2))
                  . (ctxOb @p @g1 M.** swap @(Target k c s) @(Env ('(m, b) ': g2)) @(Interp a))
                  . associator' (ctxOb @p @g1) (ctxOb @p @('(m, b) ': g2)) (synOb @p @a)
                  . (merge @p @g1 @('(m, b) ': g2) M.** synOb @p @a)
              )
          )
      )

instance
  ( Monoidal (Target k c s)
  , Merge ('(n, a) ': g1) g2
  , KnownObj (b :: SYN (p :: Model @c @k cc vv) s)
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

instance (Monoidal (Target k c s), KnownCtx g2) => Unmerge @(p :: Model @c @k cc vv) '[] (g2 :: Ports p s) where
  {-# INLINE unmerge #-}
  unmerge = withCtxOb @p @g2 leftUnitor

instance
  (Monoidal (Target k c s), KnownCtx ('(n, a) ': g1 :: Ports p s))
  => Unmerge @(p :: Model @c @k cc vv) ('(n, a) ': g1) '[]
  where
  {-# INLINE unmerge #-}
  unmerge = withCtxOb @p @('(n, a) ': g1) rightUnitor

instance
  ( Monoidal (Target k c s)
  , KnownObj a
  , KnownObj b
  , KnownCtx g1
  , KnownCtx g2
  , UnmergeBy @p (CmpNat n m) ('(n, a) ': g1 :: Ports (p :: Model @c @k cc vv) s) ('(m, b) ': g2)
  )
  => Unmerge @(p :: Model @c @k cc vv) ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE unmerge #-}
  unmerge = unmergeBy @p @(CmpNat n m) @('(n, a) ': g1) @('(m, b) ': g2)

-- | 'unmerge' for two non-empty contexts, by which of the two has the larger head id.
type UnmergeBy
  :: forall {k} {c} {s} {cc} {vv} (p :: Model @c @k cc vv). Ordering -> Ports p s -> Ports p s -> Constraint
class (KnownCtx g1, KnownCtx g2) => UnmergeBy @(p :: Model @c @k cc vv) o g1 g2 where
  unmergeBy :: Env g1 ** Env g2 ~> Env (UnionBy o g1 g2)

instance
  ( SymMonoidal (Target k c s)
  , Unmerge g1 ('(m, b) ': g2)
  , KnownObj (a :: SYN (p :: Model @c @k cc vv) s)
  , Env ('(n, a) ': Union g1 ('(m, b) ': g2)) ~ (Env (Union g1 ('(m, b) ': g2)) ** Interp a)
  )
  => UnmergeBy @p GT ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE unmergeBy #-}
  unmergeBy =
    withCtxOb @p @('(m, b) ': g2)
      ( withSynOb @p @a
          ( ctxCase @p @g1
              (swap @(Target k c s) @(Interp a) @(Env ('(m, b) ': g2)))
              ( (unmerge @p @g1 @('(m, b) ': g2) M.** synOb @p @a)
                  . associatorInv' (ctxOb @p @g1) (ctxOb @p @('(m, b) ': g2)) (synOb @p @a)
                  . (ctxOb @p @g1 M.** swap @(Target k c s) @(Interp a) @(Env ('(m, b) ': g2)))
                  . associator' (ctxOb @p @g1) (synOb @p @a) (ctxOb @p @('(m, b) ': g2))
              )
          )
      )

instance
  ( Monoidal (Target k c s)
  , Unmerge ('(n, a) ': g1) g2
  , KnownObj (b :: SYN (p :: Model @c @k cc vv) s)
  , Env ('(m, b) ': Union ('(n, a) ': g1) g2) ~ (Env (Union ('(n, a) ': g1) g2) ** Interp b)
  )
  => UnmergeBy @p LT ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE unmergeBy #-}
  unmergeBy =
    ctxCase @p @g2
      (ctxOb @p @('(m, b) ': '(n, a) ': g1))
      ( (unmerge @p @('(n, a) ': g1) @g2 M.** synOb @p @b)
          . associatorInv' (ctxOb @p @('(n, a) ': g1)) (ctxOb @p @g2) (synOb @p @b)
      )

-- Only outputs may coincide in this direction.
instance
  ( CommutativeMonoid (C a)
  , KnownObj (a :: SYN (p :: Model @c @k cc vv) N)
  , a ~ b
  , Unmerge g1 g2
  , KnownCtx (Union g1 g2)
  )
  => UnmergeBy @p EQ ('(n, a) ': g1) ('(m, b) ': g2)
  where
  {-# INLINE unmergeBy #-}
  unmergeBy = ctxCase @p @g1 (ctxCase @p @g2 (mappend @(C a)) withRest) withRest
    where
      withRest :: Env ('(n, a) ': g1) ** Env ('(m, b) ': g2) ~> Env ('(n, a) ': Union g1 g2)
      withRest =
        withCtxOb @p @g1
          ( withCtxOb @p @g2
              ( withSynOb @p @a
                  ( snoc @p @n @a @(Union g1 g2)
                      . (unmerge @p @g1 @g2 M.** mappend @(C a))
                      . swapInner @(Env g1) @(C a) @(Env g2) @(C a)
                      . (unsnoc @p @n @a @g1 M.** unsnoc @p @m @a @g2)
                  )
              )
          )

-- | Keep the variables of @g@ that @h@ has and discard the others, for an alternative of the
-- additives that does not use all the variables of the other. Every variable of @h@ must be in
-- @g@.
type Thin :: forall {k} {c} {cc} {vv} (p :: Model @c @k cc vv). Context p -> Context p -> Constraint
class (KnownCtx g, KnownCtx h) => Thin @(p :: Model @c @k cc vv) g h where
  thin :: Env g ~> Env h

instance (Monoidal k) => Thin @(p :: Model @c @k cc vv) '[] '[] where
  {-# INLINE thin #-}
  thin = obj @(Unit :: k)

instance (Monoidal k, Comonoid (V a), KnownObj a, Thin g '[]) => Thin @(p :: Model @c @k cc vv) ('(n, a) ': g) '[] where
  {-# INLINE thin #-}
  thin = leftUnitor @k @Unit . (thin @p @g @'[] M.** counit @(V a)) . unsnoc @p @n @a @g

instance
  ( KnownObj a
  , KnownObj b
  , KnownCtx g
  , KnownCtx h
  , ThinBy @p (CmpNat n m) ('(n, a) ': g) ('(m, b) ': h)
  )
  => Thin @(p :: Model @c @k cc vv) ('(n, a) ': g) ('(m, b) ': h)
  where
  {-# INLINE thin #-}
  thin = thinBy @p @(CmpNat n m) @('(n, a) ': g) @('(m, b) ': h)

-- | 'thin' for two non-empty contexts, by which of the two has the larger head id.
type ThinBy :: forall {k} {c} {cc} {vv} (p :: Model @c @k cc vv). Ordering -> Context p -> Context p -> Constraint
class (KnownCtx g, KnownCtx h) => ThinBy @(p :: Model @c @k cc vv) o g h where
  thinBy :: Env g ~> Env h

instance (Monoidal k, KnownObj a, a ~ b, Thin g h) => ThinBy @(p :: Model @c @k cc vv) EQ ('(n, a) ': g) ('(m, b) ': h) where
  {-# INLINE thinBy #-}
  thinBy = withSynOb @p @a (snoc @p @m @a @h . (thin @p @g @h M.** synOb @p @a) . unsnoc @p @n @a @g)

instance
  (Monoidal k, Comonoid (V a), KnownObj (a :: SYN (p :: Model @c @k cc vv) P), Thin g ('(m, b) ': h))
  => ThinBy @p GT ('(n, a) ': g) ('(m, b) ': h)
  where
  {-# INLINE thinBy #-}
  thinBy =
    withCtxOb @p @('(m, b) ': h)
      (rightUnitor . (thin @p @g @('(m, b) ': h) M.** counit @(V a)) . unsnoc @p @n @a @g)

-- | A binding supplies a value to the body or receives a computation
-- from it. The bound port is the newest, on the right of the tensor.
type Binding :: SYN p s -> Ports p s -> Ports p s -> Type
type family Binding a g r where
  Binding (a :: SYN p P) g r = Env r ** V a ~> Env g
  Binding (b :: SYN p N) g r = Env g ~> Env r ** C b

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
  bindVarBy = unsnoc @p @m @b @g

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
  bindVarBy = withCtxOb @p @g (rightUnitorInvWith @(Env g) (mempty @(C b)))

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
