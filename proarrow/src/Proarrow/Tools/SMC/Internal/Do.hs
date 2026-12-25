{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": @do@ notation, including @rec@ blocks. It exports
-- everything, also what the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Do where

import Data.Kind (Constraint, Type)

import GHC.TypeNats (Nat)
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal, Tensor)
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.IsoMix (IsoMix)
import Proarrow.Category.Monoidal.Rev (RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..), Strong, first', second')
import Proarrow.Core (CAT, CategoryOf (Ob), Profunctor (..), Promonad (..), type (+->))
import Proarrow.Profunctor.Instance.Restricted (Plain, Restricted)
import Prelude (type (~))
import Prelude qualified as P

import Proarrow.Category.Monoidal.Cut (NegativeCut, PositiveCut)
import Proarrow.Profunctor.Corepresentable (Corepresentable)
import Proarrow.Profunctor.Instance.Induced (Coinduced, Induced)
import Proarrow.Profunctor.Representable (Representable)
import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Dialogue (mix)
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Sequent
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

-- Merge the captured inputs of a continuation with the inputs of its argument.
{-# INLINE mergeInputs #-}
mergeInputs
  :: forall {v} {c} {j} {cc} {vv} (p :: Model @c @v cc vv) (r :: Context p) g (q :: j +-> v) b
   . (Monoidal v, Profunctor q, Merge r g)
  => ((Ob (Env r)) => q (Env r ** Env g) b)
  -> q (Env (Union r g)) b
mergeInputs f = withCtxOb @p @r (lmap (merge @p @r @g) f)

-- Do notation

-- | A bind in a @do@ block: a term, constant or tuple taken apart by a pattern, or the variables
-- of a @rec@ block.
type Bind :: Type -> Type -> Type -> Type -> Constraint
class Bind m t cont r where
  -- | Bind the right hand side to the pattern of the continuation.
  (>>=) :: m -> (t -> cont) -> r

-- Mark a focus for a cut in do notation. An ordinary expression can
-- also be bound without opening a command.
newtype Selected t = Selected t
{-# INLINE output #-}
output :: Out p depth g d (Up a) -> Selected (Out p depth g d (Up a))
output = Selected
{-# INLINE input #-}
input :: In p depth h e (Dn b) -> Selected (In p depth h e (Dn b))
input = Selected

produce
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) {depth} {t} {g :: Context p} {ds} {d}
   . (Profunctor (Arrow p P N), Monoidal c, KnownObj (Up a), KnownCtx d, Match depth (Up a) t ds d)
  => (t -> Sequent p (Next depth t) g ds)
  -> Selected (Out p depth g d (Up a))
{-# INLINE produce #-}
produce body = output (mu @(Up a) body)

consume
  :: forall {v} {c} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p N) {depth} {t} {hs} {h} {e :: CoContext p}
   . (Monoidal v, KnownObj (Dn b), KnownCtx h, Match depth (Dn b) t hs h, Profunctor (Arrow p P N))
  => (t -> Sequent p (Next depth t) hs e)
  -> Selected (In p depth h e (Dn b))
{-# INLINE consume #-}
consume body = input (muTilde @(Dn b) body)

instance
  ( PositiveCut (Restricted p)
  , Wiring p g d h e
  , KnownObj a
  , Match depth a pat hs h
  , cont ~ Sequent p (Next depth pat) hs e
  , r ~ Sequent p depth (Union h g) (Union e d)
  )
  => Bind (Selected (Out p depth g d (Up a))) pat cont r
  where
  Selected f >>= body = cutPositive @p @depth @g @d @h @e f (muTilde @a body)

instance
  ( NegativeCut (Restricted p)
  , Wiring p g d h e
  , KnownObj b
  , Match depth b pat ds d
  , cont ~ Sequent p (Next depth pat) g ds
  , r ~ Sequent p depth (Union h g) (Union e d)
  )
  => Bind (Selected (In p depth h e (Dn b))) pat cont r
  where
  Selected k >>= body = cutNegative @p @depth @g @d @h @e (mu @b body) k

-- Select the binder from the formula before inferring the continuation.
type ExprBind p d g a t r h b rest =
  ( Match d a t h rest
  , Merge rest g
  , r ~ Expr @p d (Union rest g) b
  )

-- Pass a unit statement on the left of the remaining context. Moving it
-- to the right as a pattern argument introduces a swap across a cap.
instance
  {-# OVERLAPPING #-}
  ( Strong RightTensor vv
  , Monoidal v
  , Merge g h
  , ToExpr cont d h (b :: SYN (p :: Model @c @v cc vv) s)
  , Profunctor p
  , Profunctor (Arrow p P s)
  , r ~ Expr @p d (Union g h) b
  )
  => Bind (Expr @p d g (I :: SYN (p :: Model @c @v cc vv) P)) () cont r
  where
  {-# INLINE (>>=) #-}
  Sequent u >>= body = case assemble @p @P @d (body ()) of
    Judged f ->
      let inputs = first' @(Env h) u \\ f
      in Judged (lmap (merge @p @g @h) (compose (Value (rmap (leftUnitor @v @(Env h)) inputs)) f)) \\ f

-- Substitution acts on the inputs of either kind of body.
instance
  ( ExprBind p d g a t r h (b :: SYN (p :: Model @c @v cc vv) s) rest
  , ToExpr cont (Next d t) h b
  , Strong Tensor vv
  , Monoidal v
  , Profunctor p
  , Profunctor (Arrow p P s)
  )
  => Bind (Expr @p d g (a :: SYN (p :: Model @c @v cc vv) P)) t cont r
  where
  (Sequent x) >>= body =
    let k = boundExpr @p @d @rest @a @b @t @h body
    in Judged (mergeInputs @p @rest @g (compose (Value (second' @(Env rest) x)) k))

-- The shift belongs to p. Restrict its induced promonad only after
-- forming the computation, so neither endpoint adds another shift.
induce
  :: forall p d g a
   . (Corepresentable p, KnownObj a)
  => Monadic @p d g a -> Restricted (Induced p) (Env g) (V a)
induce (Sequent m) = withSynOb @p @a (induceAt @p @(V a) m)

coinduce
  :: forall p d delta b
   . (Representable p, KnownObj b)
  => Coexpr @p d delta (Dn b) -> Restricted (Coinduced p) (C b) (Env delta)
coinduce (Sequent k) = withSynOb @p @b (coinduceAt @p @(C b) k)

-- Carry the captured inputs through the computation. A positive cut
-- supplies this strength by taking the residual output to be the unit.
instance
  ( ExprBind p d g a t r h (b :: SYN (p :: Model @c @v cc vv) N) rest
  , ToComputation p P (Next d t) cont result (Expr @p (Next d t) h b)
  , Corepresentable p
  , Promonad vv
  , Promonad cc
  , Strong Tensor (Restricted (Induced p))
  , Monoidal v
  , KnownObj a
  )
  => Bind (Monadic @p d g a) t cont r
  where
  m >>= body =
    let Command k = boundExpr @p @d @rest @a @b @t @h (toComputation @p @P @(Next d t) . body)
    in Sequent (mergeInputs @p @rest @g (thenOpen @p @(Env rest) (induce m) k))

-- The body produces the input of the bound stack. Its other outputs
-- pass on the right, so the stack's outputs precede them in the union.
type CoexprBind p d delta b t r h a rest =
  ( Match d b t h rest
  , Unmerge delta rest
  , r ~ Coexpr @p d (Union delta rest) a
  )

instance
  ( CoexprBind p d delta b t r h (a :: SYN (p :: Model @c @v cc vv) s) rest
  , Assemble p N (Next d t) cont (Coexpr @p (Next d t) h a)
  , Strong RightTensor cc
  , Monoidal c
  , Profunctor p
  , Profunctor (Arrow p s N)
  )
  => Bind (Coexpr @p d delta (b :: SYN (p :: Model @c @v cc vv) N)) t cont r
  where
  Sequent k >>= body =
    withCtxOb @p @rest P.$
      let f = boundCoexpr @p @d @rest @b @a @t @h body
      in Judged (rmap (unmerge @p @delta @rest) (compose f (Stack (first' @(Env rest) k))))

-- Cobinding composes in the coinduced promonad. As for monadic
-- binding, carry the captured ports before composing the commands.
instance
  ( CoexprBind p d delta b t r h (a :: SYN (p :: Model @c @v cc vv) P) rest
  , ToComputation p N (Next d t) cont result (Coexpr @p (Next d t) h a)
  , Representable p
  , Promonad vv
  , Promonad cc
  , Strong RightTensor (Restricted (Coinduced p))
  , Monoidal c
  , KnownObj b
  )
  => Bind (Coexpr @p d delta (Dn b)) t cont r
  where
  k >>= body =
    withCtxOb @p @rest P.$
      let Command f = boundCoexpr @p @d @rest @b @a @t @h (toComputation @p @N @(Next d t) . body)
      in Sequent (rmap (unmerge @p @delta @rest) (beforeOpen @p @(Env rest) f (coinduce k)))

-- Infer the pattern formula on the opposite side of the shift. Preserve
-- tensor structure even when the underlying tensor is not injective.
-- Reindex only when the whole shifted object agrees with the original.
class (Interp m ~ Interp (Shift a :: SYN p s)) => Returns (m :: SYN p s) (a :: SYN p (Flip s))
instance (a ~ b) => Returns (Shift b) a
instance
  (Interp (m :** n) ~ Interp (Shift a :: SYN p s), a ~ (x :** y), Returns m x, Returns n y)
  => Returns (m :** n :: SYN p s) a
instance {-# OVERLAPPABLE #-} (a ~ Atom x, Interp m ~ Interp (Shift a :: SYN p s)) => Returns (m :: SYN p s) a

instance
  {-# OVERLAPPABLE #-}
  (Returns m a, Bind (Monadic @p d g a) t cont r)
  => Bind (Expr @p d g (m :: SYN p N)) t cont r
  where
  {-# INLINE (>>=) #-}
  x >>= k = (reindexTerm x :: Monadic @p d g a) >>= k

instance
  {-# OVERLAPPABLE #-}
  (Returns m b, Bind (Coexpr @p d delta (Dn b)) t cont r)
  => Bind (Coexpr @p d delta (m :: SYN p P)) t cont r
  where
  {-# INLINE (>>=) #-}
  x >>= k = (reindexTerm x :: Coexpr @p d delta (Dn b)) >>= k

-- Only the dialogue pole with IsoMix can close a negative unit as a value.
instance
  (IsoMix k, Bind (Expr d g (I :: SYN (Plain (Pole @k)) P)) () cont r)
  => Bind (Expr @(Plain (Pole @k)) d g Bottom) () cont r
  where
  {-# INLINE (>>=) #-}
  m >>= k = mix m >>= k

infixl 1 >>

-- The unit pattern needs no comonoid. It can also close a command
-- or run a computation returning the unit.
type StatementPattern :: Type -> Type -> Type
type family StatementPattern m variable where
  StatementPattern (Expr @(Plain Pole) d g Bottom) _ = ()
  StatementPattern (Monadic @p d g I) _ = ()
  StatementPattern (Expr @p d g (I :: SYN (p :: Model @c @v cc vv) P)) _ = ()
  StatementPattern (Monadic @p d g a) _ = Expr @p d (Local d a) a
  StatementPattern (Expr @p d g (a :: SYN (p :: Model @c @v cc vv) P)) _ = Expr @p d (Local d a) a
  StatementPattern _ variable = variable

-- | Sequence a statement and consume its result. A command uses the
-- isomix map. Unit terms and computations of the unit use the structural
-- unit map. Other results use their counit.
{-# INLINE (>>) #-}
(>>)
  :: forall {k} {c} {cc} {vv} (p :: Model @c @k cc vv) m d g a cont r
   . (Bind m (StatementPattern m (Expr @p d g (a :: SYN (p :: Model @c @k cc vv) P))) cont r)
  => m -> cont -> r
m >> rest = m >>= \(_ :: StatementPattern m (Expr @p d g (a :: SYN (p :: Model @c @k cc vv) P))) -> rest

-- A bare action in a bind is applied to the empty input.
instance
  {-# OVERLAPPABLE #-}
  ( a ~ C (Up (I :: SYN (p :: Model @c @v cc vv) P))
  , b ~ C (Up (F y :: SYN p P))
  , Monoidal v
  , Promonad vv
  , Corepresentable p
  , Bind (Monadic @p d '[] (F y)) t cont r
  )
  => Bind (cc a b) t cont r
  where
  {-# INLINE (>>=) #-}
  f >>= k = (f -< () :: Monadic @p d '[] (F y)) >>= k

instance
  {-# INCOHERENT #-}
  (ToExpr (x, y) d g a, Bind (Expr d g a) t cont r)
  => Bind (x, y) t cont r
  where
  {-# INLINE (>>=) #-}
  xy >>= k = (assemble @_ @P xy :: Expr d g a) >>= k

instance {-# INCOHERENT #-} (Bind ((x, y), z) t cont r) => Bind (x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (x, y, z) >>= k = ((x, y), z) >>= k

instance {-# INCOHERENT #-} (Bind ((w, x, y), z) t cont r) => Bind (w, x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (w, x, y, z) >>= k = ((w, x, y), z) >>= k

instance {-# INCOHERENT #-} (Bind ((v, w, x, y), z) t cont r) => Bind (v, w, x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (v, w, x, y, z) >>= k = ((v, w, x, y), z) >>= k

instance {-# INCOHERENT #-} (Bind ((u, v, w, x, y), z) t cont r) => Bind (u, v, w, x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (u, v, w, x, y, z) >>= k = ((u, v, w, x, y), z) >>= k

-- | Reserve the recursive variables before elaborating a nested right
-- hand side. Its local binders must not shadow the feedback variables.
-- Bind the result itself at the original depth to give it the reserved ids.
instance
  {-# INCOHERENT #-}
  ( Bind (Monadic @p d g a) t cont r'
  , r ~ Ret tt r'
  , e ~ NextId d (Vars p tt)
  )
  => Bind (Monadic @(p :: Model @j @k cc vv) e g a) t (Ret tt cont) r
  where
  {-# INLINE (>>=) #-}
  x >>= k = Ret ((reindexTerm x :: Monadic @p d g a) >>= \p -> unRet (k p))

-- | The body of a @rec@ block, tagged with the tuple of its variables. GHC's translation passes
-- that tuple to both 'return' and 'mfix', and this tag is what makes them the same.
type Ret :: Type -> Type -> Type
newtype Ret t x = Ret x

unRet :: Ret t x -> x
unRet (Ret x) = x

-- | The variables of a @rec@ block, as GHC tuples them up.
type RecVars :: forall {k} {j} {cc :: CAT j} {vv :: CAT k}. Model cc vv -> Type -> Constraint
-- The empty tuple contains no term from which to recover the category.
class RecVars p t where
  type Vars p t :: Context p
  recVars :: t

instance RecVars p () where
  type Vars p () = '[]
  {-# INLINE recVars #-}
  recVars = ()

instance (Promonad vv, Ob (V a)) => RecVars (p :: Model cc vv) (Expr @p d '[ '(n, a)] a) where
  {-# INLINE recVars #-}
  type Vars p (Expr @p d '[ '(n, a)] a) = Local n a
  recVars = Sequent id

instance (RecVars p x, RecVars p y) => RecVars p (x, y) where
  {-# INLINE recVars #-}
  type Vars p (x, y) = Union (Vars p x) (Vars p y)
  recVars = (recVars @p, recVars @p)

instance (RecVars p x, RecVars p y, RecVars p z) => RecVars p (x, y, z) where
  {-# INLINE recVars #-}
  type Vars p (x, y, z) = Union (Vars p x) (Vars p (y, z))
  recVars = (recVars @p, recVars @p, recVars @p)

instance (RecVars p x, RecVars p y, RecVars p z, RecVars p w) => RecVars p (x, y, z, w) where
  {-# INLINE recVars #-}
  type Vars p (x, y, z, w) = Union (Vars p x) (Vars p (y, z, w))
  recVars = (recVars @p, recVars @p, recVars @p, recVars @p)

instance (RecVars p x, RecVars p y, RecVars p z, RecVars p w, RecVars p v) => RecVars p (x, y, z, w, v) where
  {-# INLINE recVars #-}
  type Vars p (x, y, z, w, v) = Union (Vars p x) (Vars p (y, z, w, v))
  recVars = (recVars @p, recVars @p, recVars @p, recVars @p, recVars @p)

instance
  (RecVars p x, RecVars p y, RecVars p z, RecVars p w, RecVars p v, RecVars p u)
  => RecVars p (x, y, z, w, v, u)
  where
  {-# INLINE recVars #-}
  type Vars p (x, y, z, w, v, u) = Union (Vars p x) (Vars p (y, z, w, v, u))
  recVars = (recVars @p, recVars @p, recVars @p, recVars @p, recVars @p, recVars @p)

-- | The variables of a @rec@ block again, at a depth of their own: the rest of the block uses them
-- deeper than the block did. It is asked for both ways, so that what is known about the variables
-- on either side of the block determines the other.
type AnyDepth :: Type -> Type -> Constraint
class AnyDepth t t'

instance (t' ~ ()) => AnyDepth () t'

-- A recursive reference is a pure variable even before its binder is inferred.
instance {-# INCOHERENT #-} (t ~ Expr @p d g a, t' ~ Expr @p d' g a) => AnyDepth t t'

instance (AnyDepth x x', AnyDepth y y', t' ~ (x', y')) => AnyDepth (x, y) t'

instance (AnyDepth x x', AnyDepth y y', AnyDepth z z', t' ~ (x', y', z')) => AnyDepth (x, y, z) t'

instance (AnyDepth x x', AnyDepth y y', AnyDepth z z', AnyDepth w w', t' ~ (x', y', z', w')) => AnyDepth (x, y, z, w) t'

instance
  (AnyDepth x x', AnyDepth y y', AnyDepth z z', AnyDepth w w', AnyDepth v v', t' ~ (x', y', z', w', v'))
  => AnyDepth (x, y, z, w, v) t'

instance
  ( AnyDepth x x'
  , AnyDepth y y'
  , AnyDepth z z'
  , AnyDepth w w'
  , AnyDepth v v'
  , AnyDepth u u'
  , t' ~ (x', y', z', w', v', u')
  )
  => AnyDepth (x, y, z, w, v, u) t'

-- | The end of a @rec@ block: all its variables, as the tensor of their context.
{-# INLINE return #-}
return
  :: forall {k} {j} {cc} {vv} (p :: Model @j @k cc vv) t d
   . (Monoidal k, Corepresentable p, KnownCtx (Vars p t))
  => t -> Ret t (Monadic @p d (Vars p t) (F (Env (Vars p t))))
return _ =
  withCtxOb @p @(Vars p t) P.$
    Ret (Sequent (returnV @p @(Env (Vars p t))))

-- | A @rec@ block before tracing: its body, from its context @g@ to all its variables. Which of them
-- are fed back and which are passed on is only known with the rest of the block, see the 'Bind'
-- instance.
type Rec :: forall p -> Nat -> Type -> Context p -> Type
newtype Rec p d t g = Rec (Monadic @p d g (F (Env (Vars p t))))

-- | The body of a @rec@ block, to be traced by the bind after it.
{-# INLINE mfix #-}
mfix
  :: forall {k} {j} {cc} {vv} (p :: Model @j @k cc vv) t d (g :: Context p)
   . (RecVars p t)
  => (t -> Ret t (Monadic @p d g (F (Env (Vars p t))))) -> Rec p d t g
mfix f = Rec (unRet (f (recVars @p @t)))

-- | The rest of the @do@ block after a @rec@ block, which traces it. The variables of the block
-- that the block itself uses are fed back, the ones the rest uses are passed on, a variable that
-- both use is copied, and one that neither uses is discarded. The rest gets the variables anew,
-- with the same ids, so that it can use them at its own depth.
instance
  ( Corepresentable p
  , Promonad vv
  , Promonad cc
  , Strong Tensor (Restricted (Induced p))
  , Costrong Tensor (Restricted (Induced p))
  , SymMonoidal k
  , AnyDepth t t'
  , AnyDepth t' t
  , RecVars p t'
  , vars ~ Vars p t
  , ToComputation p P (NextId d vars) cont result (Expr @p (NextId d vars) gc (b :: SYN p N))
  , feedback ~ Inter g vars
  , inputs ~ Minus g vars
  , outputs ~ Inter gc vars
  , captured ~ Minus gc vars
  , r ~ Expr @p d (Union captured inputs) b
  , Unmerge feedback inputs
  , Union feedback inputs ~ g
  , Thin vars (Union feedback outputs)
  , Merge feedback outputs
  , Merge captured inputs
  , Unmerge captured outputs
  , Union captured outputs ~ gc
  )
  => Bind (Rec (p :: Model @j @k cc vv) d t g) t' cont r
  where
  {-# INLINE (>>=) #-}
  Rec body >>= k =
    case toComputation @p @P @(NextId d vars)
      (k (recVars @p @t')) of
      Sequent rest ->
        withCtxOb @p @feedback P.$
          withCtxOb @p @inputs P.$
            withCtxOb @p @outputs P.$
              withCtxOb @p @vars P.$
                let block = rmap (thin @p @vars @(Union feedback outputs)) (induce body)
                    -- Vanishing at the unit. With no feedback, tracing can
                    -- otherwise force a recursive unit in lazy models.
                    traced :: Restricted (Induced p) (Env inputs) (Env outputs)
                    traced =
                      ctxCase @p @feedback
                        block
                        ( coact @Tensor @(Restricted (Induced p)) @(Env feedback) @(Env inputs) @(Env outputs)
                            (dimap (unmerge @p @feedback @inputs) (merge @p @feedback @outputs) block)
                        )
                    after = lmap (unmerge @p @captured @outputs) rest
                    command =
                      mergeInputs @p @captured @inputs P.$
                        thenOpen @p @(Env captured) traced after
                in Sequent command

-- | GHC's translation of @rec@ refers to @fail@, but pairs of variables always match.
fail :: a
fail = P.error "Proarrow.Tools.SMC.fail: a pattern did not match"
