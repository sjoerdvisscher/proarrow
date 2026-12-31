{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.Sequent": @do@ notation, including @rec@ blocks. It exports
-- everything, also what the public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Do where

import Data.Kind (Constraint, Type)

import GHC.TypeNats (Nat)
import Proarrow.Category.Monoidal (Monoidal, Premonoidal (..), Tensor, first, second)
import Proarrow.Category.Monoidal.IsoMix (IsoMix)
import Proarrow.Category.Monoidal.Rev (REV (R), RightTensor)
import Proarrow.Category.Monoidal.Strength (Costrong (..))
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), type (+->))
import Prelude (type (~))
import Prelude qualified as P

import Proarrow.Adjunction (AdjComonad, AdjMonad (..), NegativeBind, PositiveBind, bindN, bindP)
import Proarrow.Category.Monoidal.Cut (NegativeCut, PositiveCut)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Dialogue (mix)
import Proarrow.Tools.Sequent.Internal.Pattern
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax
import Proarrow.Tools.Sequent.Internal.Term

-- Merge the captured inputs of a continuation with the inputs of its argument.
{-# INLINE mergeInputs #-}
mergeInputs
  :: forall {v} {c} (p :: Model c v) {j} (r :: Context p) g (q :: j +-> v) b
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

-- Infer the pattern before inspecting the continuation. Its variables can
-- determine whether the body is a command (cut) or has a focus (bind).
-- A recursive body still carries Ret at this point and uses ordinary bind.
type family IsCommand (body :: Type) :: P.Bool where
  IsCommand (Sequent p sc d (g :: Context p) (e :: CoContext p)) = P.True
  IsCommand body = P.False

-- Keep the pattern depth separate from the source depth until dispatch.
-- Only an ordinary bind inside rec can reserve ports between the two.
type BindShift
  :: forall {p} {side}. P.Bool -> Nat -> Ports p side -> Ports p side -> Type -> Type -> Type -> Type -> Constraint
class BindShift command (d :: Nat) (ports :: Ports p side) (rest :: Ports p side) m t cont r where
  bindShift :: m -> (t -> cont) -> r

instance
  ( Match sc d a t h rest
  , BindShift (IsCommand cont) d h rest (Out p sc e g extra (Up a)) t cont r
  )
  => Bind (Out p sc e g extra (Up a)) t cont r
  where
  (>>=) = bindShift @(IsCommand cont) @d @h @rest

instance
  ( Match sc d b t h rest
  , BindShift (IsCommand cont) d h rest (In p sc e extra delta (Dn b)) t cont r
  )
  => Bind (In p sc e extra delta (Dn b)) t cont r
  where
  (>>=) = bindShift @(IsCommand cont) @d @h @rest

instance
  ( PositiveCut p
  , depth ~ sourceDepth
  , Wiring p g d h e
  , KnownObj a
  , Match sc depth a pat hs h
  , cont ~ Sequent p sc (Next depth pat) hs e
  , r ~ Sequent p sc depth (Union h g) (Union e d)
  )
  => BindShift P.True depth hs h (Out p sc sourceDepth g d (Up a)) pat cont r
  where
  bindShift f body = cutPositive @p @depth @g @d @h @e f (muTilde @a body)

instance
  ( NegativeCut p
  , depth ~ sourceDepth
  , Wiring p g d h e
  , KnownObj b
  , Match sc depth b pat ds d
  , cont ~ Sequent p sc (Next depth pat) g ds
  , r ~ Sequent p sc depth (Union h g) (Union e d)
  )
  => BindShift P.True depth ds d (In p sc sourceDepth h e (Dn b)) pat cont r
  where
  bindShift k body = cutNegative @p @depth @g @d @h @e (mu @b body) k

-- Match the pattern before inspecting the continuation. Its variables
-- may be needed to infer whether the continuation returns a Ret.
-- Normally the right hand side and the whole bind have the same depth.
-- Inside rec the right hand side starts after the reserved feedback
-- ports. Carry the Ret tag around the ordinary binder on either side.
class BindBody (e :: Nat) body result cont r where
  bindBody :: (t -> cont) -> ((t -> body) -> result) -> r

instance {-# OVERLAPPABLE #-} (e ~ DepthOf result, cont ~ body, r ~ result) => BindBody e body result cont r where
  bindBody k f = f k

instance
  (AssemblySide side result, e ~ NextId (DepthOf result) (Vars p side tt), inner ~ body, r ~ Ret p side tt result)
  => BindBody e body result (Ret p side tt inner) r
  where
  bindBody k f = Ret (f (unRet . k))

-- Select the binder from the formula before inferring the continuation.
type ExprBind
  :: forall p
  ->Type -> Nat -> Context p -> Form p P -> Type -> Type -> Context p -> forall {s}. Form p s -> Context p -> Constraint
type ExprBind p sc d g (a :: Form p P) t r h b rest =
  ( Match sc d a t h rest
  , Merge rest g
  , r ~ Expr @p sc d (Union rest g) b
  )

-- Pass a unit statement on the left of the remaining context. Moving it
-- to the right as a pattern argument introduces a swap across a cap.
instance
  {-# OVERLAPPING #-}
  ( Monoidal v
  , Merge g h
  , ToExpr cont sc d h (b :: Form (p :: Model c v) s)
  , Profunctor p
  , Profunctor (Arrow p P s)
  , r ~ Expr @p sc d (Union g h) b
  )
  => Bind (Expr @p sc d g (I :: Form (p :: Model c v) P)) () cont r
  where
  {-# INLINE (>>=) #-}
  Sequent u >>= body = case assemble @p @P @sc @d (body ()) of
    Judged f ->
      Judged (lmap (merge @p @g @h) (compose (Value (rmap (leftUnitor @v @(Env h)) (first @(Env h) u))) f)) \\ f

-- Substitution acts on the inputs of either kind of body.
instance
  ( BindBody e body raw cont r
  , ExprBind p sc d g a t raw h (b :: Form (p :: Model c v) s) rest
  , ToExpr body sc (Next d t) h b
  , Monoidal v
  , Profunctor p
  , Profunctor (Arrow p P s)
  )
  => Bind (Expr @p sc e g (a :: Form (p :: Model c v) P)) t cont r
  where
  Sequent x >>= cont = bindBody @e @body @raw cont \body ->
    let k = boundExpr @sc @p @d @rest @a @b @t @h body
    in Judged (mergeInputs @p @rest @g (compose (Value (second @(Env rest) x)) k))

instance
  ( BindBody e body raw cont r
  , ExprBind p sc d g a t raw h (b :: Form (p :: Model c v) N) rest
  , ToComputation p P sc (Next d t) body result (Expr @p sc (Next d t) h b)
  , PositiveBind p
  , Monoidal v
  , KnownObj a
  )
  => BindShift P.False d h rest (Expr @p sc e g (Up a)) t cont r
  where
  bindShift (Sequent m) cont = bindBody @e @body @raw cont \body ->
    let Command k = boundExpr @sc @p @d @rest @a @b @t @h (toComputation @sc @p @P @(Next d t) . body)
    in Sequent (mergeInputs @p @rest @g (withSynOb @p @a (bindP @p @(V a) @(Env rest) m k)))

-- The body produces the input of the bound stack. Its other outputs
-- pass on the right, so the stack's outputs precede them in the union.
type CoexprBind
  :: forall p
  ->Type
  -> Nat
  -> CoContext p
  -> Form p N
  -> Type
  -> Type
  -> CoContext p
  -> forall {s}. Form p s -> CoContext p -> Constraint
type CoexprBind p sc d delta (b :: Form p N) t r h a rest =
  ( Match sc d b t h rest
  , Unmerge delta rest
  , r ~ Coexpr @p sc d (Union delta rest) a
  )

instance
  ( BindBody e body raw cont r
  , CoexprBind p sc d delta b t raw h (a :: Form (p :: Model c v) s) rest
  , ToCoexpr @p body sc (Next d t) h a
  , Monoidal c
  , Profunctor p
  , Profunctor (Arrow p s N)
  )
  => Bind (Coexpr @p sc e delta (b :: Form (p :: Model c v) N)) t cont r
  where
  Sequent k >>= cont = bindBody @e @body @raw cont \body ->
    withCtxOb @p @rest P.$
      let f = boundCoexpr @sc @p @d @rest @b @a @t @h body
      in Judged (rmap (unmerge @p @delta @rest) (compose f (Stack (first @(Env rest) k))))

instance
  ( BindBody e body raw cont r
  , CoexprBind p sc d delta b t raw h (a :: Form (p :: Model c v) P) rest
  , ToComputation p N sc (Next d t) body result (Coexpr @p sc (Next d t) h a)
  , NegativeBind p
  , Monoidal c
  , KnownObj b
  )
  => BindShift P.False d h rest (Coexpr @p sc e delta (Dn b)) t cont r
  where
  bindShift (Sequent k) cont = bindBody @e @body @raw cont \body ->
    withCtxOb @p @rest P.$
      let Command f = boundCoexpr @sc @p @d @rest @b @a @t @h (toComputation @sc @p @N @(Next d t) . body)
      in Sequent (rmap (unmerge @p @delta @rest) (withSynOb @p @b (bindN @p @(C b) @(Env rest) f k)))

-- Infer the pattern formula on the opposite side of the shift. Preserve
-- tensor structure even when the underlying tensor is not injective.
-- Reindex only when the whole shifted object agrees with the original.
class (Interp m ~ Interp (shift a)) => Returns (shift :: Form p t -> Form p s) (m :: Form p s) (a :: Form p t)
instance (a ~ b) => Returns shift (shift b) a
instance
  (Interp (m :** n) ~ Interp (shift a), a ~ (x :** y), Returns shift m x, Returns shift n y)
  => Returns shift (m :** n) a
instance {-# OVERLAPPABLE #-} (a ~ Atom x, Interp m ~ Interp (shift a)) => Returns shift m a

instance
  {-# OVERLAPPABLE #-}
  (extra ~ '[], Returns Up m a, Bind (Expr @p sc d g (Up a)) t cont r)
  => Bind (Out p sc d g extra m) t cont r
  where
  {-# INLINE (>>=) #-}
  x >>= k = (reindexTerm x :: Expr @p sc d g (Up a)) >>= k

instance
  {-# OVERLAPPABLE #-}
  (extra ~ '[], Returns Dn m b, Bind (Coexpr @p sc d delta (Dn b)) t cont r)
  => Bind (In p sc d extra delta m) t cont r
  where
  {-# INLINE (>>=) #-}
  x >>= k = (reindexTerm x :: Coexpr @p sc d delta (Dn b)) >>= k

-- Only the dialogue pole with IsoMix can close a negative unit as a value.
instance
  (IsoMix k, Bind (Expr sc d g (I :: DialogueForm k P)) () cont r)
  => Bind (Expr sc d g (I :: DialogueForm k N)) () cont r
  where
  {-# INLINE (>>=) #-}
  m >>= k = mix m >>= k

-- Keep the unit statement order and the IsoMix interpretation of the negative unit.
instance {-# OVERLAPPING #-} (Bind (Expr @p sc d g (I :: Form p P)) () cont r) => Bind (Expr @p sc d g (I :: Form p P)) Ignore cont r where
  m >>= k = m >>= \() -> k Ignore

instance {-# OVERLAPPING #-} (Bind (Expr sc d g (I :: DialogueForm k N)) () cont r) => Bind (Expr sc d g (I :: DialogueForm k N)) Ignore cont r where
  m >>= k = m >>= \() -> k Ignore

-- An open command has no focus to bind. Pair it with the next command,
-- keeping both their inputs and their outputs at the same depth.
instance
  (PairTerms p P N, Merge g h, Unmerge d e, cont ~ Sequent p sc depth h e, r ~ Sequent p sc depth (Union g h) (Union d e))
  => Bind (Sequent p sc depth (g :: Context p) (d :: CoContext p)) Ignore cont r
  where
  {-# INLINE (>>=) #-}
  m >>= k = m ** k Ignore

infixl 1 >>

-- | Sequence a statement without naming its result. An unused value is
-- discarded by its counit and an unused stack receives the monoid unit.
-- Structural units need neither. A dialogue command uses the IsoMix map.
-- Two open commands combine with '(**)', merging their named ports.
-- The model determines the effect order, just as for an explicit tensor.
{-# INLINE (>>) #-}
(>>) :: (Bind m Ignore cont r) => m -> cont -> r
m >> rest = m >>= \(_ :: Ignore) -> rest

-- | Repeat an open command over a Haskell collection. Each iteration
-- uses the same ports. They must support both sharing and omission.
for_
  :: ( P.Foldable t
     , PairTerms p P N
     , Thin g '[]
     , Thin delta '[]
     , Wiring p g delta g delta
     )
  => t a -> (a -> Sequent p sc d g delta) -> Sequent p sc d g delta
for_ xs body = P.foldr (\x rest -> body x >> rest) skip xs

-- A bare action in a bind is applied to the empty input.
instance
  {-# OVERLAPPABLE #-}
  ( hom ~ ((~>) :: CAT c)
  , a ~ C (Up (I :: Form (p :: Model c v) P))
  , b ~ C (Up (F y :: Form p P))
  , Monoidal v
  , Corepresentable p
  , Bind (Expr @p sc d '[] (Up (F y))) t cont r
  )
  => Bind (hom a b) t cont r
  where
  {-# INLINE (>>=) #-}
  f >>= k = (f -$ () :: Expr @p sc d '[] (Up (F y))) >>= k

-- The result also fixes the direction when all components are constants.
instance
  (AssemblySide side r, Assemble p (side :: SIDE p u) sc d (x, y) m, Bind m t cont r)
  => Bind (x, y) t cont r
  where
  {-# INLINE (>>=) #-}
  xy >>= k = (assemble @p @side @sc @d xy :: m) >>= k

instance (Bind ((x, y), z) t cont r) => Bind (x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (x, y, z) >>= k = ((x, y), z) >>= k

instance (Bind ((w, x, y), z) t cont r) => Bind (w, x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (w, x, y, z) >>= k = ((w, x, y), z) >>= k

instance (Bind ((v, w, x, y), z) t cont r) => Bind (v, w, x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (v, w, x, y, z) >>= k = ((v, w, x, y), z) >>= k

instance (Bind ((u, v, w, x, y), z) t cont r) => Bind (u, v, w, x, y, z) t cont r where
  {-# INLINE (>>=) #-}
  (u, v, w, x, y, z) >>= k = ((u, v, w, x, y), z) >>= k

-- | The body of a @rec@ block, tagged with the tuple of its variables. GHC's translation passes
-- that tuple to both 'return' and 'mfix', and this tag is what makes them the same.
type Ret :: forall p -> SIDE p u -> Type -> Type -> Type
newtype Ret p s t x = Ret {unRet :: x}

-- | The variables of a @rec@ block, as GHC tuples them up.
type RecVars :: forall {u}. forall p -> SIDE p u -> Type -> Constraint
-- The empty tuple contains no term from which to recover the category.
class RecVars p side t where
  type Vars p side t :: Ports p side
  recVars :: t

instance RecVars p side () where
  type Vars p side () = '[]
  {-# INLINE recVars #-}
  recVars = ()

instance (CategoryOf v, Ob (V a)) => RecVars (p :: Model c v) P (Expr @p sc d '[ '(n, a)] a) where
  {-# INLINE recVars #-}
  type Vars p P (Expr @p sc d '[ '(n, a)] a) = Local n a
  recVars = Sequent id

instance (CategoryOf c, Ob (C a)) => RecVars (p :: Model c v) N (Coexpr @p sc d '[ '(n, a)] a) where
  {-# INLINE recVars #-}
  type Vars p N (Coexpr @p sc d '[ '(n, a)] a) = Local n a
  recVars = Sequent id

instance (RecVars p side x, RecVars p side y) => RecVars p side (x, y) where
  {-# INLINE recVars #-}
  type Vars p side (x, y) = Union (Vars p side x) (Vars p side y)
  recVars = (recVars @p @side, recVars @p @side)

instance (RecVars p side x, RecVars p side y, RecVars p side z) => RecVars p side (x, y, z) where
  {-# INLINE recVars #-}
  type Vars p side (x, y, z) = Union (Vars p side x) (Vars p side (y, z))
  recVars = (recVars @p @side, recVars @p @side, recVars @p @side)

instance (RecVars p side x, RecVars p side y, RecVars p side z, RecVars p side w) => RecVars p side (x, y, z, w) where
  {-# INLINE recVars #-}
  type Vars p side (x, y, z, w) = Union (Vars p side x) (Vars p side (y, z, w))
  recVars = (recVars @p @side, recVars @p @side, recVars @p @side, recVars @p @side)

instance
  (RecVars p side x, RecVars p side y, RecVars p side z, RecVars p side w, RecVars p side v)
  => RecVars p side (x, y, z, w, v)
  where
  {-# INLINE recVars #-}
  type Vars p side (x, y, z, w, v) = Union (Vars p side x) (Vars p side (y, z, w, v))
  recVars = (recVars @p @side, recVars @p @side, recVars @p @side, recVars @p @side, recVars @p @side)

instance
  (RecVars p side x, RecVars p side y, RecVars p side z, RecVars p side w, RecVars p side v, RecVars p side u)
  => RecVars p side (x, y, z, w, v, u)
  where
  {-# INLINE recVars #-}
  type Vars p side (x, y, z, w, v, u) = Union (Vars p side x) (Vars p side (y, z, w, v, u))
  recVars = (recVars @p @side, recVars @p @side, recVars @p @side, recVars @p @side, recVars @p @side, recVars @p @side)

-- | The variables of a @rec@ block again, at a depth of their own: the rest of the block uses them
-- deeper than the block did. It is asked for both ways, so that what is known about the variables
-- on either side of the block determines the other.
type AnyDepth :: Type -> Type -> Constraint
class AnyDepth t t'

instance (t' ~ ()) => AnyDepth () t'

-- A recursive reference keeps its formula and context at each binding depth.
instance (t' ~ Judgement p sc d' g h) => AnyDepth (Judgement p sc d (g :: Interface p i) (h :: Interface p s)) t'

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

-- The body returns all recursive ports, including those used only by the continuation.
type RecBody :: forall {u}. forall p -> forall (s :: SIDE p u) -> Type -> Nat -> Ports p s -> Ports p s -> Type
type family RecBody p s sc d g vars where
  RecBody p P sc d g vars = Expr @p sc d g (Up (F (Env vars)))
  RecBody p N sc d g vars = Coexpr @p sc d g (Dn (G (Env vars)))

type RecEnd :: forall {u}. forall p -> SIDE p u -> Constraint
class RecEnd p s where
  -- | End a @rec@ block with the tuple of all its bound variables.
  -- GHC inserts this call. To return a value as a computation, use 'give'.
  return :: forall {sc} t d. (KnownCtx (Vars p s t)) => t -> Ret p s t (RecBody p s sc d (Vars p s t) (Vars p s t))

instance (Monoidal v, Corepresentable p) => RecEnd (p :: Model c v) P where
  return @t _ = withCtxOb @p @(Vars p P t) P.$ Ret (Sequent (corepUniv @p @(Env (Vars p P t))))
instance (Monoidal c, Representable p) => RecEnd (p :: Model c v) N where
  return @t _ = withCtxOb @p @(Vars p N t) P.$ Ret (Sequent (repUniv @p @(Env (Vars p N t))))

type Rec :: forall {u}. forall p -> forall (s :: SIDE p u) -> Type -> Nat -> Type -> Ports p s -> Type
newtype Rec p s sc d t g = Rec (RecBody p s sc d g (Vars p s t))

-- | Bring the variables of a @rec@ block into scope inside their own
-- definition. The following bind connects the feedback wires.
{-# INLINE mfix #-}
mfix
  :: forall {sc} p s t d g
   . (RecVars p s t)
  => (t -> Ret p s t (RecBody p s sc d g (Vars p s t))) -> Rec p s sc d t g
mfix f = Rec (unRet (f (recVars @p @s @t)))

-- Feed back the ports used inside the block and pass the others to the continuation.
type RecWiring p (g :: Context p) vars gc feedback inputs outputs captured =
  ( feedback ~ Inter g vars
  , inputs ~ Minus g vars
  , outputs ~ Inter gc vars
  , captured ~ Minus gc vars
  , Unmerge @p inputs feedback
  , Union inputs feedback ~ g
  , Thin vars (Union outputs feedback)
  , Merge outputs feedback
  , Merge captured inputs
  , Unmerge captured outputs
  , Union captured outputs ~ gc
  )

finishRec
  :: forall {c} {v} (p :: Model c v) (g :: Context p) vars gc feedback inputs outputs captured b
   . ( PositiveBind p
     , Costrong RightTensor (AdjMonad p)
     , Monoidal v
     , RecWiring p g vars gc feedback inputs outputs captured
     )
  => p (Env g) (p %% Env vars) -> p (Env gc) b -> p (Env (Union captured inputs)) b
finishRec body rest =
  withCtxOb @p @feedback P.$
    withCtxOb @p @inputs P.$
      withCtxOb @p @outputs P.$
        withCtxOb @p @vars P.$
          let block = rmap (thin @p @vars @(Union outputs feedback)) (AdjMonad @(Env vars) body)
              -- Vanishing at the unit. With no feedback, tracing can
              -- otherwise force a recursive unit in lazy models.
              traced :: AdjMonad p (Env inputs) (Env outputs)
              traced =
                ctxCase @p @feedback
                  block
                  ( coact @RightTensor @(AdjMonad p) @(R (Env feedback)) @(Env inputs) @(Env outputs)
                      (dimap (unmerge @p @inputs @feedback) (merge @p @outputs @feedback) block)
                  )
              after = lmap (unmerge @p @captured @outputs) rest
          in mergeInputs @p @captured @inputs P.$
               bindP @p @(Env outputs) @(Env captured) (unAdjMonad traced) after

-- | The rest of the @do@ block after a @rec@ block, which traces it. The variables of the block
-- that the block itself uses are fed back, the ones the rest uses are passed on, a variable that
-- both use is copied, and one that neither uses is discarded. The rest gets the variables anew,
-- with the same ids, so that it can use them at its own depth.
instance
  ( PositiveBind p
  , Monoidal v
  , Costrong RightTensor (AdjMonad p)
  , AnyDepth t t'
  , AnyDepth t' t
  , RecVars p P t'
  , vars ~ Vars p P t
  , ToComputation p P sc (NextId d vars) cont result (Expr @p sc (NextId d vars) gc (b :: Form p N))
  , RecWiring p g vars gc feedback inputs outputs captured
  , r ~ Expr @p sc d (Union captured inputs) b
  )
  => Bind (Rec (p :: Model c v) P sc d t g) t' cont r
  where
  Rec (Sequent body) >>= k =
    case toComputation @sc @p @P @(NextId d vars) (k (recVars @p @P @t')) of
      Sequent rest -> Sequent (finishRec @p @g @vars @gc body rest)

-- Rotate both commands and their free ports. Reversing tensor turns
-- right feedback into left feedback, without exchanging any wires.
instance
  ( NegativeBind p
  , Costrong Tensor (AdjComonad p)
  , Monoidal c
  , AnyDepth t t'
  , AnyDepth t' t
  , RecVars p N t'
  , vars ~ Vars p N t
  , ToComputation p N sc (NextId d vars) cont result (Coexpr @p sc (NextId d vars) gc (a :: Form p P))
  , KnownCtx g
  , KnownCtx vars
  , KnownCtx gc
  , KnownCtx out
  , out ~ Union (Minus gc vars) (Minus g vars)
  , RecWiring (OpModel p) (Mirrored g) (Mirrored vars) (Mirrored gc) feedback inputs outputs captured
  , Mirrored out ~ Union captured inputs
  , r ~ Coexpr @p sc d out a
  )
  => Bind (Rec (p :: Model c v) N sc d t g) t' cont r
  where
  Rec (Sequent body) >>= k =
    case toComputation @sc @p @N @(NextId d vars) (k (recVars @p @N @t')) of
      Sequent rest ->
        withMirror @p @g P.$
          withMirror @p @vars P.$
            withMirror @p @gc P.$
              withMirror @p @out P.$
                Sequent (unrotate (finishRec @(OpModel p) @(Mirrored g) @(Mirrored vars) @(Mirrored gc) (rotate body) (rotate rest)))

-- | GHC's translation of @rec@ refers to @fail@, but pairs of variables always match.
fail :: a
fail = P.error "Proarrow.Tools.Sequent.fail: a pattern did not match"
