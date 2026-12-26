{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": patterns and binders. It exports everything, also what
-- the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Pattern where

import Data.Kind (Constraint, Type)
import GHC.TypeNats (Nat, type (+))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (Negation))
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Prelude (Ordering (GT), snd, ($), type (~))

import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Sequent
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

-- Assemble the body before deciding whether it needs a shift. Values
-- return through Up, stacks resume through Dn, and commands pass through.
class AsComputation term command | term -> command where
  asComputation :: term -> command

instance
  (Corepresentable p, b ~ Up a)
  => AsComputation (Expr @p d g (a :: Form (p :: Model c v) P)) (Expr @p d g (b :: Form p N))
  where
  asComputation = give

instance
  (Representable p, a ~ Dn b)
  => AsComputation (Coexpr @p d g (b :: Form (p :: Model c v) N)) (Coexpr @p d g (a :: Form p P))
  where
  asComputation = receive

instance AsComputation (Judgement p d (g :: Interface p P) (h :: Interface p N)) (Judgement p d g h) where
  asComputation x = x

type ToComputation p side d t result command =
  (Assemble p side d t result, AsComputation result command)

toComputation
  :: forall p side d t result command. (ToComputation p side d t result command) => t -> command
toComputation t = asComputation (assemble @p @side @d t)

-- | Run a program in the identity promonad. Use this for
-- 'Monadic' feedback in a traced category.
{-# INLINE procId #-}
procId
  :: forall {k} (a :: POS k) (b :: POS k) t h body result (neg :: NEG k)
   . ( Monoidal k
     , KnownObj a
     , Match 0 a t h '[]
     , V b ~ C neg
     , ToComputation (Id :: CAT k) P (Next 0 t) body result (Expr @Id (Next 0 t) h neg)
     )
  => (t -> body) -> V a ~> V b
procId k = unId (runExpr @Id @a @neg @t @h (toComputation @Id @P @(Next 0 t) @body @result . k))

-- | Compile a positive input pattern and a polarised body. A positive
-- result gives a morphism in the value category. A negative result
-- gives an arrow of @p@. The body determines which structure it needs.
{-# INLINE runExpr #-}
runExpr
  :: forall {v} {c} (p :: Model c v) {s} (a :: Form p P) (b :: Form p s) t h body
   . (Monoidal v, KnownObj a, IsArrow (Arrow p P s), Profunctor (Arrow p P s), Match 0 a t h '[], ToExpr body (Next 0 t) h b)
  => (t -> body)
  -> Native (Arrow p P s) (V a) (Interp b)
runExpr k =
  unSequent (muTilde @a (assemble @p @P @(Next 0 t) . k) :: Judgement p 0 (Single a) (Single b))

-- | Compile a value morphism with both endpoints embedded by 'F'.
-- The surrounding morphism type determines both objects. Use 'runExpr'
-- for a structured input pattern or a computation result.
{-# INLINE runExpr1 #-}
runExpr1
  :: forall {v} {c} (p :: Model c v) (a :: v) b t h body
   . (Monoidal v, Ob a, Match @p 0 (F a) t h '[], ToExpr @p body (Next 0 t) h (F b))
  => (t -> body) -> (a ~> b)
runExpr1 = runExpr @p @(F a) @(F b)

-- | Compile a positive input and result to a base arrow.
-- Equivalent to @runExpr \@Id \@a \@b@.
{-# INLINE toSMC #-}
toSMC
  :: forall {k} (a :: POS k) (b :: POS k) t h body
   . (Monoidal k, KnownObj a, Match 0 a t h '[], ToExpr body (Next 0 t) h b)
  => (t -> body) -> V a ~> V b
toSMC k = runExpr @Id @a @b k

-- | 'toSMC' with both endpoints embedded by 'F'.
{-# INLINE toSMC1 #-}
toSMC1
  :: forall {k} (a :: k) b t h body
   . (Monoidal k, Ob a, Match @Id 0 (F a) t h '[], ToExpr @Id body (Next 0 t) h (F b))
  => (t -> body) -> a ~> b
toSMC1 = toSMC @(F a) @(F b)

-- | Compile a positive input and result to a base arrow. Only operations
-- that use dialogue structure require it.
-- Equivalent to @runExpr \@Pole \@a \@b@.
{-# INLINE toPole #-}
toPole
  :: forall {k} (a :: DialogueForm k P) (b :: DialogueForm k P) t h body
   . (Monoidal k, KnownObj a, Match 0 a t h '[], ToExpr body (Next 0 t) h b)
  => (t -> body) -> V a ~> V b
toPole k = runExpr @Pole @a @b k

-- | 'toPole' with both endpoints embedded by 'F'.
{-# INLINE toPole1 #-}
toPole1
  :: forall {k} (a :: k) b t h body
   . (Monoidal k, Ob a, Match @Pole 0 (F a) t h '[], ToExpr @Pole body (Next 0 t) h (F b))
  => (t -> body) -> a ~> b
toPole1 = toPole @(F a) @(F b)

-- | Bind an output pattern and interpret a coexpression. A positive
-- input gives a command and a negative input gives a stack arrow.
-- As in 'runExpr', the formula arguments are in source-to-target order.
{-# INLINE runCoexpr #-}
runCoexpr
  :: forall {v} {c} (p :: Model c v) {s} (a :: Form p s) (b :: Form p N) t h body
   . ( Monoidal c
     , KnownObj b
     , IsArrow (Arrow p s N)
     , Profunctor (Arrow p s N)
     , Match 0 b t h '[]
     , Assemble p N (Next 0 t) body (Coexpr @p (Next 0 t) h a)
     )
  => (t -> body)
  -> Native (Arrow p s N) (Interp a) (C b)
runCoexpr k =
  unSequent (mu @b (assemble @p @N @(Next 0 t) . k) :: Judgement p 0 (Single a) (Single b))

-- | The identity morphism, named as in Haskell's arrow notation.
-- An alias for 'Proarrow.Core.id'; @returnA -< x@ returns a computation of type @Up (F _)@.
{-# INLINE returnA #-}
returnA :: (Promonad p, Ob a) => p a a
returnA = id

-- | The next fresh id after a pattern. Each variable takes one id.
-- Inputs count from the left and outputs from the right. Units and ignored results take no ids.
type Next :: Nat -> Type -> Nat
type family Next d t where
  Next d () = d
  Next d Ignore = d
  Next d (x, y) = Next (Next d x) y
  Next d (x, y, z) = Next d ((x, y), z)
  Next d (w, x, y, z) = Next d ((w, x), y, z)
  Next d (v, w, x, y, z) = Next d ((v, w), x, y, z)
  Next d (u, v, w, x, y, z) = Next d ((u, v), w, x, y, z)
  Next d t = d + 1

-- | A pattern supplies pure variables or stacks. Its wiring feeds the
-- inputs of the body on the positive side and collects its outputs
-- on the negative side.
type Match
  :: forall {v} {c} (p :: Model c v) {s}. Nat -> Form p s -> Type -> Ports p s -> Ports p s -> Constraint
class Match @p d a t h r where
  patternWiring :: (t, Binding a h r)

-- A bare statement introduces no port. Use the same wiring as an
-- unused variable or covariable, except at the structural unit.
data Ignore = Ignore

instance {-# OVERLAPPABLE #-} (BindVarBy GT d a h r) => Match @p d (a :: Form p s) Ignore h r where
  patternWiring = (Ignore, bindVarBy @p @GT @d @a @h @r)

instance (Match d I () h r) => Match @p d (I :: Form p s) Ignore h r where
  patternWiring = (Ignore, snd (patternWiring @p @d @I @() @h @r))

-- Supply a pattern to a body with any number of outputs.
{-# INLINE boundSequent #-}
boundSequent
  :: forall {v} {c} (p :: Model c v) {s} d r a (delta :: Interface p s) t h
   . (Match d a t h r, Profunctor (Arrow p P s))
  => (t -> Judgement p (Next d t) (Open h) delta)
  -> Arrow p P s (Env r ** V a) (ObjectOf delta)
boundSequent body =
  let (vars, wiring) = patternWiring @p @d @a @t @h @r
  in case body vars of Judged f -> lmap wiring f

{-# INLINE muTilde #-}
muTilde
  :: forall {v} {c} {p :: Model c v} {s} (a :: Form p P) {depth} {t} {hs} {h} {e :: Interface p s}
   . (Monoidal v, KnownObj a, KnownCtx h, Match depth a t hs h, Profunctor (Arrow p P s))
  => (t -> Judgement p (Next depth t) (Open hs) e)
  -> Judgement p depth (Focused a h) e
muTilde body =
  let f = boundSequent @p @depth @h @a @e @t @hs body
  in Judged (ctxCase @p @h (withSynOb @p @a (lmap leftUnitorInv f)) f)

-- Expose the bound outputs on the left of the captured outputs.
{-# INLINE boundCosequent #-}
boundCosequent
  :: forall {v} {c} (p :: Model c v) {s} d r b (g :: Interface p s) t h
   . (Match d b t h r, Profunctor (Arrow p s N))
  => (t -> Judgement p (Next d t) g (Open h))
  -> Arrow p s N (ObjectOf g) (C b ** Env r)
boundCosequent body =
  let (stacks, wiring) = patternWiring @p @d @b @t @h @r
  in case body stacks of Judged f -> rmap wiring f

-- | Abstract a stack pattern over an open output context. The body
-- can still use its value inputs and any other outputs in scope.
{-# INLINE mu #-}
mu
  :: forall {v} {c} {p :: Model c v} {s} (b :: Form p N) {depth} {t} {g :: Interface p s} {ds} {d}
   . (Profunctor (Arrow p s N), Monoidal c, KnownObj b, KnownCtx d, Match depth b t ds d)
  => (t -> Judgement p (Next depth t) g (Open ds))
  -> Judgement p depth g (Focused b d)
mu body =
  let f = boundCosequent @p @depth @d @b @g @t @ds body
  in Judged (ctxCase @p @d (withSynOb @p @b (rmap rightUnitor f)) f)

-- A pair pattern must wait for the focus formula before choosing
-- between a tensor and an embedded pair. Otherwise the single-port
-- fallback can commit to one variable during focus inference.
type MatchPair
  :: forall {v} {c} (p :: Model c v) {s}
   . Nat -> Form p s -> Type -> Type -> Ports p s -> Ports p s -> Constraint
class MatchPair @p d (a :: Form p s) x y h r where
  pairWiring :: ((x, y), Binding a h r)

instance (MatchPair @p d a x y h r) => Match @p d (a :: Form p s) (x, y) h r where
  patternWiring = pairWiring @p @d @a @x @y @h @r

-- Remove the newest component first, the right one for inputs
-- and the left one for outputs.
instance
  {-# INCOHERENT #-}
  ( t ~ Expr @p (DepthOf t) (Local d a) a
  , KnownObj a
  , BindVar d a h r
  )
  => Match @(p :: Model c v) d (a :: Form p P) t h r
  where
  patternWiring = (Sequent (synOb @p @a), bindVar @p @d @a @h @r)

instance (Monoidal v, KnownCtx h, h ~ r) => Match @(p :: Model c v) d (I :: Form p P) () h r where
  patternWiring = ((), withCtxOb @p @h (rightUnitor @v @(Env h)))

instance
  ( Monoidal v
  , KnownCtx r
  , KnownObj a
  , KnownObj b
  , Match (Next d x) b y h m
  , Match d a x m r
  )
  => MatchPair @(p :: Model c v) d (a :** b :: Form p P) x y h r
  where
  pairWiring =
    let (x, l) = patternWiring @p @d @a @x @m @r
        (y, f) = patternWiring @p @(Next d x) @b @y @h @m
        b = synOb @p @b
    in ((x, y), f . (l M.** b) . M.associatorInv' (ctxOb @p @r) (synOb @p @a) b)

instance
  {-# INCOHERENT #-}
  ( t ~ Coexpr @p (DepthOf t) (Local d b) b
  , KnownObj b
  , BindVar d b h r
  )
  => Match @(p :: Model c v) d (b :: Form p N) t h r
  where
  patternWiring = (Sequent (synOb @p @b), bindVar @p @d @b @h @r)

instance (Monoidal c, KnownCtx h, h ~ r) => Match @(p :: Model c v) d (I :: Form p N) () h r where
  patternWiring = ((), withCtxOb @p @h (leftUnitorInv @c @(Env h)))

instance
  ( Monoidal c
  , KnownCtx r
  , KnownObj a
  , KnownObj b
  , Match (Next d y) a x h m
  , Match d b y m r
  )
  => MatchPair @(p :: Model c v) d (a :** b :: Form p N) x y h r
  where
  pairWiring =
    let (y, r) = patternWiring @p @d @b @y @m @r
        (x, f) = patternWiring @p @(Next d y) @a @x @h @m
        a = synOb @p @a
    in ((x, y), M.associatorInv' a (synOb @p @b) (ctxOb @p @r) . (a M.** r) . f)

instance (a ~ Unit, Match d I () h r) => Match @(p :: Model c v) d (G (a :: c)) () h r where
  patternWiring = patternWiring @p @d @I @() @h @r

instance
  (a ~ (a1 ** a2), Match d (G a1 :** G a2) (x, y) h r)
  => MatchPair @(p :: Model c v) d (G (a :: c)) x y h r
  where
  pairWiring = patternWiring @p @d @(G a1 :** G a2) @(x, y) @h @r

instance (a ~ Unit, Match d I () h r) => Match @(p :: Model c v) d (F (a :: v)) () h r where
  patternWiring = patternWiring @p @d @I @() @h @r

instance
  (a ~ (a1 ** a2), Match d (F a1 :** F a2) (x, y) h r)
  => MatchPair @(p :: Model c v) d (F (a :: v)) x y h r
  where
  pairWiring = patternWiring @p @d @(F a1 :** F a2) @(x, y) @h @r

instance
  (M.OplaxMonoidalRep (Negation p), KnownCtx r, KnownObj a, KnownObj b, Match d (Covalue a :** Covalue b) (x, y) h r)
  => MatchPair @p d (Covalue (a :** b)) x y h r
  where
  pairWiring = withSynOb @p @a $ withSynOb @p @b $ case patternWiring @p @d @(Covalue a :** Covalue b) @(x, y) @h @r of
    (xy, f) -> (xy, f . (ctxOb @p @r M.** M.unparRep @(Negation p) @(OP (C a)) @(OP (C b))))

instance (M.OplaxMonoidalRep (Negation p), KnownCtx h, h ~ r) => Match @(p :: Model c v) d (Covalue I) () h r where
  patternWiring = ((), withCtxOb @p @h (M.rightUnitorWith @(Env h) (M.unpar0Rep @(Negation p))))

instance (Match d a ((x, y), z) h r) => Match @p d (a :: Form p s) (x, y, z) h r where
  patternWiring = let (((x, y), z), f) = patternWiring @p @d @a @((x, y), z) @h @r in ((x, y, z), f)

instance (Match d a ((w, x), y, z) h r) => Match @p d (a :: Form p s) (w, x, y, z) h r where
  patternWiring = let (((w, x), y, z), f) = patternWiring @p @d @a @((w, x), y, z) @h @r in ((w, x, y, z), f)

instance (Match d a ((v, w), x, y, z) h r) => Match @p d (a :: Form p s) (v, w, x, y, z) h r where
  patternWiring = let (((v, w), x, y, z), f) = patternWiring @p @d @a @((v, w), x, y, z) @h @r in ((v, w, x, y, z), f)

instance (Match d a ((u, v), w, x, y, z) h r) => Match @p d (a :: Form p s) (u, v, w, x, y, z) h r where
  patternWiring = let (((u, v), w, x, y, z), f) = patternWiring @p @d @a @((u, v), w, x, y, z) @h @r in ((u, v, w, x, y, z), f)

-- Supply the body's inputs from the captured context and the argument.
{-# INLINE boundExpr #-}
boundExpr
  :: forall {v} {c} (p :: Model c v) {s} d r a (b :: Form p s) t h body
   . (Match d a t h r, Profunctor (Arrow p P s), ToExpr body (Next d t) h b)
  => (t -> body)
  -> Arrow p P s (Env r ** V a) (Interp b)
boundExpr body =
  boundSequent @p @d @r @a @(Single b) @t @h (assemble @p @P @(Next d t) . body)

-- Collect the bound outputs before the captured outputs.
{-# INLINE boundCoexpr #-}
boundCoexpr
  :: forall {v} {c} (p :: Model c v) {s} d r b (a :: Form p s) t h body
   . (Match d b t h r, Profunctor (Arrow p s N), Assemble p N (Next d t) body (Coexpr @p (Next d t) h a))
  => (t -> body)
  -> Arrow p s N (Interp a) (C b ** Env r)
boundCoexpr body =
  boundCosequent @p @d @r @b @(Single a) @t @h (assemble @p @N @(Next d t) . body)
