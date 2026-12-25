{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": patterns and binders. It exports everything, also what
-- the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Pattern where

import Data.Kind (Constraint, Type)
import GHC.TypeNats (Nat, type (+))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Monoidal (Monoidal (..), Tensor)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (..))
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.Rev (RightTensor)
import Proarrow.Category.Monoidal.Strength (Strong, first', second')
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), arr)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted
  ( Plain
  , Restricted (..)
  , ViaForget
  , pattern ViaForget
  )
import Prelude (($), type (~))

import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Representable (Representable)
import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Sequent
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

-- Assemble the body before deciding whether it needs a shift. Values
-- return through Up, stacks resume through Dn, and commands pass through.
class AsComputation term command | term -> command where
  asComputation :: term -> command

instance
  (Corepresentable p, Profunctor vv, b ~ Up a)
  => AsComputation (Expr @p d g (a :: SYN (p :: Model cc vv) P)) (Expr @p d g (b :: SYN p N))
  where
  asComputation = give

instance
  (Representable p, Profunctor cc, a ~ Dn b)
  => AsComputation (Coexpr @p d g (b :: SYN (p :: Model cc vv) N)) (Coexpr @p d g (a :: SYN p P))
  where
  asComputation = receive

instance AsComputation (Judgement p d (g :: Interface p P) (h :: Interface p N)) (Judgement p d g h) where
  asComputation x = x

type ToComputation p side d t result command =
  (Assemble p side d t result, AsComputation result command)

toComputation
  :: forall p side d t result command. (ToComputation p side d t result command) => t -> command
toComputation t = asComputation (assemble @p @side @d t)

-- Both compilers use exactly the same input pattern and return rule.
type Proc
  (p :: CAT k)
  (a :: SYN (ViaForget p) P)
  (b :: SYN (ViaForget p) P)
  t
  h
  body
  result
  neg =
  ( Promonad p
  , Monoidal k
  , KnownObj a
  , Match 0 a t h '[]
  , ToComputation (ViaForget p) P (Next 0 t) body result (Expr @(ViaForget p) (Next 0 t) h (neg :: SYN (ViaForget p) N))
  , C neg ~ V b
  )

-- | Run a Kleisli program in the identity promonad. Use this for
-- 'Monadic' feedback in a traced category.
{-# INLINE procId #-}
procId
  :: forall {k} a b t h body result neg
   . (Proc (Id :: CAT k) a b t h body result neg)
  => (t -> body) -> V a ~> V b
procId k = unId (proc @a @b k)

-- | Compile an arrow of a promonad with 'runExpr'. Both endpoints are
-- positive Kleisli formulas. A value result gets an implicit 'give'.
-- A negative result need only denote the requested Kleisli object,
-- so a negative product can also finish a program.
{-# INLINE proc #-}
proc
  :: forall {k} {p :: CAT k} a b t h body result neg
   . (Proc p a b t h body result neg)
  => (t -> body)
  -> p (V a) (V b)
proc k =
  case runExpr @(ViaForget p) @a @neg (toComputation @(ViaForget p) @P @(Next 0 t) . k) of
    ViaForget f -> f

-- | Compile a positive input pattern and a polarised body. A positive
-- result gives a morphism in the value category. A negative result
-- gives an arrow of @p@. The body determines which structure it needs.
{-# INLINE runExpr #-}
runExpr
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p P) (b :: SYN p s) t h body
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
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) (a :: v) b t h body
   . (Monoidal v, Profunctor vv, Ob a, Match @p 0 (F a) t h '[], ToExpr @p body (Next 0 t) h (F b))
  => (t -> body) -> vv a b
runExpr1 = runExpr @p @(F a) @(F b)

-- | Compile a positive input and result to a base arrow.
-- Equivalent to @unId . runExpr \@(Plain Id) \@a \@b@.
{-# INLINE toSMC #-}
toSMC
  :: forall {k} (a :: POS k) (b :: POS k) t h body
   . (Monoidal k, KnownObj a, Match 0 a t h '[], ToExpr body (Next 0 t) h b)
  => (t -> body) -> V a ~> V b
toSMC k = unId (runExpr @(Plain Id) @a @b k)

-- | 'toSMC' with both endpoints embedded by 'F'.
{-# INLINE toSMC1 #-}
toSMC1
  :: forall {k} (a :: k) b t h body
   . (Monoidal k, Ob a, Match @(Plain Id) 0 (F a) t h '[], ToExpr @(Plain Id) body (Next 0 t) h (F b))
  => (t -> body) -> a ~> b
toSMC1 = toSMC @(F a) @(F b)

-- | Compile a positive input and result to a base arrow. Only operations
-- that use dialogue structure require it.
-- Equivalent to @unId . runExpr \@(Plain Pole) \@a \@b@.
{-# INLINE toPole #-}
toPole
  :: forall {k} (a :: DialogueForm k P) (b :: DialogueForm k P) t h body
   . (Monoidal k, KnownObj a, Match 0 a t h '[], ToExpr body (Next 0 t) h b)
  => (t -> body) -> V a ~> V b
toPole k = unId (runExpr @(Plain Pole) @a @b k)

-- | 'toPole' with both endpoints embedded by 'F'.
{-# INLINE toPole1 #-}
toPole1
  :: forall {k} (a :: k) b t h body
   . (Monoidal k, Ob a, Match @(Plain Pole) 0 (F a) t h '[], ToExpr @(Plain Pole) body (Next 0 t) h (F b))
  => (t -> body) -> a ~> b
toPole1 = toPole @(F a) @(F b)

-- | Bind an output pattern and interpret a coexpression. A positive
-- input gives a command and a negative input gives a stack arrow.
-- As in 'runExpr', the formula arguments are in source-to-target order.
{-# INLINE runCoexpr #-}
runCoexpr
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p s) (b :: SYN p N) t h body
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
-- Inputs count from the left and outputs from the right. Units take no ids.
type Next :: Nat -> Type -> Nat
type family Next d t where
  Next d () = d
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
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). Nat -> SYN p s -> Type -> Ports p s -> Ports p s -> Constraint
class Match @p d a t h r where
  patternWiring :: (t, Binding a h r)

-- Supply a pattern to a body with any number of outputs.
{-# INLINE boundSequent #-}
boundSequent
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) d r a (delta :: Interface p s) t h
   . (Match d a t h r, Profunctor (Arrow p P s))
  => (t -> Judgement p (Next d t) (Open h) delta)
  -> Arrow p P s (Env r ** V a) (ObjectOf delta)
boundSequent body =
  let (vars, wiring) = patternWiring @p @d @a @t @h @r
  in case body vars of Judged f -> lmap wiring f

{-# INLINE muTilde #-}
muTilde
  :: forall {v} {c} {s} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) {depth} {t} {hs} {h} {e :: Interface p s}
   . (Monoidal v, KnownObj a, KnownCtx h, Match depth a t hs h, Profunctor (Arrow p P s))
  => (t -> Judgement p (Next depth t) (Open hs) e)
  -> Judgement p depth (Focused a h) e
muTilde body =
  let f = boundSequent @p @depth @h @a @e @t @hs body
  in Judged (ctxCase @p @h (withSynOb @p @a (lmap leftUnitorInv f)) f)

-- Expose the bound outputs on the left of the captured outputs.
{-# INLINE boundCosequent #-}
boundCosequent
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) d r b (g :: Interface p s) t h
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
  :: forall {v} {c} {s} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p N) {depth} {t} {g :: Interface p s} {ds} {d}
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
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv)
   . Nat -> SYN p s -> Type -> Type -> Ports p s -> Ports p s -> Constraint
class MatchPair @p d (a :: SYN p s) x y h r where
  pairWiring :: ((x, y), Binding a h r)

instance (MatchPair @p d a x y h r) => Match @p d a (x, y) h r where
  patternWiring = pairWiring @p @d @a @x @y @h @r

-- Remove the newest component first, the right one for inputs
-- and the left one for outputs.
instance
  {-# INCOHERENT #-}
  ( t ~ Expr @p (DepthOf t) (Local d a) a
  , Promonad vv
  , KnownObj a
  , BindVar d a h r
  )
  => Match @(p :: Model @c @v cc vv) d (a :: SYN p P) t h r
  where
  patternWiring = (Sequent (arr (synOb @p @a)), bindVar @p @d @a @h @r)

instance (Monoidal v, KnownCtx h, h ~ r) => Match @(p :: Model @c @v cc vv) d (I :: SYN p P) () h r where
  patternWiring = ((), withCtxOb @p @h (rightUnitor @v @(Env h)))

instance
  ( Monoidal v
  , KnownCtx r
  , KnownObj a
  , KnownObj b
  , Match (Next d x) b y h m
  , Match d a x m r
  )
  => MatchPair @(p :: Model @c @v cc vv) d (a :** b :: SYN p P) x y h r
  where
  pairWiring =
    let (x, l) = patternWiring @p @d @a @x @m @r
        (y, f) = patternWiring @p @(Next d x) @b @y @h @m
        b = synOb @p @b
    in ((x, y), f . (l M.** b) . M.associatorInv' (ctxOb @p @r) (synOb @p @a) b)

instance
  {-# INCOHERENT #-}
  ( t ~ Coexpr @p (DepthOf t) (Local d b) b
  , Promonad cc
  , KnownObj b
  , BindVar d b h r
  )
  => Match @(p :: Model @c @v cc vv) d (b :: SYN p N) t h r
  where
  patternWiring = (Sequent (arr (synOb @p @b)), bindVar @p @d @b @h @r)

instance (Monoidal c, KnownCtx h, h ~ r) => Match @(p :: Model @c @v cc vv) d Bottom () h r where
  patternWiring = ((), withCtxOb @p @h (leftUnitorInv @c @(Env h)))

instance
  ( Monoidal c
  , KnownCtx r
  , KnownObj a
  , KnownObj b
  , Match (Next d y) a x h m
  , Match d b y m r
  )
  => MatchPair @(p :: Model @c @v cc vv) d (a :## b) x y h r
  where
  pairWiring =
    let (y, r) = patternWiring @p @d @b @y @m @r
        (x, f) = patternWiring @p @(Next d y) @a @x @h @m
        a = synOb @p @a
    in ((x, y), M.associatorInv' a (synOb @p @b) (ctxOb @p @r) . (a M.** r) . f)

instance (a ~ Unit, Match d Bottom () h r) => Match @(p :: Model @k @v0 cc vv) d (G (a :: k)) () h r where
  patternWiring = patternWiring @p @d @Bottom @() @h @r

instance
  (a ~ (a1 ** a2), Match d (G a1 :## G a2) (x, y) h r)
  => MatchPair @(p :: Model @k @v0 cc vv) d (G (a :: k)) x y h r
  where
  pairWiring = patternWiring @p @d @(G a1 :## G a2) @(x, y) @h @r

instance (a ~ Unit, Match d I () h r) => Match @(p :: Model @c0 @k cc vv) d (F (a :: k)) () h r where
  patternWiring = patternWiring @p @d @I @() @h @r

instance
  (a ~ (a1 ** a2), Match d (F a1 :** F a2) (x, y) h r)
  => MatchPair @(p :: Model @c0 @k cc vv) d (F (a :: k)) x y h r
  where
  pairWiring = patternWiring @p @d @(F a1 :** F a2) @(x, y) @h @r

instance
  (Chirality (Restricted p), KnownCtx r, KnownObj a, KnownObj b, Match d (CoNeg a :** CoNeg b) (x, y) h r)
  => MatchPair @p d (CoNeg (a :## b)) x y h r
  where
  pairWiring = withSynOb @p @a $ withSynOb @p @b $ case patternWiring @p @d @(CoNeg a :** CoNeg b) @(x, y) @h @r of
    (xy, f) -> (xy, f . (ctxOb @p @r M.** M.unparRep @(Negation (Restricted p)) @(OP (C a)) @(OP (C b))))

instance (Chirality (Restricted p), KnownCtx h, h ~ r) => Match @(p :: Model @c @v cc vv) d (CoNeg Bottom) () h r where
  patternWiring = ((), withCtxOb @p @h (M.rightUnitorWith @(Env h) (M.unpar0Rep @(Negation (Restricted p)))))

instance (Match d a ((x, y), z) h r) => Match @p d a (x, y, z) h r where
  patternWiring = let (((x, y), z), f) = patternWiring @p @d @a @((x, y), z) @h @r in ((x, y, z), f)

instance (Match d a ((w, x), y, z) h r) => Match @p d a (w, x, y, z) h r where
  patternWiring = let (((w, x), y, z), f) = patternWiring @p @d @a @((w, x), y, z) @h @r in ((w, x, y, z), f)

instance (Match d a ((v, w), x, y, z) h r) => Match @p d a (v, w, x, y, z) h r where
  patternWiring = let (((v, w), x, y, z), f) = patternWiring @p @d @a @((v, w), x, y, z) @h @r in ((v, w, x, y, z), f)

instance (Match d a ((u, v), w, x, y, z) h r) => Match @p d a (u, v, w, x, y, z) h r where
  patternWiring = let (((u, v), w, x, y, z), f) = patternWiring @p @d @a @((u, v), w, x, y, z) @h @r in ((u, v, w, x, y, z), f)

-- Supply the body's inputs from the captured context and the argument.
{-# INLINE boundExpr #-}
boundExpr
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) d r a (b :: SYN p s) t h body
   . (Match d a t h r, Profunctor (Arrow p P s), ToExpr body (Next d t) h b)
  => (t -> body)
  -> Arrow p P s (Env r ** V a) (Interp b)
boundExpr body =
  boundSequent @p @d @r @a @(Single b) @t @h (assemble @p @P @(Next d t) . body)

-- Collect the bound outputs before the captured outputs.
{-# INLINE boundCoexpr #-}
boundCoexpr
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) d r b (a :: SYN p s) t h body
   . (Match d b t h r, Profunctor (Arrow p s N), Assemble p N (Next d t) body (Coexpr @p (Next d t) h a))
  => (t -> body)
  -> Arrow p s N (Interp a) (C b ** Env r)
boundCoexpr body =
  boundCosequent @p @d @r @b @(Single a) @t @h (assemble @p @N @(Next d t) . body)

-- Polarised sequencing

-- | A continuation with no other inputs is just a negative morphism.
thenClosed :: (Corepresentable p) => p x (p %% a) -> p a b -> p x b
thenClosed m k = rmap (coindex k) m

-- | Run a computation while carrying the other inputs of its continuation.
-- The result may be any negative object, including a command.
{-# INLINE thenOpen #-}
thenOpen
  :: forall {v} {c} {vv} {cc} (p :: Model @c @v cc vv) x a g b
   . (Corepresentable p, Strong Tensor (Restricted (Induced p)), Ob x)
  => Restricted (Induced p) g a -> Restricted p (x ** a) b -> Restricted p (x ** g) b
thenOpen m (Restricted k) = case second' @x m of
  Restricted (Induced f) -> Restricted (thenClosed f k)

-- | Feed the first output to a suspended input, carrying the others on the right.
-- After carrying the outputs, sequencing is exactly thenClosed in Op p.
{-# INLINE beforeOpen #-}
beforeOpen
  :: forall {v} {c} {vv} {cc} (p :: Model @c @v cc vv) y b delta a
   . (Representable p, Strong RightTensor (Restricted (Coinduced p)), Ob y)
  => Restricted p a (b ** y) -> Restricted (Coinduced p) b delta -> Restricted p a (delta ** y)
beforeOpen (Restricted m) k = case first' @y k of
  Restricted (Coinduced f) -> Restricted (unOp (thenClosed (Op f) (Op m)))
