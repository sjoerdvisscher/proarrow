{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Internal module of "Proarrow.Tools.SMC": patterns and binders. It exports everything, also what
-- the public module keeps hidden.
module Proarrow.Tools.SMC.Internal.Pattern where

import Data.Kind (Constraint, Type)
import Data.Type.Equality (type (~~))
import GHC.TypeNats (Nat, type (+))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal (..), Tensor)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (..))
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Category.Monoidal.Strength (Strong (..))
import Proarrow.Core (CAT, CategoryOf (..), Hom, Profunctor (..), Promonad (..), arr, type (+->))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted
  ( Plain
  , ViaForget
  , plain
  , pattern ViaForget
  )
import Prelude (($), type (~))

import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Induced (Induced (..))
import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

-- A computation bind needs a negative continuation. First infer the
-- body's formula with ToExpr, then introduce Up only for a value.
type AsComputation :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv). SYN p s -> SYN p N -> Constraint
class AsComputation @p a b | a -> b where
  asComputation :: Expr @p d g a -> Expr @p d g b

instance (Corepresentable p, Profunctor vv, b ~ Up a) => AsComputation @p (a :: SYN (p :: Model @c @v cc vv) P) b where
  asComputation = give

instance (b ~ a) => AsComputation @p (a :: SYN (p :: Model @c @v cc vv) N) b where
  asComputation x = x

-- Infer the formula before deciding whether to introduce Up.
toComputation
  :: forall p t d g b a. (ToExpr t d g a, AsComputation a b) => t -> Expr @p d g b
toComputation t = asComputation @p @a (toExpr t)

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
  , ToExpr body (Next 0 t) h result
  , AsComputation result neg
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
  case runExpr @(ViaForget p) @a @neg (toComputation @(ViaForget p) . k) of
    ViaForget f -> f

-- | Compile a positive input pattern and a polarised body. A positive
-- result gives a morphism in the value category. A negative result
-- gives an arrow of @p@. The body determines which structure it needs.
{-# INLINE runExpr #-}
runExpr
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p P) (b :: SYN p s) t h body
   . (Monoidal v, KnownObj a, Profunctor (Arrow p P s), Match 0 a t h '[], ToExpr body (Next 0 t) h b)
  => (t -> body)
  -> Arrow p P s (V a) (Interp b)
runExpr k =
  unSequent (muTilde @a (toExpr @p . k) :: Judgement p 0 (Single a) (Single b))

-- | Compile a value morphism with both endpoints embedded by 'F'.
-- The surrounding morphism type determines both objects. Use 'runExpr'
-- for a structured input pattern or a computation result.
{-# INLINE runExpr1 #-}
runExpr1
  :: forall {v} {c} {cc} {vv} (p :: Model @c @v cc vv) (a :: v) b t h body
   . (Monoidal v, Profunctor vv, Ob a, Match @p 0 (F a) t h '[], ToExpr @p body (Next 0 t) h (F b))
  => (t -> body) -> vv a b
runExpr1 = runExpr @p @(F a) @(F b)

-- | Compile a positive input and result to a base arrow. Only operations
-- that use dialogue structure require it.
-- Equivalent to @unId . runExpr \@(Plain Pole) \@a \@b@.
{-# INLINE toSMC #-}
toSMC
  :: forall {k} (a :: POS k) (b :: POS k) t h body
   . (Monoidal k, KnownObj a, Match 0 a t h '[], ToExpr body (Next 0 t) h b)
  => (t -> body) -> V a ~> V b
toSMC k = unId (runExpr @(Plain Pole) @a @b k)

-- | 'toSMC' with both endpoints embedded by 'F'.
{-# INLINE toSMC1 #-}
toSMC1
  :: forall {k} (a :: k) b t h body
   . (Monoidal k, Ob a, Match @(Plain Pole) 0 (F a) t h '[], ToExpr @(Plain Pole) body (Next 0 t) h (F b))
  => (t -> body) -> a ~> b
toSMC1 = toSMC @(F a) @(F b)

-- | Bind an output pattern and interpret a coexpression. A positive
-- input gives a command and a negative input gives a stack arrow.
-- As in 'runExpr', the formula arguments are in source-to-target order.
{-# INLINE runCoexpr #-}
runCoexpr
  :: forall {v} {c} {s} {cc} {vv} (p :: Model @c @v cc vv) (a :: SYN p s) (b :: SYN p N) t h body
   . ( Monoidal c
     , KnownObj b
     , Profunctor (Arrow p s N)
     , Match 0 b t h '[]
     , Assemble p N (Next 0 t) body (Coexpr @p (Next 0 t) h a)
     )
  => (t -> body)
  -> Arrow p s N (Interp a) (C b)
runCoexpr k =
  unSequent (mu @b (assemble @p @N @(Next 0 t) . k) :: Judgement p 0 (Single a) (Single b))

infixr 2 -<

-- The input and result agree on the interpretation. Assemble the
-- arguments once, then choose the arrow from the model of the result.
type ApplyArrow
  :: forall {c} {v} {j} {hh} {ii} {q :: Model @j @v ii hh} {s}. (c +-> v) -> c -> SYN q P -> SYN q s -> Constraint
class ApplyArrow (p :: c +-> v) (y :: c) (b :: SYN (q :: Model @j @v ii hh) P) (r :: SYN q s) where
  applyArrow :: forall (a :: SYN q P) d g e. p (V a) y -> Expr e g a -> Expr d g r

instance
  (p ~ Hom k, CategoryOf k, y ~ V b, r ~~ b)
  => ApplyArrow (p :: CAT k) y (b :: POS k) r
  where
  applyArrow f (Sequent u) = Sequent (rmap f u)

-- An explicitly wrapped arrow is already in the identity promonad.
instance
  {-# INCOHERENT #-}
  (CategoryOf k, y ~ V b, r ~~ Up b)
  => ApplyArrow (Id :: CAT k) y (b :: SYN (ViaForget Id) P) r
  where
  applyArrow @a f = liftExpr @(Up b) @a (ViaForget f)

instance
  {-# OVERLAPPING #-}
  (CategoryOf k, p ~~ Hom k, y ~~ V b, r ~~ Up b)
  => ApplyArrow p y (b :: SYN (ViaForget (Id :: CAT k)) P) r
  where
  applyArrow @a f = liftExpr @(Up b) @a (ViaForget (Id f))

instance
  {-# INCOHERENT #-}
  (Promonad p, q ~~ p, y ~~ V b, r ~~ Up b)
  => ApplyArrow q y (b :: SYN (ViaForget p) P) r
  where
  applyArrow @a f = liftExpr @(Up b) @a (ViaForget f)

instance
  (Corepresentable p, y ~ (p %% V b), r ~~ Up b)
  => ApplyArrow p y (b :: SYN (Plain p) P) r
  where
  applyArrow @a f = liftExpr @(Up b) @a (plain f)

-- A closed action has no input variable to identify the model.
type ClosedAction :: forall {c} {v} {j} {hh} {ii}. Type -> (c +-> v) -> Model @j @v ii hh -> Constraint
type family ClosedAction t p q where
  ClosedAction () (p :: CAT k) q = (q ~~ ViaForget p)
  ClosedAction t p q = ()

-- | Specify the positive formula returned by an arrow. For example,
-- @lift \@(F b :** F c) f x@ exposes both factors of a tensor.
-- 'liftExpr' specifies the whole result, including its polarity.
{-# INLINE lift #-}
lift
  :: forall {c} {v} {j} {hh} {ii} {q :: Model @j @v ii hh} (b :: SYN q P) (p :: c +-> v) x y t r d g e (a :: SYN q P)
   . (ClosedAction t p q, ToExpr @q t e g a, x ~ V a, ApplyArrow p y b r)
  => p x y -> t -> Expr @q d g r
lift f t = applyArrow @p @y @b @r @a f (toExpr @q @t @e @g @a t)

-- | @f -< x@ is @lift \@(F _) f x@. Disable @Arrows@ to use this syntax.
{-# INLINE (-<) #-}
(-<)
  :: forall {c} {v} (p :: c +-> v) x y t {j} {hh} {ii} {q :: Model @j @v ii hh} {b} r d g e (a :: SYN q P)
   . (ClosedAction t p q, ToExpr @q t e g a, x ~ V a, ApplyArrow p y (F b :: SYN q P) r)
  => p x y -> t -> Expr @q d g r
(-<) = lift @(F b :: SYN q P) @p @x @y @t @r @d @g @e @a

-- | The identity morphism, named as in Haskell's arrow notation.
-- An alias for 'Proarrow.Core.id'; @returnA -< x@ embeds the input by 'F'.
{-# INLINE returnA #-}
returnA :: (Promonad p, Ob a) => p a a
returnA = id

-- | The next fresh id after a pattern. Each variable takes one id,
-- from left to right. Units and tuple constructors take none.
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
  in lmap wiring (unSequent (body vars))

-- Pattern wiring expects the fresh variable last. Only a nonempty
-- captured context needs a swap to put the input focus first.
class (KnownCtx h) => PlaceInput (h :: Context p) where
  placeInput :: forall (a :: SYN p P). (KnownObj a) => ObjectOf (Focused a h) ~> (Env h ** V a)
instance (Monoidal v) => PlaceInput ('[] :: Context (p :: Model @c @v cc vv)) where
  placeInput @a = withSynOb @p @a leftUnitorInv
instance (M.SymMonoidal v, KnownCtx (x ': xs)) => PlaceInput ((x ': xs) :: Context (p :: Model @c @v cc vv)) where
  placeInput @a = withSynOb @p @a (withCtxOb @p @(x ': xs) (M.swap @v @(V a) @(Env (x ': xs))))

{-# INLINE muTilde #-}
muTilde
  :: forall {v} {c} {s} {cc} {vv} {p :: Model @c @v cc vv} (a :: SYN p P) {depth} {t} {hs} {h} {e :: Interface p s}
   . (Monoidal v, KnownObj a, PlaceInput h, Match depth a t hs h, Profunctor (Arrow p P s))
  => (t -> Judgement p (Next depth t) (Open hs) e)
  -> Judgement p depth (Focused a h) e
muTilde body =
  Sequent (lmap (placeInput @p @h @a) (boundSequent @p @depth @h @a @e @t @hs body))

-- | Abstract a stack pattern over an open output context. The body
-- can still use its value inputs and any other outputs in scope.
{-# INLINE mu #-}
mu
  :: forall {v} {c} {s} {cc} {vv} {p :: Model @c @v cc vv} (b :: SYN p N) {depth} {t} {g :: Interface p s} {ds} {d}
   . (Profunctor (Arrow p s N), Monoidal c, KnownObj b, KnownCtx d, Match depth b t ds d)
  => (t -> Judgement p (Next depth t) g (Open ds))
  -> Judgement p depth g (Focused b d)
mu body =
  let (stacks, wiring) = patternWiring @p @depth @b @t @ds @d
      f = rmap wiring (unSequent (body stacks))
  in Sequent (ctxCase @p @d (withSynOb @p @b (rmap leftUnitor f)) f)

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

-- Each component gets a fresh id. Remove the right component first
-- because it introduced the newest ports in the body.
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
  patternWiring = ((), withCtxOb @p @h (rightUnitorInv @c @(Env h)))

instance
  ( Monoidal c
  , KnownCtx r
  , KnownObj a
  , KnownObj b
  , Match (Next d x) b y h m
  , Match d a x m r
  )
  => MatchPair @(p :: Model @c @v cc vv) d (a :## b) x y h r
  where
  pairWiring =
    let (x, l) = patternWiring @p @d @a @x @m @r
        (y, f) = patternWiring @p @(Next d x) @b @y @h @m
        b = synOb @p @b
    in ((x, y), M.associator' (ctxOb @p @r) (synOb @p @a) b . (l M.** b) . f)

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
  (Chirality (Base p), KnownCtx r, KnownObj a, KnownObj b, Match d (CoNeg a :** CoNeg b) (x, y) h r)
  => MatchPair @p d (CoNeg (a :## b)) x y h r
  where
  pairWiring = withSynOb @p @a $ withSynOb @p @b $ case patternWiring @p @d @(CoNeg a :** CoNeg b) @(x, y) @h @r of
    (xy, f) -> (xy, f . (ctxOb @p @r M.** M.unparRep @(Negation (Base p)) @(OP (C a)) @(OP (C b))))

instance (Chirality (Base p), KnownCtx h, h ~ r) => Match @(p :: Model @c @v cc vv) d (CoNeg Bottom) () h r where
  patternWiring = ((), withCtxOb @p @h (M.rightUnitorWith @(Env h) (M.unpar0Rep @(Negation (Base p)))))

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
  boundSequent @p @d @r @a @(Single b) @t @h (toExpr @p . body)

-- Polarised sequencing

-- | A continuation with no other inputs is just a negative morphism.
thenClosed :: (Corepresentable p) => p x (p %% a) -> p a b -> p x b
thenClosed m k = rmap (coindex k) m

-- | Run a computation while carrying the other inputs of its continuation.
-- The result may be any negative object, including a command.
{-# INLINE thenOpen #-}
thenOpen
  :: forall {v} {c} (p :: c +-> v) x a g b
   . (Corepresentable p, Strong Tensor (Induced p), Ob x, Ob a)
  => p g (p %% a) -> p (x ** a) b -> p (x ** g) b
thenOpen m = thenClosed (unInduced (act @Tensor @(Induced p) @x (Induced @a m)))
