{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeFamilyDependencies #-}

-- | Internal module of "Proarrow.Tools.Sequent": patterns and binders. It exports everything, also what
-- the public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Pattern where

import Data.Kind (Constraint, Type)
import GHC.TypeNats (Nat, type (+))
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP))
import Proarrow.Category.Monoidal (Monoidal, Premonoidal (..))
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Chirality (Chirality (Negation))
import Proarrow.Category.Monoidal.Dialogue (Pole)
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Prelude (Ordering (GT), snd, ($), type (~))

import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax
import Proarrow.Tools.Sequent.Internal.Term

-- Assemble the body before deciding whether it needs a shift. Values
-- return through Up, stacks resume through Dn, and commands pass through.
class AsComputation term command | term -> command where
  asComputation :: term -> command

instance
  (Corepresentable p, b ~ Up a)
  => AsComputation (Expr @p sc d g (a :: Form (p :: Model c v) P)) (Expr @p sc d g (b :: Form p N))
  where
  asComputation = give

instance
  (Representable p, a ~ Dn b)
  => AsComputation (Coexpr @p sc d g (b :: Form (p :: Model c v) N)) (Coexpr @p sc d g (a :: Form p P))
  where
  asComputation = receive

instance AsComputation (Judgement p sc d (g :: Interface p P) (h :: Interface p N)) (Judgement p sc d g h) where
  asComputation x = x

type ToComputation p side sc d t result command =
  (Assemble p side sc d t result, AsComputation result command)

toComputation
  :: forall sc p side d t result command. (ToComputation p side sc d t result command) => t -> command
toComputation t = asComputation (assemble @p @side @sc @d t)

-- | Instantiate a runner's pattern or result at a fresh scope. The
-- template uses @()@ for the scope of each judgement. Constants have
-- no ports, so concrete arrows pass through unchanged.
type Scoped :: Type -> Type -> Type
type family Scoped s t = r | r -> t where
  Scoped s (x, y) = (Scoped s x, Scoped s y)
  Scoped s (x, y, z) = (Scoped s x, Scoped s y, Scoped s z)
  Scoped s (u, v, w, x) = (Scoped s u, Scoped s v, Scoped s w, Scoped s x)
  Scoped s (u, v, w, x, y) = (Scoped s u, Scoped s v, Scoped s w, Scoped s x, Scoped s y)
  Scoped s (u, v, w, x, y, z) = (Scoped s u, Scoped s v, Scoped s w, Scoped s x, Scoped s y, Scoped s z)
  Scoped s () = ()
  Scoped s (Judgement p () n (g :: Interface p i) (a :: Interface p j)) = Judgement p s n g a
  Scoped s ((q :: CAT k) a b) = q a b

-- | At the private instantiation @()@ the pattern and body must be unchanged.
type Root :: forall {p} {s}. Form p s -> Type -> Ports p s -> Type -> Constraint
type Root a t h body = (Shape a t, ReadyMatch a t h, Scoped () t ~ t, Scoped () body ~ body)

-- Let the scoped lambda reveal its pattern before Match defaults to one
-- port. Both instances use the same wiring. The overlap delays selection
-- while a tensor could still be matched by a pair.
class (Match () 0 a t h '[]) => ReadyMatch (a :: Form p s) t h
instance (Match () 0 (a :** b) (x, y) h '[]) => ReadyMatch (a :** b) (x, y) h
instance {-# OVERLAPPABLE #-} (Match () 0 a t h '[]) => ReadyMatch a t h

-- A unit pattern introduces no ports.
type Shape :: Form p side -> Type -> Constraint
class Shape a t
instance (t ~ ()) => Shape I t
instance {-# OVERLAPPABLE #-} Shape (a :: Form p side) t

{-# INLINE runComputation #-}
runComputation
  :: forall {v} {c} (p :: Model c v) (a :: Form p P) (b :: Form p N) t h body result
   . ( Monoidal v
     , Profunctor p
     , KnownObj a
     , Match () 0 a t h '[]
     , ToComputation p P () (Next 0 t) body result (Expr @p () (Next 0 t) h b)
     )
  => (t -> body) -> p (V a) (C b)
runComputation k =
  unSequent (muTilde @a (toComputation @() @p @P @(Next 0 t) @body @result . k) :: Judgement p () 0 (Single a) (Single b))

-- The formulas depend on p, so quantify it implicitly and expose it
-- after the formulas through model ~ p.

-- | Compile a positive input pattern and a polarised body. A positive
-- result gives a morphism in the value category. A negative result
-- gives an arrow of @p@. The body determines which structure it needs.
{-# INLINE runExpr #-}
runExpr
  :: forall {v} {c} {p :: Model c v} {s} (a :: Form p P) (b :: Form p s) model t h body
   . ( model ~ p
     , Root a t h body
     , Monoidal v
     , KnownObj a
     , IsArrow (Arrow p P s)
     , Profunctor (Arrow p P s)
     , ToExpr body () (Next 0 t) h b
     )
  => (forall r. Scoped r t -> Scoped r body)
  -> Native (Arrow p P s) (V a) (Interp b)
runExpr k =
  unSequent (muTilde @a (assemble @p @P @() @(Next 0 t) . k @()) :: Judgement p () 0 (Single a) (Single b))

-- | Compile a value morphism with both endpoints embedded by 'F'.
-- The surrounding morphism type determines both objects. Use 'runExpr'
-- for a structured input pattern or a computation result.
{-# INLINE runExpr1 #-}
runExpr1
  :: forall {v} {c} (a :: v) b (p :: Model c v) t h body
   . (Root (F a :: Form p P) t h body, Monoidal v, Ob a, ToExpr @p body () (Next 0 t) h (F b))
  => (forall r. Scoped r t -> Scoped r body) -> (a ~> b)
runExpr1 = runExpr @(F a) @(F b) @p @t @h @body

-- | Compile a program in the identity model to a base arrow. For output
-- formula @b@ the body can return a value of type @b@ or a computation
-- of type @Up b@, such as a feedback loop. Both denote the same object.
{-# INLINE runSqt #-}
runSqt
  :: forall {k} (a :: POS k) (b :: POS k) t h body result
   . ( Root a t h body
     , Monoidal k
     , KnownObj a
     , ToComputation (Id :: CAT k) P () (Next 0 t) body result (Expr @Id () (Next 0 t) h (Up b))
     )
  => (forall r. Scoped r t -> Scoped r body) -> V a ~> V b
runSqt k = unId (runComputation @Id @a @(Up b) @t @h @body @result (k @()))

-- | 'runSqt' with both endpoints embedded by 'F'.
{-# INLINE runSqt1 #-}
runSqt1
  :: forall {k} (a :: k) b t h body result
   . ( Root (F a :: POS k) t h body
     , Monoidal k
     , Ob a
     , ToComputation (Id :: CAT k) P () (Next 0 t) body result (Expr @Id () (Next 0 t) h (Up (F b)))
     )
  => (forall r. Scoped r t -> Scoped r body) -> a ~> b
runSqt1 = runSqt @(F a) @(F b) @t @h @body

-- | Compile a positive input and result to a base arrow. Only operations
-- that use dialogue structure require it.
-- Equivalent to @runExpr \@a \@b \@Pole@.
{-# INLINE toPole #-}
toPole
  :: forall {k} (a :: DialogueForm k P) (b :: DialogueForm k P) t h body
   . (Root a t h body, Monoidal k, KnownObj a, ToExpr body () (Next 0 t) h b)
  => (forall r. Scoped r t -> Scoped r body) -> V a ~> V b
toPole = runExpr @a @b @Pole @t @h @body

-- | 'toPole' with both endpoints embedded by 'F'.
{-# INLINE toPole1 #-}
toPole1
  :: forall {k} (a :: k) b t h body
   . ( Root (F a :: DialogueForm k P) t h body
     , Monoidal k
     , Ob a
     , ToExpr @Pole body () (Next 0 t) h (F b)
     )
  => (forall r. Scoped r t -> Scoped r body) -> a ~> b
toPole1 = toPole @(F a) @(F b) @t @h @body

-- | Bind an output pattern and interpret a coexpression. A positive
-- input gives a command and a negative input gives a stack arrow.
-- As in 'runExpr', the formula arguments are in source-to-target order.
{-# INLINE runCoexpr #-}
runCoexpr
  :: forall {v} {c} {p :: Model c v} {s} (a :: Form p s) (b :: Form p N) model t h body
   . ( model ~ p
     , Root b t h body
     , Monoidal c
     , KnownObj b
     , IsArrow (Arrow p s N)
     , Profunctor (Arrow p s N)
     , ToCoexpr @p body () (Next 0 t) h a
     )
  => (forall r. Scoped r t -> Scoped r body)
  -> Native (Arrow p s N) (Interp a) (C b)
runCoexpr k =
  unSequent (mu @b (assemble @p @N @() @(Next 0 t) . k @()) :: Judgement p () 0 (Single a) (Single b))

-- | Compile a stack morphism with both endpoints embedded by 'G'.
-- Use 'runCoexpr' for a structured output pattern or a positive input.
{-# INLINE runCoexpr1 #-}
runCoexpr1
  :: forall {v} {c} (a :: c) b (p :: Model c v) t h body
   . (Root (G b :: Form p N) t h body, Monoidal c, Ob b, ToCoexpr @p body () (Next 0 t) h (G a))
  => (forall r. Scoped r t -> Scoped r body) -> (a ~> b)
runCoexpr1 = runCoexpr @(G a) @(G b) @p @t @h @body

-- | The identity morphism, named as in Haskell's arrow notation.
-- An alias for 'Proarrow.Core.id'; @returnA -$ x@ returns a computation of type @Up (F _)@.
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
  :: forall {v} {c} (p :: Model c v) {s}. Type -> Nat -> Form p s -> Type -> Ports p s -> Ports p s -> Constraint
class Match @p sc d a t h r where
  patternWiring :: (t, Binding (Interp a) h r)

-- A bare statement introduces no port. Use the same wiring as an
-- unused variable or covariable, except at the structural unit.
data Ignore = Ignore

instance {-# OVERLAPPABLE #-} (BindVarBy GT d a h r) => Match @p sc d (a :: Form p s) Ignore h r where
  patternWiring = (Ignore, bindVarBy @p @GT @d @a @h @r)

instance (Match sc d I () h r) => Match @p sc d (I :: Form p s) Ignore h r where
  patternWiring = (Ignore, snd (patternWiring @p @sc @d @I @() @h @r))

-- Supply a pattern to a body with any number of outputs.
{-# INLINE boundSequent #-}
boundSequent
  :: forall {sc} {v} {c} (p :: Model c v) {s} d r a (delta :: Interface p s) t h
   . (Match sc d a t h r, Profunctor (Arrow p P s))
  => (t -> Judgement p sc (Next d t) (Open h) delta)
  -> Arrow p P s (Env r ** V a) (ObjectOf delta)
boundSequent body =
  let (vars, wiring) = patternWiring @p @sc @d @a @t @h @r
  in case body vars of Judged f -> lmap wiring f

-- | Abstract a value pattern over an open input context. The body
-- can still use its other inputs and any captured outputs.
{-# INLINE muTilde #-}
muTilde
  :: forall {sc} {v} {c} {p :: Model c v} {s} (a :: Form p P) {depth} {t} {hs} {h} {e :: Interface p s}
   . (Monoidal v, KnownObj a, KnownCtx h, Match sc depth a t hs h, Profunctor (Arrow p P s))
  => (t -> Judgement p sc (Next depth t) (Open hs) e)
  -> Judgement p sc depth (Focused a h) e
muTilde body =
  let f = boundSequent @p @depth @h @a @e @t @hs body
  in Judged (ctxCase @p @h (withSynOb @p @a (lmap leftUnitorInv f)) f)

-- Expose the bound outputs on the left of the captured outputs.
{-# INLINE boundCosequent #-}
boundCosequent
  :: forall {sc} {v} {c} (p :: Model c v) {s} d r b (g :: Interface p s) t h
   . (Match sc d b t h r, Profunctor (Arrow p s N))
  => (t -> Judgement p sc (Next d t) g (Open h))
  -> Arrow p s N (ObjectOf g) (C b ** Env r)
boundCosequent body =
  let (stacks, wiring) = patternWiring @p @sc @d @b @t @h @r
  in case body stacks of Judged f -> rmap wiring f

-- | Abstract a stack pattern over an open output context. The body
-- can still use its value inputs and any other outputs in scope.
{-# INLINE mu #-}
mu
  :: forall {sc} {v} {c} {p :: Model c v} {s} (b :: Form p N) {depth} {t} {g :: Interface p s} {ds} {d}
   . (Profunctor (Arrow p s N), Monoidal c, KnownObj b, KnownCtx d, Match sc depth b t ds d)
  => (t -> Judgement p sc (Next depth t) g (Open ds))
  -> Judgement p sc depth g (Focused b d)
mu body =
  let f = boundCosequent @p @depth @d @b @g @t @ds body
  in Judged (ctxCase @p @d (withSynOb @p @b (rmap rightUnitor f)) f)

-- A pair pattern must wait for the focus formula before choosing
-- between a tensor and an embedded pair. Otherwise the single-port
-- fallback can commit to one variable during focus inference.
type MatchPair
  :: forall {v} {c} (p :: Model c v) {s}
   . Type -> Nat -> Form p s -> Type -> Type -> Ports p s -> Ports p s -> Constraint
class MatchPair @p sc d (a :: Form p s) x y h r where
  pairWiring :: ((x, y), Binding (Interp a) h r)

instance (MatchPair @p sc d a x y h r) => Match @p sc d (a :: Form p s) (x, y) h r where
  patternWiring = pairWiring @p @sc @d @a @x @y @h @r

-- Default an unconstrained lambda argument to one port. A known tuple
-- goes through MatchPair even if its formula is still unknown.
instance
  {-# INCOHERENT #-}
  ( t ~ Judgement p sc (DepthOf t) g delta
  , g ~ TermPort P (Local d a) a
  , delta ~ TermPort N (Local d a) a
  , ObjectOf g ~ Interp a
  , ObjectOf delta ~ Interp a
  , SameSide p s
  , KnownObj a
  , BindVar d a h r
  )
  => Match @p sc d (a :: Form p s) t h r
  where
  patternWiring = (Sequent (synOb @p @a), bindVar @p @d @a @h @r)

instance (Monoidal v, KnownCtx h, h ~ r) => Match @(p :: Model c v) sc d (I :: Form p P) () h r where
  patternWiring = ((), withCtxOb @p @h (rightUnitor @v @(Env h)))

instance
  ( Monoidal v
  , KnownCtx r
  , KnownObj a
  , KnownObj b
  , Match sc (Next d x) b y h m
  , Match sc d a x m r
  )
  => MatchPair @(p :: Model c v) sc d (a :** b :: Form p P) x y h r
  where
  pairWiring =
    let (x, l) = patternWiring @p @sc @d @a @x @m @r
        (y, f) = patternWiring @p @sc @(Next d x) @b @y @h @m
        b = synOb @p @b
    in ((x, y), f . (l M.** b) . M.associatorInv' (ctxOb @p @r) (synOb @p @a) b)

instance (Monoidal c, KnownCtx h, h ~ r) => Match @(p :: Model c v) sc d (I :: Form p N) () h r where
  patternWiring = ((), withCtxOb @p @h (leftUnitorInv @c @(Env h)))

instance
  ( Monoidal c
  , KnownCtx r
  , KnownObj a
  , KnownObj b
  , Match sc (Next d y) a x h m
  , Match sc d b y m r
  )
  => MatchPair @(p :: Model c v) sc d (a :** b :: Form p N) x y h r
  where
  pairWiring =
    let (y, r) = patternWiring @p @sc @d @b @y @m @r
        (x, f) = patternWiring @p @sc @(Next d y) @a @x @h @m
        a = synOb @p @a
    in ((x, y), M.associatorInv' a (synOb @p @b) (ctxOb @p @r) . (a M.** r) . f)

-- An embedded object can be unpacked when the pattern determines its structure.
instance (a ~ Unit, Match sc d I () h r) => Match @p sc d (Atom a :: Form p s) () h r where
  patternWiring = patternWiring @p @sc @d @I @() @h @r

instance
  (a ~ (a1 ** a2), Match sc d (Atom a1 :** Atom a2) (x, y) h r)
  => MatchPair @p sc d (Atom a :: Form p s) x y h r
  where
  pairWiring = patternWiring @p @sc @d @(Atom a1 :** Atom a2) @(x, y) @h @r

instance
  (M.OplaxMonoidalRep (Negation p), KnownCtx r, KnownObj a, KnownObj b, Match sc d (Covalue a :** Covalue b) (x, y) h r)
  => MatchPair @p sc d (Covalue (a :** b)) x y h r
  where
  pairWiring = withSynOb @p @a $ withSynOb @p @b $ case patternWiring @p @sc @d @(Covalue a :** Covalue b) @(x, y) @h @r of
    (xy, f) -> (xy, f . (ctxOb @p @r M.** M.unparRep @(Negation p) @(OP (C a)) @(OP (C b))))

instance (M.OplaxMonoidalRep (Negation p), KnownCtx h, h ~ r) => Match @(p :: Model c v) sc d (Covalue I) () h r where
  patternWiring = ((), withCtxOb @p @h (M.rightUnitorWith @(Env h) (M.unpar0Rep @(Negation p))))

instance (Match sc d a ((x, y), z) h r) => Match @p sc d (a :: Form p s) (x, y, z) h r where
  patternWiring = let (((x, y), z), f) = patternWiring @p @sc @d @a @((x, y), z) @h @r in ((x, y, z), f)

instance (Match sc d a ((w, x), y, z) h r) => Match @p sc d (a :: Form p s) (w, x, y, z) h r where
  patternWiring = let (((w, x), y, z), f) = patternWiring @p @sc @d @a @((w, x), y, z) @h @r in ((w, x, y, z), f)

instance (Match sc d a ((v, w), x, y, z) h r) => Match @p sc d (a :: Form p s) (v, w, x, y, z) h r where
  patternWiring = let (((v, w), x, y, z), f) = patternWiring @p @sc @d @a @((v, w), x, y, z) @h @r in ((v, w, x, y, z), f)

instance (Match sc d a ((u, v), w, x, y, z) h r) => Match @p sc d (a :: Form p s) (u, v, w, x, y, z) h r where
  patternWiring = let (((u, v), w, x, y, z), f) = patternWiring @p @sc @d @a @((u, v), w, x, y, z) @h @r in ((u, v, w, x, y, z), f)

-- Supply the body's inputs from the captured context and the argument.
{-# INLINE boundExpr #-}
boundExpr
  :: forall sc {v} {c} (p :: Model c v) {s} d r a (b :: Form p s) t h body
   . (Match sc d a t h r, Profunctor (Arrow p P s), ToExpr body sc (Next d t) h b)
  => (t -> body)
  -> Arrow p P s (Env r ** V a) (Interp b)
boundExpr body =
  boundSequent @p @d @r @a @(Single b) @t @h (assemble @p @P @sc @(Next d t) . body)

-- Collect the bound outputs before the captured outputs.
{-# INLINE boundCoexpr #-}
boundCoexpr
  :: forall sc {v} {c} (p :: Model c v) {s} d r b (a :: Form p s) t h body
   . (Match sc d b t h r, Profunctor (Arrow p s N), ToCoexpr @p body sc (Next d t) h a)
  => (t -> body)
  -> Arrow p s N (Interp a) (C b ** Env r)
boundCoexpr body =
  boundCosequent @p @d @r @b @(Single a) @t @h (assemble @p @N @sc @(Next d t) . body)
