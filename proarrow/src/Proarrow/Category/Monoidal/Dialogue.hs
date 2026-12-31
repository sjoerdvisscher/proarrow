{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Dialogue categories (Melliès): symmetric monoidal categories with a tensorial negation 'Dual',
-- where morphisms @a ** b ~> Dual c@ correspond to @a ~> Dual (b ** c)@ ('linDist'). Unlike in a
-- *-autonomous category, double negation @'Dual' ('Dual' a) ~> a@ need not exist: only its inverse
-- 'doubleNegInv' does, which 'tripleNeg' undoes on a dual. Any closed category with a chosen
-- answer object is one, with @'Dual' a = a ~~> r@, which is why the continuation passing
-- reading of System L in "Proarrow.Tools.Sequent" needs no more than this.
--
-- The *-autonomous categories of "Proarrow.Category.Monoidal.StarAutonomous" are the dialogue
-- categories whose double negation is an isomorphism.
module Proarrow.Category.Monoidal.Dialogue where

import Data.Kind (Constraint)
import Type.Reflection (SomeTypeRep (..), typeRep, typeRepTyCon, pattern App)
import Prelude (($))
import Prelude qualified as P

import Proarrow.Category.Instance.Bool (BOOL (..), Booleans (..), Not)
import Proarrow.Category.Instance.Free
  ( Elem
  , Elems
  , FREE (..)
  , Free (..)
  , FreeChild (..)
  , HasStructure (..)
  , IsFreeOb (..)
  , Lower
  , WithShow
  , checkFree
  , freeObjectPair
  , fromAll
  , withLowerOb
  )
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Instance.Product ((:**:) (..))
import Proarrow.Category.Instance.Unit qualified as U
import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , SymMonoidal (..)
  , UnitF
  , swap
  , type (**!)
  )
import Proarrow.Category.Monoidal.Strictified (Strictified (..), obj1, singleton)
import Proarrow.Core (CAT, CategoryOf (..), Kind, Obj, Profunctor (..), Promonad (..), UN, obj, type (+->))
import Proarrow.Limit.BinaryProduct ()
import Proarrow.Object (SomeOf (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Proarrow.Tools.Laws (Bijection (..), Law (..), Laws (..), bijection, (===))

-- | A symmetric monoidal category with a tensorial pole at @Dual Unit@.
-- 'curryDual' represents @Hom(a ** b, Dual Unit)@ by @Hom(a, Dual b)@,
-- with inverse 'uncurryDual'. At the unit, evaluation must be the right
-- unitor on @Dual Unit@. This fixes the identification of the pole with
-- the dual of the unit. The representation determines the action on arrows,
-- distribution and double-negation introduction. Optimised implementations
-- must agree with the defaults. Instances giving the distribution directly
-- recover the pole by specialising it to the unit.
--
-- See 'DialogueStructures' and @Proarrow.Testing.Laws.testDialogue@.
class (SymMonoidal k) => Dialogue k where
  -- | The dual of an object.
  type Dual (a :: k) :: k

  -- | Recovers @'Ob' ('Dual' a)@ from the objecthood of @a@.
  withObDual :: (Ob (a :: k)) => ((Ob (Dual a)) => r) -> r

  -- | Curry a pairing into the chosen dual.
  curryDual :: (Ob (a :: k), Ob b) => a ** b ~> Dual Unit -> a ~> Dual b
  curryDual @a @b f = dual (rightUnitorInv @k @b) . linDist @k @a @b @Unit f

  -- | Evaluate a consumer on an argument.
  applyDual :: (Ob (a :: k)) => Dual a ** a ~> Dual Unit
  applyDual @a = withObDual @k @a (linDistInv @k @(Dual a) @a @Unit (dual (rightUnitor @k @a)))

  -- | 'Dual'\'s contravariant action on arrows.
  dual :: (a :: k) ~> b -> Dual b ~> Dual a
  dual f = repMap @Pole (Op f)

  -- | Linear distribution: transposes a tensor factor across the dual.
  linDist :: (Ob (a :: k), Ob b, Ob c) => a ** b ~> Dual c -> a ~> Dual (b ** c)
  linDist @a @b @c = linDistDefault @a @b @c

  -- | Inverse to 'linDist'.
  linDistInv :: (Ob (a :: k), Ob b, Ob c) => a ~> Dual (b ** c) -> a ** b ~> Dual c
  linDistInv @a @b @c = linDistInvDefault @a @b @c

  -- | Double-negation introduction. Defaults to 'doubleNegInvDefault'.
  doubleNegInv :: (Ob (a :: k)) => a ~> Dual (Dual a)
  doubleNegInv @a = doubleNegInvDefault @a

  {-# MINIMAL withObDual, ((curryDual, applyDual) | (dual, linDist, linDistInv)) #-}

-- | The uncurried pairing. Its two representations are related by symmetry.
type Pole :: forall k. OPPOSITE k +-> k
data Pole a b where
  Pole :: (Ob a, Ob b) => (a ** b ~> Dual Unit) -> Pole a (OP b)

instance (Dialogue k) => Profunctor (Pole @k) where
  dimap f (Op g) (Pole h) = Pole (h . (f ** g)) \\ f \\ g
  r \\ Pole _ = r

instance (Dialogue k) => Representable (Pole @k) where
  type Pole % b = Dual (UN OP b)
  index @a @b (Pole f) = curryDual @k @a @(UN OP b) f
  repUniv @(OP b) = withObDual @k @b (Pole (applyDual @k @b))

instance (Dialogue k) => Corepresentable (Pole @k) where
  type Pole %% a = OP (Dual a)
  coindex @a @b (Pole f) = Op (curryDual @k @(UN OP b) @a (f . swap @k @(UN OP b) @a))
  corepUniv @a = withObDual @k @a (Pole (applyDual @k @a . swap @k @a @(Dual a)))

-- | Inverse of 'curryDual'.
uncurryDual :: forall {k} (b :: k) a. (Dialogue k, Ob b) => (a ~> Dual b) -> a ** b ~> Dual Unit
uncurryDual f = applyDual @k @b . (f ** obj @b)

linDistDefault :: forall {k} (a :: k) b c. (Dialogue k, Ob a, Ob b, Ob c) => (a ** b ~> Dual c) -> a ~> Dual (b ** c)
linDistDefault f = withOb2 @k @b @c (curryDual @k @a @(b ** c) (uncurryDual @c f . associatorInv @k @a @b @c))

linDistInvDefault :: forall {k} (a :: k) b c. (Dialogue k, Ob a, Ob b, Ob c) => (a ~> Dual (b ** c)) -> a ** b ~> Dual c
linDistInvDefault f =
  withOb2 @k @a @b $
    withOb2 @k @b @c $
      curryDual @k @(a ** b) @c (uncurryDual @(b ** c) f . associator @k @a @b @c)

dualObj :: forall {k} (a :: k). (Dialogue k, Ob a) => Obj (Dual a)
dualObj = withObDual @k @a id

-- | Introduce double negation by transposing evaluation.
doubleNegInvDefault :: forall {k} (a :: k). (Dialogue k, Ob a) => a ~> Dual (Dual a)
doubleNegInvDefault = index (corepUniv @Pole @a)

-- | Exchange the two arguments of a pairing. In a continuation model
-- this is 'P.flip'. Applying the transpose twice
-- recovers the original arrow, even when 'doubleNegInv' is not invertible.
--
-- > transpose f = curryDual (uncurryDual f . swap)
--
-- Equivalently, use 'linDist' to view the pairing as a map from the unit
-- into the dual of a tensor, swap the factors, then use 'linDistInv'.
transpose :: forall {k} (a :: k) b. (Dialogue k, Ob a, Ob b) => (a ~> Dual b) -> b ~> Dual a
transpose f = dual f . doubleNegInv @k @b

-- | Triple negation elimination: a dual is a retract of its double negation, with 'doubleNegInv' as
-- the section, @'tripleNeg' . 'doubleNegInv' = 'id'@. For the computations of "Proarrow.Tools.Sequent"
-- it runs a computation of a computation into one, like @join@. It is an isomorphism only in a
-- *-autonomous category: in 'Data.Kind.Type' with answer object 'Prelude.Bool', @Dual ()@ has two
-- elements and @Dual (Dual (Dual ()))@ sixteen.
tripleNeg :: forall {k} (a :: k). (Dialogue k, Ob a) => Dual (Dual (Dual a)) ~> Dual a
tripleNeg = dual (doubleNegInv @k @a)

-- | The Kleisli extension of the double negation monad at a dual: a morphism out of @a@ into a dual,
-- extended to double negations of @a@. This is the bind of the continuation reading of System L in
-- "Proarrow.Tools.Sequent". It moves @a@ to the other side of the hom, @g ** y ~> Dual a@, and dualizes.
{-# INLINE bindDual #-}
bindDual
  :: forall {k} (g :: k) a y
   . (Dialogue k, Ob g, Ob a, Ob y)
  => g ** a ~> Dual y
  -> Dual (Dual a) ** g ~> Dual y
bindDual f =
  withObDual @k @a $
    withObDual @k @(Dual a) $
      linDistInv @k @(Dual (Dual a)) @g @y $
        dual $
          linDistInv @k @g @y @a (dual (swap @k @y @a) . linDist @k @g @a @y f)

linDistS
  :: forall {k} (a :: k) (b :: k) c. (Dialogue k, Ob c) => '[a, b] ~> '[Dual c] -> '[a] ~> '[Dual (b ** c)]
linDistS f@Str{} = singleton (linDist @k @a @b @c (unStr f))

linDistInvS
  :: forall {k} (a :: k) (b :: k) c. (Dialogue k, Ob b, Ob c) => '[a] ~> '[Dual (b ** c)] -> '[a, b] ~> '[Dual c]
linDistInvS f@Str{} = withObDual @k @c (Str (linDistInv @k @a @b @c (unStr f)) \\ obj1 @(Dual c))

-- | Par, the dual of the tensor of the duals.
type Par :: forall {k}. k -> k -> k
type Par a b = Dual (Dual a ** Dual b)

-- | Recovers @'Ob' ('Par' a b)@, and the objecthood of the duals it is made of, from the objecthood
-- of @a@ and @b@.
withObPar
  :: forall {k} (a :: k) b r. (Dialogue k, Ob a, Ob b) => ((Ob (Dual a), Ob (Dual b), Ob (Par a b)) => r) -> r
withObPar r = withObDual @k @a (withObDual @k @b (withOb2 @k @(Dual a) @(Dual b) (withObDual @k @(Dual a ** Dual b) r)))

-- | 'Par'\'s action on arrows.
par :: forall {k} (a :: k) b c d. (Dialogue k) => a ~> c -> b ~> d -> Par a b ~> Par c d
par f g = dual (dual f ** dual g)

-- | The symmetry of 'Par'.
parSwap :: forall {k} (a :: k) b. (Dialogue k, Ob a, Ob b) => Par a b ~> Par b a
parSwap = withObPar @a @b (dual (swap @k @(Dual b) @(Dual a)))

-- | Linear distributivity: the tensor distributes into the left of a 'Par'. Given the dual of
-- @a '**' b@, the @a@ turns it into the dual of @b@, which the 'Par' answers with @c@.
weakDistL :: forall {k} (a :: k) b c. (Dialogue k, Ob a, Ob b, Ob c) => a ** Par b c ~> Par (a ** b) c
weakDistL =
  withObPar @b @c
    ( withOb2 @k @a @b
        ( withObDual @k @(a ** b)
            ( withOb2 @k @a @(Par b c)
                ( linDist @k @(a ** Par b c) @(Dual (a ** b)) @(Dual c)
                    ( linDistInv @k @(Par b c) @(Dual b) @(Dual c) id
                        . (obj @(Par b c) ** linDistInv @k @(Dual (a ** b)) @a @b id)
                        . (obj @(Par b c) ** swap @k @a @(Dual (a ** b)))
                        . associator @k @(Par b c) @a @(Dual (a ** b))
                        . (swap @k @a @(Par b c) ** obj @(Dual (a ** b)))
                    )
                )
            )
        )
    )

-- | Linear distributivity on the other side, from 'weakDistL' by symmetry.
weakDistR :: forall {k} (a :: k) b c. (Dialogue k, Ob a, Ob b, Ob c) => Par a b ** c ~> Par a (b ** c)
weakDistR =
  withObPar @b @a
    ( withOb2 @k @c @b
        ( par (obj @a) (swap @k @c @b)
            . parSwap @(c ** b) @a
            . weakDistL @c @b @a
            . swap @k @(Par b a) @c
            . (parSwap @a @b ** obj @c)
        )
    )

-- | Curried evaluation. Using the left unitor directly keeps its free
-- syntax free of the coherence redex introduced by expanding 'linDist'.
dualityUnitSA :: forall {k} (a :: k). (Dialogue k, Ob a) => Unit ~> Dual (Dual a ** a)
dualityUnitSA =
  withObDual @k @a $
    withOb2 @k @(Dual a) @a $
      curryDual @k @Unit @(Dual a ** a) (applyDual @k @a . leftUnitor @k @(Dual a ** a))

-- | Evaluation at the tensorial pole.
dualityCounitSA :: forall {k} (a :: k). (Dialogue k, Ob a) => Dual a ** a ~> Dual Unit
dualityCounitSA = applyDual @k @a

instance Dialogue () where
  type Dual '() = '()
  withObDual r = r
  dual U.Unit = U.Unit
  linDist U.Unit = U.Unit
  linDistInv U.Unit = U.Unit
  doubleNegInv = U.Unit

instance Dialogue BOOL where
  type Dual (a :: BOOL) = Not a
  withObDual r = r

  -- GHC 9.10 cannot instantiate the defaults through non-injective families.
  curryDual @a @b f = dual (rightUnitorInv @BOOL @b) . linDist @BOOL @a @b @Unit f
  applyDual @a = linDistInv @BOOL @(Dual a) @a @Unit (dual (rightUnitor @BOOL @a))
  dual Fls = Tru
  dual F2T = F2T
  dual Tru = Fls
  linDist @a @b f = case (obj @a, obj @b) of
    (Fls, Fls) -> F2T
    (Tru, Fls) -> Tru
    (_, Tru) -> f
  linDistInv @_ @b @c f = case (obj @b, obj @c) of
    (Fls, Fls) -> F2T
    (Fls, Tru) -> Fls
    (Tru, _) -> f
  doubleNegInv @a = case obj @a of Fls -> Fls; Tru -> Tru

instance (Dialogue j, Dialogue k) => Dialogue (j, k) where
  type Dual '(a, b) = '(Dual a, Dual b)
  withObDual @'(a, b) r = withObDual @j @a (withObDual @k @b r)
  curryDual @'(a1, a2) @'(b1, b2) (f :**: g) = curryDual @j @a1 @b1 f :**: curryDual @k @a2 @b2 g
  applyDual @'(a, b) = applyDual @j @a :**: applyDual @k @b
  dual (f :**: g) = dual f :**: dual g
  linDist @'(a1, a2) @'(b1, b2) @'(c1, c2) (f :**: g) = linDist @j @a1 @b1 @c1 f :**: linDist @k @a2 @b2 @c2 g
  linDistInv @'(a1, a2) @'(b1, b2) @'(c1, c2) (f :**: g) = linDistInv @j @a1 @b1 @c1 f :**: linDistInv @k @a2 @b2 @c2 g
  doubleNegInv @'(a, b) = doubleNegInv @j @a :**: doubleNegInv @k @b

data family DualF (a :: k) :: k
instance (IsFreeOb (a :: FREE cs p), Dialogue `Elem` cs) => IsFreeOb (DualF a) where
  type Lower f (DualF a) = Dual (Lower f a)
  withTypeableFreeOb r = withTypeableFreeOb @a r
  freeObChildren = [Some @a]
  lowerOb @k' @f r = fromAll @Dialogue @cs @k' (withLowerOb @f @a (withObDual @k' @(Lower f a) r))

-- | The structures the free category needs for 'Dialogue', and those its laws are stated for.
type DialogueStructures :: [Kind -> Constraint]
type DialogueStructures = '[Monoidal, SymMonoidal, Dialogue]

instance
  (DialogueStructures `Elems` cs)
  => HasStructure cs (p :: CAT k) Dialogue
  where
  data Struct Dialogue a b where
    CurryDual :: forall a b. (Ob a, Ob b) => a **! b ~> DualF UnitF -> Struct Dialogue a (DualF b)
    ApplyDual :: forall a. (Ob a) => Struct Dialogue (DualF a **! a) (DualF UnitF)
  sameStructure (CurryDual _) (CurryDual _) = P.True
  sameStructure ApplyDual ApplyDual = P.True
  sameStructure _ _ = P.False
  recoverStructureObject resolve (SomeTypeRep (App constructor arg))
    | typeRepTyCon constructor P.== typeRepTyCon (typeRep @(DualF :: FREE cs p -> FREE cs p)) = do
        Some @a <- resolve (SomeTypeRep arg)
        P.pure (Some @(DualF a))
  recoverStructureObject _ _ = P.Nothing
  rebuildStructure @x ApplyDual resolve [] = do
    (_, Some @arg) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @x))
    checkFree (applyDual @_ @arg)
  rebuildStructure @x (CurryDual _) resolve [FreeChild @input @_ body] = do
    (_, Some @arg) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @input))
    body' <- checkFree @(x **! arg) @(DualF UnitF) body
    checkFree (curryDual @_ @x @arg body')
  rebuildStructure _ _ _ = P.Nothing
  foldStructure @f _ (ApplyDual @a) = P.pure P.$ withLowerOb @f @a (applyDual @_ @(Lower f a))
  foldStructure @f go (CurryDual @a @b g) =
    withLowerOb @f @a (withLowerOb @f @b (curryDual @_ @(Lower f a) @(Lower f b))) P.<$> go g

instance (WithShow a) => P.Show (Struct Dialogue a b) where
  showsPrec _ ApplyDual = P.showString "applyDual"
  showsPrec d (CurryDual f) = P.showParen (d P.> 10) P.$ P.showString "curryDual " . P.showsPrec 11 f

instance
  (DialogueStructures `Elems` cs)
  => Dialogue (FREE cs (p :: CAT k))
  where
  type Dual a = DualF a
  withObDual r = r
  curryDual @a @b f = St (CurryDual @a @b f) Nil \\ f
  applyDual @a = St (ApplyDual @a) Nil

-- | Evaluation is inverse to currying. Check each overridable operation
-- against its construction from that representation.
instance Laws DialogueStructures where
  laws =
    bijection
      "curryDual"
      ( \ @(a :: k) @b mor ->
          withOb2 @_ @a @b $
            withObDual @k @Unit $
              withObDual @_ @b $
                Bijection (mor @(a ** b) @(Dual Unit) "p") (mor @a @(Dual b) "q") (curryDual @_ @a @b) (uncurryDual @b)
      )
      P.++ [ Law "applyDual unit" \ @(_ :: k) _ ->
               withObDual @k @Unit (applyDual @k @Unit === rightUnitor @k @(Dual Unit))
           , Law "dual definition" \ @a @b mor -> do
               f <- mor @a @b "f"
               withObDual @_ @b (dual f === curryDual @_ @(Dual b) @a (applyDual @_ @b . (obj @(Dual b) ** f)))
           , Law "linDist definition" \ @a @b @c mor -> withOb2 @_ @a @b $ withObDual @_ @c do
               p <- mor @(a ** b) @(Dual c) "p"
               linDist @_ @a @b @c p === linDistDefault @a @b @c p
           , Law "linDistInv definition" \ @a @b @c mor -> withOb2 @_ @b @c $ withObDual @_ @(b ** c) do
               p <- mor @a @(Dual (b ** c)) "p"
               linDistInv @_ @a @b @c p === linDistInvDefault @a @b @c p
           , Law "doubleNegInv definition" \ @a _ -> withObDual @_ @a $ withObDual @_ @(Dual a) (doubleNegInv @_ @a === doubleNegInvDefault @a)
           ]
