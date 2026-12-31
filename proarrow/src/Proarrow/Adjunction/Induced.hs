{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The promonads induced on either side of a profunctor.
-- Write @F a = p %% a@ when @p@ is corepresentable and @U b = p % b@
-- when it is representable. An arrow in t'AdjMonad' is a map @F a ~> F b@,
-- and an arrow in t'AdjComonad' is a map @U a ~> U b@. In either case,
-- strength must preserve identity and composition in addition to satisfying
-- the laws of 'Strong'.
--
-- In a sequent calculus, we can read @p x w@ as a command with input
-- context @x@ and output context @w@. Then 'bindP' binds a value on the
-- input side and 'bindN' binds a continuation on the output side.
module Proarrow.Adjunction.Induced
  ( AdjMonad (..)
  , unitRep
  , bindRep
  , AdjComonad (..)
  , counitRep
  , extendRep
  , PositiveBind
  , bindP
  , NegativeBind
  , bindN
  , actHask
  , actCoHask
  ) where

import Data.Kind (Type)
import Proarrow.Adjunction.Core (Adjunction, counitRep, unitRep)
import Proarrow.Category.Instance.Kleisli (KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Monoidal
  ( CommutativePromonad
  , LaxMonoidal
  , LaxMonoidalCorep
  , Monoidal
  , MonoidalProfunctor (..)
  , OplaxMonoidal
  , OplaxMonoidalRep
  , Premonoidal (..)
  , StrongMonoidalCorep
  , StrongMonoidalRep
  , SymMonoidal
  , Tensor
  , par0Corep
  , parCorep
  , unpar0Rep
  , unparRep
  )
import Proarrow.Category.Monoidal.Chirality (Chirality (..), moveOutput, restoreOutput)
import Proarrow.Category.Monoidal.Closed (LeftClosed, RightClosed)
import Proarrow.Category.Monoidal.Dialogue (Dialogue, Pole)
import Proarrow.Category.Monoidal.Rev (REV (..), RightTensor)
import Proarrow.Category.Monoidal.Strength
  ( Costrong (..)
  , Freyd (..)
  , Strong (..)
  , first'
  , firstViaSwap
  , second'
  , secondViaSwap
  )
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), lmap, rmap, type (+->))
import Proarrow.Object (pattern Objs)
import Proarrow.Profunctor.Corepresentable (Corep, Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Costar (Costar)
import Proarrow.Profunctor.Instance.Identity (Id)
import Proarrow.Profunctor.Instance.Pairing (PairingP)
import Proarrow.Profunctor.Instance.Star (Star)
import Proarrow.Profunctor.Representable (Rep, Representable (..), withObRep)
import Proarrow.Promonad (bind, extend)
import Prelude (fst, snd, ($))

-- | @p :.: CorepStar p@ with the intermediate object eliminated by co-Yoneda.
type AdjMonad :: (n +-> k) -> CAT k
data AdjMonad adj a b where
  AdjMonad :: (Ob b) => {unAdjMonad :: adj a (adj %% b)} -> AdjMonad adj a b

instance (Corepresentable adj) => Profunctor (AdjMonad adj) where
  dimap f g (AdjMonad h) = AdjMonad (dimap f (corepMap @adj g) h) \\ g
  r \\ AdjMonad h = r \\ h

instance (Corepresentable adj) => Promonad (AdjMonad adj) where
  id = AdjMonad corepUniv
  AdjMonad g . AdjMonad f = AdjMonad (rmap (coindex g) f)

instance (Adjunction adj) => Representable (AdjMonad adj) where
  type AdjMonad adj % a = adj % (adj %% a)
  index (AdjMonad f) = index f
  repUniv @a = withObCorep @adj @a (AdjMonad repUniv)

instance (OplaxMonoidal p, LaxMonoidalCorep p) => MonoidalProfunctor (AdjMonad p) where
  one = AdjMonad (rmap (par0Corep @p) one)
  AdjMonad @b f ** AdjMonad @d g =
    withOb2 @_ @b @d $
      AdjMonad (rmap (parCorep @p @b @d) (f ** g))

-- The comparisons at the intermediate object cancel under composition.
instance (StrongMonoidalCorep p) => CommutativePromonad (AdjMonad p)

bindRep :: forall p a b. (Adjunction p, Ob b) => a ~> AdjMonad p % b -> AdjMonad p % a ~> AdjMonad p % b
bindRep = bind @(AdjMonad p) @b

-- | @RepCostar p :.: p@ with the intermediate object eliminated by co-Yoneda.
-- Arrows are maps between represented objects @adj % a ~> adj % b@.
-- In particular, @AdjComonad (KleisliFree p)@ recovers @p@.
type AdjComonad :: (n +-> k) -> CAT n
data AdjComonad adj a b where
  AdjComonad :: (Ob a) => {unAdjComonad :: adj (adj % a) b} -> AdjComonad adj a b

instance (Representable adj) => Profunctor (AdjComonad adj) where
  dimap f g (AdjComonad h) = AdjComonad (dimap (repMap @adj f) g h) \\ f
  r \\ AdjComonad h = r \\ h

instance (Representable adj) => Promonad (AdjComonad adj) where
  id = AdjComonad repUniv
  AdjComonad g . AdjComonad f = AdjComonad (lmap (index f) g)

instance (Adjunction adj) => Corepresentable (AdjComonad adj) where
  type AdjComonad adj %% a = adj %% (adj % a)
  coindex (AdjComonad f) = coindex f
  corepUniv @a = withObRep @adj @a (AdjComonad corepUniv)

instance (LaxMonoidal p, OplaxMonoidalRep p) => MonoidalProfunctor (AdjComonad p) where
  one = AdjComonad (lmap (unpar0Rep @p) one)
  AdjComonad @a f ** AdjComonad @c g =
    withOb2 @_ @a @c $
      AdjComonad (lmap (unparRep @p @a @c) (f ** g))

-- The comparisons at the intermediate object cancel under composition.
instance (StrongMonoidalRep p) => CommutativePromonad (AdjComonad p)

extendRep :: forall p a b. (Adjunction p, Ob a) => (AdjComonad p %% a ~> b) -> AdjComonad p %% a ~> AdjComonad p %% b
extendRep = extend @(AdjComonad p) @a @b

-- Inducing along KleisliForget recovers the original promonad.
instance (Promonad p, Costrong t p) => Costrong t (AdjMonad (KleisliForget (p :: CAT k))) where
  coact @u @x @y (AdjMonad (KleisliForget f)) = AdjMonad (KleisliForget (coact @t @p @u @x @y f))

instance (Promonad p, Costrong t p) => Costrong t (AdjComonad (KleisliFree (p :: CAT k))) where
  coact @u @x @y (AdjComonad (KleisliFree f)) = AdjComonad (KleisliFree (coact @t @p @u @x @y f))

instance (Promonad p, Strong t p) => Strong t (AdjMonad (KleisliForget (p :: CAT k))) where
  act @x (AdjMonad (KleisliForget f)) =
    let g = act @t @p @x f
    in AdjMonad (KleisliForget g) \\ g

instance (Promonad p, Strong t p) => Strong t (AdjComonad (KleisliFree (p :: CAT k))) where
  act @x (AdjComonad (KleisliFree f)) =
    let g = act @t @p @x f
    in AdjComonad (KleisliFree g) \\ g

instance (Freyd p) => Freyd (AdjMonad (KleisliForget p)) where
  preone = AdjMonad (KleisliForget preone)
  premon (AdjMonad (KleisliForget f)) (AdjMonad (KleisliForget g)) =
    let h = premon f g in AdjMonad (KleisliForget h) \\ h

instance (Freyd p) => Freyd (AdjComonad (KleisliFree p)) where
  preone = AdjComonad (KleisliFree preone)
  premon (AdjComonad (KleisliFree f)) (AdjComonad (KleisliFree g)) =
    let h = premon f g in AdjComonad (KleisliFree h) \\ h

-- | A corepresentable profunctor whose t'AdjMonad' has left tensor strength.
type PositiveBind p = (Corepresentable p, Strong Tensor (AdjMonad p))

-- | A representable profunctor whose t'AdjComonad' has right tensor strength.
type NegativeBind p = (Representable p, Strong RightTensor (AdjComonad p))

-- | @bindP f g@ binds the value returned by @f@ to an input of @g@.
-- Read @f :: p x (F a)@ as a computation that uses @x@ to return a value of type @a@.
-- The continuation @g@ needs both that value and the inputs @z@ it captured.
--
-- To keep @z@ available to @g@, 'second'' carries it on the left of the
-- t'AdjMonad' arrow @f@. Under 'coindex', @bindP f g@ is the composite
-- of this arrow with @coindex g@.
--
-- @
-- F (z ** x)  →  F (z ** a)  →  w
-- @
bindP
  :: forall p a z x w
   . (PositiveBind p, Ob a, Ob z)
  => p x (p %% a) -> p (z ** a) w -> p (z ** x) w
bindP f g = rmap (coindex g) (unAdjMonad (second' @z (AdjMonad @a f)))

-- | @bindN f g@ binds the continuation @g@ to an output of @f@.
-- Read @g :: p (U b) w@ as a continuation that takes a thunk of a computation
-- of type @b@. It handles the @b@ output of @f@, leaving the other outputs
-- @y@ available alongside @w@.
--
-- To keep @y@ available, 'first'' carries it on the right of the
-- t'AdjComonad' arrow @g@. Under 'index', @bindN f g@ is the composite
-- of @index f@ with this arrow.
--
-- @
-- x  →  U (b ** y)  →  U (w ** y)
-- @
bindN
  :: forall p b y x w
   . (NegativeBind p, Ob b, Ob y)
  => p x (b ** y) -> p (p % b) w -> p x (w ** y)
bindN f g = lmap (index f) (unAdjComonad (first' @y (AdjComonad @b g)))

-- | Every adjunction with Hask as the domain of its left adjoint
-- induces a strong monad.
actHask :: forall {n} (adj :: n +-> Type) x a b. (Adjunction adj) => AdjMonad adj a b -> AdjMonad adj (x, a) (x, b)
actHask m = tabulate \(x, a) -> repMap @(AdjMonad adj) @b @(x, b) (x,) (index m a)

-- | Every adjunction with Hask as the codomain of its left adjoint
-- induces a comonad whose co-Kleisli promonad is strong.
actCoHask
  :: forall {n} (adj :: Type +-> n) x a b. (Adjunction adj) => AdjComonad adj a b -> AdjComonad adj (x, a) (x, b)
actCoHask f = cotabulate \w -> (fst (counitRep @adj @(x, a) w), coindex f (corepMap @(AdjComonad adj) @(x, a) @a snd w))

instance (Costrong t Id) => Costrong t (AdjMonad Id) where
  coact @u @x @y (AdjMonad f) = AdjMonad (coact @t @Id @u @x @y f)
instance (Costrong t Id) => Costrong t (AdjComonad Id) where
  coact @u @x @y (AdjComonad f) = AdjComonad (coact @t @Id @u @x @y f)

instance (Costrong t (->)) => Costrong t (AdjMonad (->)) where
  coact @u @x @y (AdjMonad f) = AdjMonad (coact @t @(->) @u @x @y f)

instance (Costrong t (->)) => Costrong t (AdjComonad (->)) where
  coact @u @x @y (AdjComonad f) = AdjComonad (coact @t @(->) @u @x @y f)

instance (Strong t Id) => Strong t (AdjMonad Id) where
  act @u (AdjMonad f) = let g = act @t @Id @u f in AdjMonad g \\ g
instance (Strong t Id) => Strong t (AdjComonad Id) where
  act @u (AdjComonad f) = let g = act @t @Id @u f in AdjComonad g \\ g

instance (Strong t (->)) => Strong t (AdjMonad (->)) where
  act @x (AdjMonad f) = AdjMonad (act @t @(->) @x f)
instance (Strong t (->)) => Strong t (AdjComonad (->)) where
  act @x (AdjComonad f) = AdjComonad (act @t @(->) @x f)

instance (Monoidal k) => Freyd (AdjMonad (Id :: CAT k))
instance (Monoidal k) => Freyd (AdjComonad (Id :: CAT k))
instance Freyd (AdjMonad (->))
instance Freyd (AdjComonad (->))

instance (Adjunction (Star f)) => Strong Tensor (AdjMonad (Star f :: n +-> Type)) where
  act = actHask
instance (Adjunction (Star f)) => Strong RightTensor (AdjMonad (Star f :: n +-> Type)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Star f)) => Freyd (AdjMonad (Star f :: n +-> Type))
instance (Adjunction (Star f)) => Strong Tensor (AdjComonad (Star f :: Type +-> n)) where
  act = actCoHask
instance (Adjunction (Star f)) => Strong RightTensor (AdjComonad (Star f :: Type +-> n)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Star f)) => Freyd (AdjComonad (Star f :: Type +-> n))

instance (Adjunction (Costar f)) => Strong Tensor (AdjMonad (Costar f :: n +-> Type)) where
  act = actHask
instance (Adjunction (Costar f)) => Strong RightTensor (AdjMonad (Costar f :: n +-> Type)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Costar f)) => Freyd (AdjMonad (Costar f :: n +-> Type))
instance (Adjunction (Costar f)) => Strong Tensor (AdjComonad (Costar f :: Type +-> n)) where
  act = actCoHask
instance (Adjunction (Costar f)) => Strong RightTensor (AdjComonad (Costar f :: Type +-> n)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Costar f)) => Freyd (AdjComonad (Costar f :: Type +-> n))

instance (Adjunction (Rep f)) => Strong Tensor (AdjMonad (Rep f :: n +-> Type)) where
  act = actHask
instance (Adjunction (Rep f)) => Strong RightTensor (AdjMonad (Rep f :: n +-> Type)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Rep f)) => Freyd (AdjMonad (Rep f :: n +-> Type))
instance (Adjunction (Rep f)) => Strong Tensor (AdjComonad (Rep f :: Type +-> n)) where
  act = actCoHask
instance (Adjunction (Rep f)) => Strong RightTensor (AdjComonad (Rep f :: Type +-> n)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Rep f)) => Freyd (AdjComonad (Rep f :: Type +-> n))

instance (Adjunction (Corep f)) => Strong Tensor (AdjMonad (Corep f :: n +-> Type)) where
  act = actHask
instance (Adjunction (Corep f)) => Strong RightTensor (AdjMonad (Corep f :: n +-> Type)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Corep f)) => Freyd (AdjMonad (Corep f :: n +-> Type))
instance (Adjunction (Corep f)) => Strong Tensor (AdjComonad (Corep f :: Type +-> n)) where
  act = actCoHask
instance (Adjunction (Corep f)) => Strong RightTensor (AdjComonad (Corep f :: Type +-> n)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (Corep f)) => Freyd (AdjComonad (Corep f :: Type +-> n))

instance (Adjunction (p :.: q)) => Strong Tensor (AdjMonad (p :.: q :: n +-> Type)) where
  act = actHask
instance (Adjunction (p :.: q)) => Strong RightTensor (AdjMonad (p :.: q :: n +-> Type)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (p :.: q)) => Freyd (AdjMonad (p :.: q :: n +-> Type))
instance (Adjunction (p :.: q)) => Strong Tensor (AdjComonad (p :.: q :: Type +-> n)) where
  act = actCoHask
instance (Adjunction (p :.: q)) => Strong RightTensor (AdjComonad (p :.: q :: Type +-> n)) where
  act @(R x) = firstViaSwap @x
instance (Adjunction (p :.: q)) => Freyd (AdjComonad (p :.: q :: Type +-> n))

-- Carry a computation port on the left. Move the port to the input
-- to the universal arrow, compose, then move it back to the output.
carryC
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Representable p, Ob z) => AdjComonad p a b -> AdjComonad p (z ** a) (z ** b)
carryC (AdjComonad f@Objs) =
  withOb2 @c @z @a $
    withObRep @p @(z ** a) $
      let unpack = moveOutput @p @(p % (z ** a)) @z @a (repUniv @p @(z ** a))
      in AdjComonad (restoreOutput @p @(p % (z ** a)) @z @b (lmap (index unpack) f))

-- Carry a value port on the right. Move the port into the output
-- of the universal arrow, compose, then restore it to the input.
carryV
  :: forall {c} {v} (p :: c +-> v) z a b
   . (Chirality p, Corepresentable p, Ob z) => AdjMonad p a b -> AdjMonad p (a ** z) (b ** z)
carryV (AdjMonad f@Objs) =
  withOb2 @v @b @z $
    withObCorep @p @(b ** z) $
      let pack = move @p @b @z @(p %% (b ** z)) (corepUniv @p @(b ** z))
      in AdjMonad (restore @p @a @z @(p %% (b ** z)) (rmap (coindex pack) f))

instance (Dialogue k) => Strong RightTensor (AdjMonad (Pole @k)) where
  act @(R x) = carryV @Pole @x
instance (Dialogue k) => Strong Tensor (AdjMonad (Pole @k)) where
  act @x = secondViaSwap @x
instance (Dialogue k) => Strong Tensor (AdjComonad (Pole @k)) where
  act @x = carryC @Pole @x
instance (Dialogue k) => Strong RightTensor (AdjComonad (Pole @k)) where
  act @(R x) = firstViaSwap @x

instance (LeftClosed k, Representable p, Ob r) => Strong RightTensor (AdjMonad (PairingP (p :: j +-> k) r)) where
  act @(R x) = carryV @(PairingP p r) @x
instance (LeftClosed k, SymMonoidal k, Representable p, Ob r) => Strong Tensor (AdjMonad (PairingP (p :: j +-> k) r)) where
  act @x = secondViaSwap @x
instance (RightClosed k, Representable p, Ob r) => Strong Tensor (AdjComonad (PairingP (p :: j +-> k) r)) where
  act @x = carryC @(PairingP p r) @x
instance (RightClosed k, SymMonoidal k, Representable p, Ob r) => Strong RightTensor (AdjComonad (PairingP (p :: j +-> k) r)) where
  act @(R x) = firstViaSwap @x

instance (Dialogue k) => Freyd (AdjMonad (Pole @k))
instance (Dialogue k) => Freyd (AdjComonad (Pole @k))
instance (LeftClosed k, SymMonoidal k, Representable p, Ob r) => Freyd (AdjMonad (PairingP (p :: j +-> k) r))
instance (RightClosed k, SymMonoidal k, Representable p, Ob r) => Freyd (AdjComonad (PairingP (p :: j +-> k) r))
