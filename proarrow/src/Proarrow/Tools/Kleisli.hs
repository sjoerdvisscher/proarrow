{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Run Sequent programs in the Kleisli category of a promonad.
module Proarrow.Tools.Kleisli (TermP, proc) where

import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), KleisliForget (..))
import Proarrow.Category.Monoidal (Monoidal)
import Proarrow.Core (CAT, Promonad (..))
import Proarrow.Tools.Sequent.Internal.Pattern
import Proarrow.Tools.Sequent.Internal.Sequent
import Proarrow.Tools.Sequent.Internal.Syntax
import Proarrow.Tools.Sequent.Internal.Term
import Prelude (type (~))

type TermP p sc d g a = Monadic @(KleisliForget p) sc d g a

type Proc
  (p :: CAT k)
  (a :: Form (KleisliForget p) P)
  (b :: Form (KleisliForget p) P)
  t
  h
  body
  result
  neg =
  ( Promonad p
  , Monoidal k
  , KnownObj a
  , Root a t h body
  , ToComputation
      (KleisliForget p)
      P
      ()
      (Next 0 t)
      body
      result
      (Expr @(KleisliForget p) () (Next 0 t) h (neg :: Form (KleisliForget p) N))
  , C neg ~ KL (V b)
  )

-- | Compile an arrow of a promonad with a fresh scope. Both endpoints are
-- positive Kleisli formulas. A value result gets an implicit 'give'.
-- A negative result need only denote the requested Kleisli object,
-- so a negative product can also finish a program.
{-# INLINE proc #-}
proc
  :: forall {k} {p :: CAT k} a b t h body result neg
   . (Proc p a b t h body result neg)
  => (forall sc. Scoped sc t -> Scoped sc body)
  -> p (V a) (V b)
proc k =
  case runComputation @(KleisliForget p) @a @neg @t @h @body @result (k @()) of
    KleisliForget f -> f
