{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Run SMC programs in the Kleisli category of a promonad.
module Proarrow.Tools.Kleisli (TermP, proc) where

import Proarrow.Category.Instance.Kleisli (KLEISLI (KL), KleisliForget (..))
import Proarrow.Category.Monoidal (Monoidal)
import Proarrow.Core (CAT, Promonad (..))
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Sequent
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term
import Prelude (type (~))

type TermP p d g a = Monadic @(KleisliForget p) d g a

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
  , Match 0 a t h '[]
  , ToComputation
      (KleisliForget p)
      P
      (Next 0 t)
      body
      result
      (Expr @(KleisliForget p) (Next 0 t) h (neg :: Form (KleisliForget p) N))
  , C neg ~ KL (V b)
  )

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
  case runExpr @(KleisliForget p) @a @neg (toComputation @(KleisliForget p) @P @(Next 0 t) . k) of
    KleisliForget f -> f
