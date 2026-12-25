{-# LANGUAGE AllowAmbiguousTypes #-}
{-# OPTIONS_GHC -Wno-orphans #-}

-- | Coclosed monoidal categories, dual to "Proarrow.Category.Monoidal.Closed". 'RightCoclosed' provides
-- the coexponential @a '<~~' b@, left adjoint to tensoring, with 'coeval' and its universal property
-- 'coevalUniv'; 'CoCCC' is the cocartesian coclosed case.
module Proarrow.Category.Monoidal.Coclosed where

import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Instance.Unit (Unit (..))
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal (..))
import Proarrow.Category.Monoidal.Cartesian (Cartesian)
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..))
import Proarrow.Category.Monoidal.Rev (REV (R), Rev (..))
import Proarrow.Colimit.BinaryCoproduct
  ( COPROD (..)
  , Cocartesian
  , Coprod (..)
  , HasCoproducts
  )
import Proarrow.Core (CategoryOf (..), Promonad ((.)), UN)
import Proarrow.Limit.BinaryProduct (PROD (..), Prod (..))
import Prelude (type (~))

-- | A coclosed monoidal category, dual to 'Proarrow.Category.Monoidal.Closed.RightClosed': the
-- coexponential @a '<~~' b@ is /left/ adjoint to tensoring with @b@, so 'coevalUniv' witnesses
-- @Hom(a '<~~' b, c) ≅ Hom(a, c '**' b)@ with 'coeval' as the unit.
--
-- __Laws:__
--
-- * @'coevalUniv'@ is a bijection, inverted by @\\g -> (g '**' 'id') . 'coeval'@:
--   @('coevalUniv' f '**' 'id') . 'coeval' = f@ and @'coevalUniv' ((g '**' 'id') . 'coeval') = g@
-- * and natural in all three variables, dually to 'Proarrow.Category.Monoidal.Closed.curry'.
--
-- Use 'Proarrow.Testing.Laws.testClosed' on the opposite category to check these laws.
class (Monoidal k) => RightCoclosed k where
  -- | The coexponential object.
  type (a :: k) <~~ (b :: k) :: k

  -- | Recovers @'Ob' (a '<~~' b)@ from the objecthood of the ends.
  withObCoExp :: (Ob (a :: k), Ob b) => ((Ob (a <~~ b)) => r) -> r

  -- | Co-evaluation: the unit of the adjunction.
  coeval :: (Ob (a :: k), Ob b) => a ~> (a <~~ b) ** b

  -- | Transposes an arrow into a tensor into one out of a coexponential.
  coevalUniv :: (Ob (b :: k), Ob c) => a ~> c ** b -> (a <~~ b) ~> c

-- | Left coclosure gives the natural bijection
-- @Hom(a '<<~' b, c) ≅ Hom(a, b '**' c)@. The defaults use right coclosure
-- and symmetry. The laws are those of 'RightCoclosed' with tensor reversed.
class (Monoidal k) => LeftCoclosed k where
  type (a :: k) <<~ (b :: k) :: k
  type a <<~ b = a <~~ b

  withObCoExpL :: (Ob (a :: k), Ob b) => ((Ob (a <<~ b)) => r) -> r
  default withObCoExpL :: (RightCoclosed k, (a <<~ b) ~ (a <~~ b), Ob (a :: k), Ob b) => ((Ob (a <<~ b)) => r) -> r
  withObCoExpL @a @b r = withObCoExp @k @a @b r

  coevalL :: (Ob (a :: k), Ob b) => a ~> b ** (a <<~ b)
  default coevalL :: (RightCoclosed k, SymMonoidal k, (a <<~ b) ~ (a <~~ b), Ob (a :: k), Ob b) => a ~> b ** (a <<~ b)
  coevalL @a @b = withObCoExp @k @a @b (swap @k @(a <~~ b) @b . coeval @k @a @b)

  coevalUnivL :: (Ob (b :: k), Ob c) => a ~> b ** c -> (a <<~ b) ~> c
  default coevalUnivL
    :: forall b c a
     . (RightCoclosed k, SymMonoidal k, (a <<~ b) ~ (a <~~ b), Ob (b :: k), Ob c) => a ~> b ** c -> (a <<~ b) ~> c
  coevalUnivL f = coevalUniv @k @b @c (swap @k @b @c . f)

class (SymMonoidal k, LeftCoclosed k, RightCoclosed k) => Coclosed k
instance (SymMonoidal k, LeftCoclosed k, RightCoclosed k) => Coclosed k

instance (LeftCoclosed k) => RightCoclosed (REV k) where
  type R a <~~ R b = R (a <<~ b)
  withObCoExp @(R a) @(R b) r = withObCoExpL @k @a @b r
  coeval @(R a) @(R b) = Rev (coevalL @k @a @b)
  coevalUniv @(R b) @(R c) (Rev f) = Rev (coevalUnivL @k @b @c f)

instance (RightCoclosed k) => LeftCoclosed (REV k) where
  type R a <<~ R b = R (a <~~ b)
  withObCoExpL @(R a) @(R b) r = withObCoExp @k @a @b r
  coevalL @(R a) @(R b) = Rev (coeval @k @a @b)
  coevalUnivL @(R b) @(R c) (Rev f) = Rev (coevalUniv @k @b @c f)

instance LeftCoclosed ()

instance RightCoclosed () where
  type (a :: ()) <~~ (b :: ()) = '()
  withObCoExp f = f
  coeval = Unit
  coevalUniv Unit = Unit

instance (RightCoclosed k) => RightClosed (OPPOSITE k) where
  type OP a ~~> OP b = OP (b <~~ a)
  withObExp @(OP a) @(OP b) r = withObCoExp @k @b @a r
  curry @(OP a) @(OP b) (Op f) = Op (coevalUniv @k @b @a f)
  apply @(OP a) @(OP b) = Op (coeval @k @b @a)

instance (RightClosed k) => RightCoclosed (OPPOSITE k) where
  type OP a <~~ OP b = OP (b ~~> a)
  withObCoExp @(OP a) @(OP b) r = withObExp @k @b @a r
  coeval @(OP a) @(OP b) = Op (apply @_ @b @a)
  coevalUniv @(OP b) @(OP c) (Op f) = Op (curry @k @c @b f)

instance (LeftCoclosed k) => LeftClosed (OPPOSITE k) where
  type OP a ~>> OP b = OP (b <<~ a)
  withObExpL @(OP a) @(OP b) r = withObCoExpL @k @b @a r
  curryL @(OP a) @(OP b) (Op f) = Op (coevalUnivL @k @b @a f)
  applyL @(OP a) @(OP b) = Op (coevalL @k @b @a)

instance (LeftClosed k) => LeftCoclosed (OPPOSITE k) where
  type OP a <<~ OP b = OP (b ~>> a)
  withObCoExpL @(OP a) @(OP b) r = withObExpL @k @b @a r
  coevalL @(OP a) @(OP b) = Op (applyL @_ @b @a)
  coevalUnivL @(OP b) @(OP c) (Op f) = Op (curryL @k @c @b f)

instance (HasCoproducts k, RightCoclosed (COPROD k)) => RightClosed (PROD (OPPOSITE k)) where
  type PR (OP a) ~~> PR (OP b) = PR (OP (UN COPR (COPR b <~~ COPR a)))
  withObExp @(PR (OP a)) @(PR (OP b)) r = withObCoExp @(COPROD k) @(COPR b) @(COPR a) r
  curry @(PR (OP a)) @(PR (OP b)) (Prod (Op f)) =
    case coevalUniv @(COPROD k) @(COPR b) @(COPR a) (Coprod f) of
      Coprod g -> Prod (Op g)
  apply @(PR (OP a)) @(PR (OP b)) = Prod (Op (unCoprod (coeval @(COPROD k) @(COPR b) @(COPR a))))

instance (Cartesian k, RightClosed (PROD k)) => RightCoclosed (COPROD (OPPOSITE k)) where
  type COPR (OP a) <~~ COPR (OP b) = COPR (OP (UN PR (PR b ~~> PR a)))
  withObCoExp @(COPR (OP a)) @(COPR (OP b)) r = withObExp @(PROD k) @(PR b) @(PR a) r
  coeval @(COPR (OP a)) @(COPR (OP b)) = Coprod (Op (unProd (apply @_ @(PR b) @(PR a))))
  coevalUniv @(COPR (OP b)) @(COPR (OP c)) (Coprod (Op f)) =
    case curry @_ @(PR c) @(PR b) (Prod f) of
      Prod g -> Coprod (Op g)

instance (HasCoproducts k, LeftCoclosed (COPROD k)) => LeftClosed (PROD (OPPOSITE k)) where
  type PR (OP a) ~>> PR (OP b) = PR (OP (UN COPR (COPR b <<~ COPR a)))
  withObExpL @(PR (OP a)) @(PR (OP b)) r = withObCoExpL @(COPROD k) @(COPR b) @(COPR a) r
  curryL @(PR (OP a)) @(PR (OP b)) (Prod (Op f)) =
    case coevalUnivL @(COPROD k) @(COPR b) @(COPR a) (Coprod f) of
      Coprod g -> Prod (Op g)
  applyL @(PR (OP a)) @(PR (OP b)) = Prod (Op (unCoprod (coevalL @(COPROD k) @(COPR b) @(COPR a))))

instance (Cartesian k, LeftClosed (PROD k)) => LeftCoclosed (COPROD (OPPOSITE k)) where
  type COPR (OP a) <<~ COPR (OP b) = COPR (OP (UN PR (PR b ~>> PR a)))
  withObCoExpL @(COPR (OP a)) @(COPR (OP b)) r = withObExpL @(PROD k) @(PR b) @(PR a) r
  coevalL @(COPR (OP a)) @(COPR (OP b)) = Coprod (Op (unProd (applyL @_ @(PR b) @(PR a))))
  coevalUnivL @(COPR (OP b)) @(COPR (OP c)) (Coprod (Op f)) =
    case curryL @_ @(PR c) @(PR b) (Prod f) of
      Prod g -> Coprod (Op g)

class (Cocartesian k, Coclosed k) => CoCCC k
instance (Cocartesian k, Coclosed k) => CoCCC k
