{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RecursiveDo #-}

-- | The __Int construction__ (Joyal-Street-Verity) on a traced monoidal category @k@: objects are
-- formal differences @'I' plus minus@ of @k@-objects, and morphisms are @k@-morphisms between the
-- appropriately tensored halves, composed by tracing out the middle. The result is compact closed
-- (the free such over @k@) with duals given by swapping the two halves.
module Proarrow.Category.Instance.IntConstruction where

import Prelude (($), type (~))

import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor
  , Premonoidal (..)
  , SymMonoidal (..)
  , first
  , second
  , swap
  )
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Closed (LeftClosed (..), RightClosed (..), applyLViaSwap, curryLViaSwap)
import Proarrow.Category.Monoidal.CompactClosed (CompactClosed (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Category.Monoidal.IsoMix (IsoMix (..))
import Proarrow.Category.Monoidal.StarAutonomous (ExpSA, StarAutonomous (..), applySA, currySA, expSA)
import Proarrow.Category.Monoidal.Strength (TracedMonoidal)
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), dimapDefault, obj, (\\))
import Proarrow.Tools.Sequent (SYN ((:**)), liftExpr, runSqt, type F)
import Proarrow.Tools.Sequent qualified as Sqt

data INT k = I k k

type family IntPlus (i :: INT k) :: k where
  IntPlus (I a b) = a
type family IntMinus (i :: INT k) :: k where
  IntMinus (I a b) = b

type IntConstruction :: CAT (INT k)
data IntConstruction a b where
  Int :: (Ob ap, Ob am, Ob bp, Ob bm) => ap ** bm ~> am ** bp -> IntConstruction (I ap am) (I bp bm)

toInt :: forall {k} (a :: k) b m. (TracedMonoidal k, Ob m) => (a ~> b) -> I a m ~> I b m
toInt f = Int (swap @k @b @m . (f M.** obj @m)) \\ f

isoToInt :: forall {k} (a :: k) b. (TracedMonoidal k) => (a ~> b) -> (b ~> a) -> I a a ~> I b b
isoToInt f g = Int (swap @k @b @a . (f M.** g)) \\ f \\ g

fromInt :: forall {k} (a :: k) b m. (TracedMonoidal k) => (I a m ~> I b m) -> a ~> b
fromInt (Int f) = runSqt @(F a) @(F b) \a -> Sqt.do
  rec (m, b) <- liftExpr @(F m :** F b) f (a, m)
  b

instance (TracedMonoidal k) => Profunctor (IntConstruction :: CAT (INT k)) where
  dimap = dimapDefault
  r \\ Int{} = r
instance (TracedMonoidal k) => Promonad (IntConstruction :: CAT (INT k)) where
  id @a = Int (swap @k @(IntPlus a) @(IntMinus a))
  Int @bp @bm @cp @cm f . Int @ap @am g =
    Int $ runSqt @(F ap :** F cm) @(F am :** F cp) \(ap, cm) -> Sqt.do
      rec ((am, bp), (bm, cp)) <-
            (liftExpr @(F am :** F bp) g (ap, bm), liftExpr @(F bm :** F cp) f (bp, cm))
      (am, cp)

-- | The Int construction, a.k.a. the geometry of interaction,
-- the free compact closed category on a traced monoidal category.
instance (TracedMonoidal k) => CategoryOf (INT k) where
  type (~>) = IntConstruction
  type Ob a = (a ~ I (IntPlus a) (IntMinus a), Ob (IntPlus a), Ob (IntMinus a))

instance (TracedMonoidal k) => MonoidalProfunctor (IntConstruction :: CAT (INT k)) where
  one = Int (swap @k @Unit @Unit)
  Int @ap @am @bp @bm f ** Int @cp @cm @dp @dm g =
    withOb2 @(INT k) @(I ap am) @(I cp cm) $
      withOb2 @(INT k) @(I bp bm) @(I dp dm) $
        Int $ runSqt @((F ap :** F cp) :** (F bm :** F dm)) @((F am :** F cm) :** (F bp :** F dp)) \((ap, cp), (bm, dm)) -> Sqt.do
          (am, bp) <- liftExpr @(F am :** F bp) f (ap, bm)
          (cm, dp) <- liftExpr @(F cm :** F dp) g (cp, dm)
          ((am, cm), (bp, dp))

-- | The monoidal tensor is pointwise, tensoring of the plus and minus parts.
instance (TracedMonoidal k) => Monoidal (INT k)

instance (TracedMonoidal k) => Premonoidal (INT k) where
  type Unit = I Unit Unit
  type a ** b = I (IntPlus a ** IntPlus b) (IntMinus a ** IntMinus b)
  withOb2 @a @b r = withOb2 @k @(IntPlus a) @(IntPlus b) (withOb2 @k @(IntMinus a) @(IntMinus b) r)
  leftUnitor @(I ap am) =
    withOb2 @k @Unit @ap $
      withOb2 @k @Unit @am $
        Int (first @ap (leftUnitorInv @k @am) . swap @k @ap @am . first @am (leftUnitor @k @ap))
  leftUnitorInv @(I ap am) =
    withOb2 @k @Unit @ap $
      withOb2 @k @Unit @am $
        Int (second @am (leftUnitorInv @k @ap) . swap @k @ap @am . second @ap (leftUnitor @k @am))
  rightUnitor @(I ap am) =
    withOb2 @k @ap @Unit $
      withOb2 @k @am @Unit $
        Int (first @ap (rightUnitorInv @k @am) . swap @k @ap @am . first @am (rightUnitor @k @ap))
  rightUnitorInv @(I ap am) =
    withOb2 @k @ap @Unit $
      withOb2 @k @am @Unit $
        Int (second @am (rightUnitorInv @k @ap) . swap @k @ap @am . second @ap (rightUnitor @k @am))
  associator @(I ap am) @(I bp bm) @(I cp cm) =
    withOb2 @(INT k) @(I ap am) @(I bp bm) $
      withOb2 @(INT k) @(I ap am ** I bp bm) @(I cp cm) $
        withOb2 @(INT k) @(I bp bm) @(I cp cm) $
          withOb2 @(INT k) @(I ap am) @(I bp bm ** I cp cm) $
            Int
              ( swap @k @(ap ** (bp ** cp)) @((am ** bm) ** cm)
                  . (associator @k @ap @bp @cp M.** associatorInv @k @am @bm @cm)
              )
  associatorInv @(I ap am) @(I bp bm) @(I cp cm) =
    withOb2 @(INT k) @(I ap am) @(I bp bm) $
      withOb2 @(INT k) @(I ap am ** I bp bm) @(I cp cm) $
        withOb2 @(INT k) @(I bp bm) @(I cp cm) $
          withOb2 @(INT k) @(I ap am) @(I bp bm ** I cp cm) $
            Int
              ( swap @k @((ap ** bp) ** cp) @(am ** (bm ** cm))
                  . (associatorInv @k @ap @bp @cp M.** associator @k @am @bm @cm)
              )

instance (TracedMonoidal k) => SymMonoidal (INT k) where
  swap @(I ap am) @(I bp bm) =
    withOb2 @k @ap @bp $
      withOb2 @k @am @bm $
        withOb2 @k @bp @ap $
          withOb2 @k @bm @am $
            Int ((swap @k @bm @am M.** swap @k @ap @bp) . swap @k @(ap ** bp) @(bm ** am))

instance (TracedMonoidal k) => LeftClosed (INT k) where
  withObExpL @a @b r = withObExp @(INT k) @a @b r
  curryL @a @b = curryLViaSwap @(INT k) @a @b
  applyL @a @b = applyLViaSwap @(INT k) @a @b

instance (TracedMonoidal k) => RightClosed (INT k) where
  type a ~~> b = ExpSA a b
  withObExp @a @b r = withOb2 @k @(IntMinus a) @(IntPlus b) (withOb2 @k @(IntPlus a) @(IntMinus b) r)
  curry @a @b @c = currySA @a @b @c
  apply @b @c = applySA @b @c
  (^^^) = expSA

instance (TracedMonoidal k) => Dialogue (INT k) where
  type Dual (I p n) = I n p
  withObDual r = r
  applyDual @(I p n) =
    withOb2 @k @p @n $ withOb2 @k @n @p $ Int (rightUnitorInv @k @(p ** n) . swap @k @n @p . rightUnitor @k @(n ** p))
  dual (Int @ap @am @bp @bm f) = Int (swap @k @am @bp . f . swap @k @bm @ap)
  linDist @(I ap am) @(I bp bm) @(I cp cm) (Int f) =
    withOb2 @(INT k) @(I bp bm) @(I cp cm) (Int (associator @k @am @bm @cm . f . associatorInv @k @ap @bp @cp))
  linDistInv @(I ap am) @(I bp bm) @(I cp cm) (Int f) =
    withOb2 @(INT k) @(I ap am) @(I bp bm) (Int (associatorInv @k @am @bm @cm . f . associator @k @ap @bp @cp))
  doubleNegInv = id

instance (TracedMonoidal k) => StarAutonomous (INT k) where
  dualInv (Int @ap @am @bp @bm f) = Int (swap @k @am @bp . f . swap @k @bm @ap)
  doubleNeg = id

instance (TracedMonoidal k) => IsoMix (INT k) where
  dualUnit = id
  dualUnitInv = id
  dualityCounit @a = applyDual @(INT k) @a

instance (TracedMonoidal k) => CompactClosed (INT k) where
  distribDual @(I ap am) @(I bp bm) = withOb2 @(INT k) @(I ap am) @(I bp bm) (Int (swap @k @(am ** bm) @(ap ** bp)))
  dualityUnit @(I p n) =
    withOb2 @k @p @n $ withOb2 @k @n @p $ Int (leftUnitorInv @k @(p ** n) . swap @k @n @p . leftUnitor @k @(n ** p))
