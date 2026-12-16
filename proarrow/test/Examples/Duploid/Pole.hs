module Examples.Duploid.Pole where

import Examples.Duploid.Dialogue (Bit, bits, sameOn, tables)
import Proarrow.Adjunction (rightAdjunct, unitRep)
import Proarrow.Category.Instance.Cps (CPS, Cps (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal.Closed (Not)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..), transpose)
import Proarrow.Core (CategoryOf (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Rep (..), Representable (..))
import Prelude (Bool, all, (&&), (==))

-- Check that Dialogue alone supplies the adjunction, before choosing CPS.
adjunct :: forall {k} (a :: k) b. (Dialogue k, Ob b) => (a ~> Dual b) -> b ~> Dual a
adjunct f = unOp (rightAdjunct @(Pole k) @a @(OP b) f)

unit :: forall {k} (a :: k). (Dialogue k, Ob a) => a ~> Dual (Dual a)
unit = unitRep @(Pole k) @a

-- The pole of CPS Bool is () -> Bool. Compare both representations
-- with the existing continuation adjunction at the bare answer Bool.
representations :: Bool
representations = all check (tables (tables bits))
  where
    check t =
      let p = Pole (Cps (\(a, b) () -> t a b)) :: Pole (CPS Bool) Bit (OP Bit)
          q = Rep t :: Rep (Not Bool) Bool (OP Bool)
          left = tabulate (index p) :: Pole (CPS Bool) Bit (OP Bit)
          right = cotabulate (coindex p) :: Pole (CPS Bool) Bit (OP Bit)
      in agrees t left
           && agrees t right
           && sameOn bits bits (unCps (index p)) (index q)
           && sameOn bits bits (unCps (unOp (coindex p))) (unOp (coindex q))
           && sameOn bits bits (unCps (adjunct @Bit @Bit (Cps t))) (unOp (coindex q))
           && sameOn bits bits (unCps (transpose @Bit @Bit (Cps t))) (unOp (coindex q))
    agrees :: (Bool -> Bool -> Bool) -> Pole (CPS Bool) Bit (OP Bit) -> Bool
    agrees t (Pole (Cps f)) = sameOn bits bits (\a b -> f (a, b) ()) t

negations :: Bool
negations =
  all check (tables bits)
    && sameOn bits (tables bits) (unCps (unit @Bit)) (unCps (doubleNegInv @(CPS Bool) @Bit))
    && sameOn bits (tables bits) (unCps (doubleNegInv @(CPS Bool) @Bit)) (\x k -> k x)
  where
    check t = sameOn (tables bits) bits (unCps (dual (Cps t :: Bit ~> Bit))) (\k x -> k (t x))

distribution :: Bool
distribution = all check (tables (tables (tables bits)))
  where
    pairs = [(x, y) | x <- bits, y <- bits]
    check t =
      let f (a, b) c = t a b c
          g a (b, c) = t a b c
      in sameOn bits pairs (unCps (linDist @(CPS Bool) @Bit @Bit @Bit (Cps f))) g
           && sameOn pairs bits (unCps (linDistInv @(CPS Bool) @Bit @Bit @Bit (Cps g))) f

canonical :: Bool
canonical =
  all
    (\(k, x) -> unCps (applyDual @(CPS Bool) @Bit) (k, x) () == k x)
    [(k, x) | k <- tables bits, x <- bits]
