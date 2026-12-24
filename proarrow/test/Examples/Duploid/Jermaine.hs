{-# LANGUAGE AllowAmbiguousTypes #-}

-- | A CPS interpretation of the Nat and Stream demo in Jermaine.
module Examples.Duploid.Jermaine (test) where

import Data.Kind (Type)
import Data.Nat (Nat (..))
import Proarrow.Category.Instance.Cps (CPS (..), Cps (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal (Monoidal (..), MonoidalProfunctor (..))
import Proarrow.Category.Monoidal.Dialogue (Dual, Pole, dual)
import Proarrow.Colimit.NaturalNumbers (HasParamNNO (..))
import Proarrow.Core (CategoryOf (..), Promonad (..))
import Proarrow.Profunctor.Instance.Restricted (Plain)
import Proarrow.Testing (expect)
import Proarrow.Tools.SMC (Up, give, liftCoexpr, liftExpr, mu, runClosed, (<|), type F, type G)
import Test.Tasty (TestTree)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, succ, (**), (.))

-- Reverse the parametrized natural numbers object. These operations
-- live entirely on the negative side, before choosing a pole.
nowS :: forall {k} (a :: k). (HasParamNNO k, Ob a) => OP (a ** NNO) ~> OP a
nowS = Op ((id @_ @a ** zero @k) . rightUnitorInv)

laterS :: forall {k} (a :: k). (HasParamNNO k, Ob a) => OP (a ** NNO) ~> OP (a ** NNO)
laterS = Op (id @_ @a ** succ @k)

stream :: forall {k} (a :: k) s. (HasParamNNO k) => (OP s ~> OP a) -> (OP s ~> OP s) -> OP s ~> OP (a ** NNO)
stream (Op observe) (Op step) = Op (nnoUniv observe step)

type Returned r a = OP (Dual (C a :: CPS (r :: Type)))
type Stream r a = OP (Dual (C a :: CPS r) ** NNO)

-- Now returns the seed. Later continues with its successor.
fromS :: Returned r Nat ~> Stream r Nat
fromS = stream id (Op (dual succ))

three :: Unit ~> (C Nat :: CPS Nat)
three = succ . succ . succ . zero

type Number = F (C Nat :: CPS Nat)

-- Bind the result continuation and send the request to the producer.
demo :: Unit ~> Dual (Dual (C Nat :: CPS Nat))
demo = runClosed @(Plain Pole) @(Up Number) $ mu \j ->
  later (later (now j)) <| from three
  where
    now = liftCoexpr @(G _) nowS
    later = liftCoexpr @(G _) laterS
    from seed = liftExpr @(G _) fromS (give seed)

test :: TestTree
test =
  testProperty "Jermaine: Nat and Stream" $ do
    let observed = unCps demo () id
        request = unCps (unOp (fromS @Nat))
    expect "Later[Later[Now[j]]] from 3" (S (S (S (S (S Z))))) observed
    expect "Now calls the supplied continuation" (S observed) (unCps demo () S)
    expect "Now returns the seed" (S Z) (request (id, Z) (S Z))
    expect "Later advances before calling the continuation" (S (S (S (S Z)))) (request (\n -> n + n, S Z) (S Z))
