{-# LANGUAGE QualifiedDo #-}

-- | The internet commerce example of Wadler's /Propositions as Sessions/ (JFP version), with
-- "Proarrow.Tools.SMC" as the process calculus, run in 'LINEAR', and extended with a broker.
--
-- A seller is a computation function. Applying it supplies the order details
-- and leaves the receipt as the result. In a choice or a broker we can instead
-- pass the return address explicitly as a stored consumer, @Receiver Result@.
-- Both views give the same pairing in 'Pole'. Only 'observe' uses the classical
-- double-negation elimination of 'LINEAR' to extract the final result.
--
-- CP ends every session in a unit, @1@ or @⊥@, so that after the last message the channel is
-- closed rather than left as the channel of the message. Here messages are values, so the units
-- are left out: @Name ⊗ Credit ⊗ Receipt⊥@ instead of @Name ⊗ (Credit ⊗ (Receipt⊥ ⅋ ⊥))@.
module Examples.Sessions (test) where

import Test.Tasty (TestTree, testGroup)
import Test.Tasty.Falsify (testProperty)
import Prelude hiding (id, (*), (**), (.))

import Proarrow.Category.Instance.Kleisli (KleisliForget (..))
import Proarrow.Category.Instance.Linear (LINEAR (..), Linear (..), Ur (..), counitUr, unLinear)
import Proarrow.Category.Monoidal (Monoidal (..), SymMonoidal (..), Tensor)
import Proarrow.Category.Monoidal qualified as M
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole, dualityCounitSA)
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Category.Monoidal.Strength (Strong)
import Proarrow.Core (CategoryOf (..), Profunctor (lmap), Promonad (..), obj, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Induced (Induced)
import Proarrow.Profunctor.Instance.Restricted (Plain, plain, unPlain)
import Proarrow.Profunctor.Representable (Representable (index))
import Proarrow.Testing (check)
import Proarrow.Tools.SMC
  ( Consumer
  , Expr
  , Neg
  , Receiver
  , SYN (I, (:**), (:||))
  , Thunk
  , Up
  , applyC
  , caseOf
  , cont
  , cut
  , force
  , give
  , inl
  , inr
  , lamC
  , liftExpr
  , operation
  , runClosed
  , runExpr
  , thunk
  , toExpr
  , (-<)
  , (|>)
  , type F
  , type G
  , type (:##)
  )
import Proarrow.Tools.SMC qualified as SMC ((>>=))

test :: TestTree
test =
  testGroup
    "Sessions (Propositions as Sessions)"
    [ testProperty "the buyer gets the receipt the seller computes" $
        check "wrong receipt" (observe deal == "tea, paid with 1234")
    , testProperty "the shopper gets the price the quoter looks up" $
        check "wrong price" (observe ask == 3)
    , testProperty "selecting buy from the choice is buying" $
        check "differs" (observe selectBuy == observe deal)
    , testProperty "selecting shop from the choice is asking the price" $
        check "differs" (observe selectShop == observe ask)
    , testProperty "the deal written with the structure of the category is the same" $
        check "differs" (observe dealByHand == observe deal)
    , testProperty "buying through the broker annotates the receipt" $
        check "wrong receipt" (observe brokeredDeal == "tea, paid with 1234 (via broker)")
    , testProperty "the direct broker at Pole agrees with the session" $
        check "wrong receipt" (observe directDeal == observe brokeredDeal)
    , testProperty "the direct broker in ordinary SMC agrees with the session" $
        check "wrong receipt" (plainDeal == observe brokeredDeal)
    ]

-- | Run a closed process to its result.
observe :: forall a. (Unit ~> Dual (Dual (L (Ur a)))) -> a
observe p = counitUr (unLinear (doubleNeg @LINEAR @(L (Ur a)) . p) ())

-- * Messages

type Name = L (Ur String)
type Credit = L (Ur Int)
type Receipt = L (Ur String)
type Price = L (Ur Int)

-- * Buying

type Details = F Name :** F Credit
type Result = F Receipt

-- The seller takes the order details and returns a receipt. A buyer
-- supplies the details and the continuation for that receipt.
type Sell = Neg Details :## Up Result
type Buy = Details :** Receiver Result

seller :: Expr @(Plain Pole) d '[] Sell
seller = lamC @Details \details -> give (computeByHand -< details)

deal :: Unit ~> Dual (Dual Receipt)
deal = runClosed @(Plain Pole) @(Up Result) (applyC seller (tea, card))

-- Supplying the return address explicitly turns the same seller into
-- a consumer of a complete order.
acceptOrder :: Consumer @(Plain Pole) d '[] Buy
acceptOrder = operation (runExpr @(Plain Pole) @I @Sell \() -> seller)

-- * Asking the price

type Shop = F Name :** Receiver (F Price)
type Quote = Neg (F Name) :## Up (F Price)

quoter :: Expr @(Plain Pole) d '[] Quote
quoter = lamC @(F Name) \name -> give (lookupPrice -< name)

ask :: Unit ~> Dual (Dual Price)
ask = runClosed @(Plain Pole) @(Up (F Price)) (applyC quoter tea)

acceptQuery :: Consumer @(Plain Pole) d '[] Shop
acceptQuery = operation (runExpr @(Plain Pole) @I @Quote \() -> quoter)

-- * Choosing

-- Each alternative carries its own return address. Both branches
-- therefore end in a command, even though their replies differ.
type Select = Buy :|| Shop

choice :: Consumer @(Plain Pole) 0 '[] Select
choice = cont @Select \x ->
  caseOf x (cut acceptOrder) (cut acceptQuery)

selectBuy :: Unit ~> Dual (Dual Receipt)
selectBuy = runClosed @(Plain Pole) @(Neg (Receiver Result)) $ cont \r ->
  cut choice (inl (toExpr @(Plain Pole) (tea, card, r)))

selectShop :: Unit ~> Dual (Dual Price)
selectShop = runClosed @(Plain Pole) @(Neg (Receiver (F Price))) $ cont \r ->
  cut choice (inr (toExpr @(Plain Pole) (tea, r)))

-- * A broker

-- The buyer supplies a suspended order and the seller consumes an order.
-- Forward the name and credit unchanged, wrapping the buyer's return
-- address so the receipt gets annotated on the way back.
type Ports = Thunk Buy :** Receiver Buy

broker :: Consumer @(Plain Pole) 0 '[] Ports
broker = cont \(fromBuyer, toSeller) -> SMC.do
  (name, credit, toBuyer) <- force fromBuyer
  forward <- thunk (cont \receipt -> annotate -< receipt |> force toBuyer)
  (name, credit, forward) |> force toSeller

brokeredDeal :: Unit ~> Dual (Dual Receipt)
brokeredDeal = runClosed @(Plain Pole) @(Neg (Receiver Result)) $ cont \reply ->
  (thunk (give (tea, card, reply)), thunk acceptOrder) |> broker

-- * Buying through the broker in direct style

-- With a fixed route the seller returns a receipt directly. The rest of
-- the block consumes it. The reply is an arrow supplied when assembling
-- the process, so the order carries no return address.
brokerDirect
  :: forall {c} (p :: c +-> LINEAR) b
   . (Corepresentable p, Strong Tensor (Induced p))
  => p (Name ** Credit) (p %% Receipt)
  -> p Receipt b
  -> p (Name ** Credit) b
brokerDirect sell reply = unPlain $ runExpr @(Plain p) @(F Name :** F Credit) @(G b) \(name, credit) -> SMC.do
  receipt <- sell -< (name, credit)
  liftExpr @(G b) (plain (lmap annotate reply)) receipt

order :: Unit ~> Name ** Credit
order = (tea M.** card) . leftUnitorInv

directDeal :: Unit ~> Dual (Dual Receipt)
directDeal = index (brokerDirect @Pole (lmap computeByHand corepUniv) (corepUniv @Pole @Receipt)) . order

plainDeal :: String
plainDeal = case brokerDirect @(KleisliForget Id) (KleisliForget (Id computeByHand)) (KleisliForget (Id (obj @Receipt))) of
  KleisliForget (Id f) -> counitUr (unLinear (f . order) ())

-- * Buying without a broker using categorical combinators

-- | Compute 'deal' with the return address and cut written out explicitly.
dealByHand :: Unit ~> Dual (Dual Receipt)
dealByHand =
  dual (rightUnitorInv @_ @(Dual Receipt))
    . linDist @_ @Unit @(Dual Receipt) @Unit (dualityCounitSA @BuyObj . (sellerByHand M.** buyerByHand))

-- | 'Buy' as an object of 'LINEAR'.
type BuyObj :: LINEAR
type BuyObj = Name ** Credit ** Dual Receipt

-- | The seller: a consumer of the order, given as the transpose of what it does with one.
sellerByHand :: Unit ~> Dual BuyObj
sellerByHand =
  dual (rightUnitorInv @_ @BuyObj)
    . linDist @_ @Unit @BuyObj @Unit
      ( dualityCounitSA @Receipt
          . swap @_ @Receipt @(Dual Receipt)
          . (computeByHand M.** obj @(Dual Receipt))
          . leftUnitor @_ @BuyObj
      )

-- | The buyer: from where the receipt should go to the order.
buyerByHand :: Dual Receipt ~> BuyObj
buyerByHand =
  ((tea M.** card) M.** obj @(Dual Receipt))
    . (leftUnitorInv @_ @Unit M.** obj @(Dual Receipt))
    . leftUnitorInv @_ @(Dual Receipt)

tea :: Unit ~> Name
tea = Linear \() -> Ur "tea"

card :: Unit ~> Credit
card = Linear \() -> Ur 1234

computeByHand :: Name ** Credit ~> Receipt
computeByHand = Linear \(Ur n, Ur c) -> Ur (n ++ ", paid with " ++ show c)

-- * Helpers

lookupPrice :: Name ~> Price
lookupPrice = Linear \(Ur n) -> Ur (length n)

annotate :: Receipt ~> Receipt
annotate = Linear \(Ur s) -> Ur (s ++ " (via broker)")
