{-# LANGUAGE AllowAmbiguousTypes #-}

-- | The absorption rules shared by the graph and typed rewriting examples.
module Examples.HypergraphRewrite.Absorption (canonicalAbsorptionRulesWith) where

import Prelude hiding ((.))

import Proarrow.Category.Instance.Free (Elem, Elems)
import Proarrow.Category.Instance.OpenHypergraph (SomeSort, sameSort)
import Proarrow.Category.Monoidal (Premonoidal (type (**)))
import Proarrow.Category.Monoidal.Distributive (Distributive (absorbL, absorbR), DistributiveStructures)
import Proarrow.Colimit.Initial (HasInitialObject (..))
import Proarrow.Core (CategoryOf (..), Promonad (..))
import Proarrow.Tools.HypergraphRewrite (Rule, withSortParameters)
import Proarrow.Tools.HypergraphRewrite.Free (FREE_OB, NamedArrows (..), ObjectSyntax, ObjectVariable)

canonicalAbsorptionRulesWith
  :: forall cs l
   . (NamedArrows `Elem` cs, DistributiveStructures `Elems` cs)
  => (forall (a :: ObjectSyntax cs) b. a ~> b -> a ~> b -> Either String (Rule FREE_OB l))
  -> (SomeSort FREE_OB -> Bool)
  -> (SomeSort FREE_OB -> Bool)
  -> Either String [Rule FREE_OB l]
canonicalAbsorptionRulesWith build isInitial isDoubleZero =
  sequence
    [ canonical
        (const True)
        (not . isInitial)
        pL
        (initiate @_ @(ObjectVariable @cs "b") . absorbL @_ @(ObjectVariable @cs "a"))
    , canonical
        rightSource
        (not . isInitial)
        pR
        (initiate @_ @(ObjectVariable @cs "b") . absorbR @_ @(ObjectVariable @cs "a"))
    , canonical
        (const True)
        isInitial
        toZeroL
        (absorbL @_ @(ObjectVariable @cs "a"))
    , canonical
        rightSource
        isInitial
        toZeroR
        (absorbR @_ @(ObjectVariable @cs "a"))
    ]
  where
    pL = namedArrow "p" :: (ObjectVariable @cs "a" ** InitialObject) ~> ObjectVariable @cs "b"
    pR = namedArrow "p" :: (InitialObject ** ObjectVariable @cs "a") ~> ObjectVariable @cs "b"
    toZeroL = namedArrow "p" :: (ObjectVariable @cs "a" ** InitialObject) ~> InitialObject
    toZeroR = namedArrow "p" :: (InitialObject ** ObjectVariable @cs "a") ~> InitialObject
    rightSource = not . isDoubleZero
    canonical
      :: (SomeSort FREE_OB -> Bool)
      -> (SomeSort FREE_OB -> Bool)
      -> (a :: ObjectSyntax cs) ~> b
      -> a ~> b
      -> Either String (Rule FREE_OB l)
    canonical sourceAllowed targetAllowed lhs rhs =
      withSortParameters (checkSorts sourceAllowed targetAllowed) <$> build lhs rhs
    checkSorts sourceAllowed targetAllowed _ [input, output] replacement
      | not (sameSort input output)
      , sourceAllowed input
      , targetAllowed output =
          Just replacement
    checkSorts _ _ _ _ _ = Nothing
