module Props.Closed (test) where

import Test.Tasty (TestTree, testGroup)

import Proarrow.Category.Instance.FinRel (FINREL)
import Proarrow.Category.Instance.Opposite (OPPOSITE)
import Proarrow.Category.Monoidal.Coclosed ()
import Proarrow.Category.Monoidal.Rev (REV)
import Proarrow.Testing.Laws (testClosed_)
import Props.FinRel ()

-- testClosed_ checks right closure. REV exchanges sides and OPPOSITE
-- exchanges closure with coclosure. FinRel supplies the test arrows.
test :: TestTree
test =
  testGroup
    "Closure dualities"
    [ testGroup "left closure" [testClosed_ @(REV FINREL)]
    , testGroup "right coclosure on the opposite" [testClosed_ @(OPPOSITE (OPPOSITE FINREL))]
    , testGroup "left coclosure on the opposite" [testClosed_ @(REV (OPPOSITE (OPPOSITE FINREL)))]
    ]
