-- | Adjunctions as heteromorphisms: an 'Adjunction' is a profunctor that is both @Representable@ (by the
-- right adjoint) and @Corepresentable@ (by the left adjoint), giving 'unitRep'\/'counitRep' and
-- 'leftAdjunct'\/'rightAdjunct'. Also the profunctor-level notion 'Proadjunction', and the interaction
-- of adjoints with (co)limits.
module Proarrow.Adjunction
  ( module Proarrow.Adjunction.Core
  , module Proarrow.Adjunction.Proadjunction
  , module Proarrow.Adjunction.Induced
  , module Proarrow.Adjunction.Equivalence
  , module Proarrow.Adjunction.Limit
  ) where

import Proarrow.Adjunction.Core
import Proarrow.Adjunction.Equivalence
import Proarrow.Adjunction.Induced
import Proarrow.Adjunction.Limit
import Proarrow.Adjunction.Proadjunction
