{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Connect a final output of one command to the first input of another.
-- The other inputs and outputs stay in order. The two polarities use
-- opposite transposes of a profunctor element.
module Proarrow.Category.Monoidal.Cut
  ( PositiveCut (..)
  , NegativeCut (..)
  , UpAt
  , DnAt
  , PositiveAction (..)
  , NegativeAction (..)
  , unitCutP
  , unitCutN
  , orderedCut
  ) where

import Data.Kind (Constraint)
import Proarrow.Adjunction ()
import Proarrow.Category.Instance.Kleisli (FreydLeft, FreydRight, KLEISLI (KL), KleisliForget (..), KleisliFree (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , Tensor
  , first
  , obj2
  , second
  , swapInner
  )
import Proarrow.Category.Monoidal.Action (Act, MonoidalAction)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..))
import Proarrow.Category.Monoidal.Rev (REV (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, first', second')
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), UN, lmap, rmap, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted (OnC (..), OnV (..), Restricted (..), Stacks, Values)
import Proarrow.Profunctor.Representable (Representable (..), withObRep)
import Proarrow.Tools.Laws (ProEquation, ProLaw (..), ProLaws (..), (=:=))
import Prelude (Applicative, String, snd, ($), (<$>))

-- | Shift at the original profunctor, then strip the object wrapper.
-- Shifting at 'Restricted' itself would also shift through an endpoint.
type UpAt p a = UN KL (p %% KL a)

-- | The input object of a suspended computation, in the value base.
type DnAt p b = UN KL (p % KL b)

-- | Connect a returned value to a value input. All tensors are in the
-- base categories. The identity is @Restricted corepUniv@. With
-- no residual ports cut agrees with @rmap (coindex g) f@ inside @p@.
type PositiveCut :: forall {j} {k} {v :: CAT j} {c :: CAT k}. (KLEISLI c +-> KLEISLI v) -> Constraint
class
  (Corepresentable p, Promonad v, Promonad c, Monoidal j, Monoidal k) =>
  PositiveCut (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))
  where
  cutP
    :: forall a x y z w
     . (Ob a, Ob x, Ob y, Ob z, Ob w)
    => Restricted p x (y ** UpAt p a) -> Restricted p (a ** z) w -> Restricted p (x ** z) (y ** w)

-- | Connect a computation to a suspended input. The identity is
-- @Restricted repUniv@. With no residual ports cut agrees with
-- @lmap (index f) g@ inside @p@. Negative then positive cuts associate.
type NegativeCut :: forall {j} {k} {v :: CAT j} {c :: CAT k}. (KLEISLI c +-> KLEISLI v) -> Constraint
class
  (Representable p, Promonad v, Promonad c, Monoidal j, Monoidal k) =>
  NegativeCut (p :: KLEISLI (c :: CAT k) +-> KLEISLI (v :: CAT j))
  where
  cutN
    :: forall b x y z w
     . (Ob b, Ob x, Ob y, Ob z, Ob w)
    => Restricted p x (y ** b) -> Restricted p (DnAt p b ** z) w -> Restricted p (x ** z) (y ** w)

instance (Freyd (q :: CAT k)) => PositiveCut (OnV (KleisliForget q)) where
  cutP @a @_ @y @z (Restricted (OnV (KleisliForget f))) (Restricted (OnV (KleisliForget g))) =
    Restricted (OnV (KleisliForget (orderedCut @q @a @y @z f g)))
instance (Freyd (q :: CAT k)) => NegativeCut (OnC (KleisliFree q)) where
  cutN @b @_ @y @z (Restricted (OnC (KleisliFree f))) (Restricted (OnC (KleisliFree g))) =
    Restricted (OnC (KleisliFree (orderedCut @q @b @y @z f g)))

-- Ordinary endpoints already have structural tensors on both sides.
instance
  (Monoidal v, Monoidal c, PositiveAction Tensor (p :: c +-> v))
  => PositiveCut (OnV (OnC p))
  where
  cutP @a @x @y @z @w (Restricted (OnV (OnC f))) (Restricted (OnV (OnC g))) =
    Restricted (OnV (OnC (cutWithP @Tensor @p @a @x @y @z @w f g)))
instance
  (Monoidal v, Monoidal c, NegativeAction RightTensor (p :: c +-> v))
  => NegativeCut (OnV (OnC p))
  where
  cutN @b @x @y @z @w (Restricted (OnV (OnC f))) (Restricted (OnV (OnC g))) =
    Restricted (OnV (OnC (cutWithN @RightTensor @p @b @x @y @z @w f g)))

-- | Cut at a value object @a@. The residual output acts on the left.
-- Its maps must be natural across the consumer. Use 'Tensor' for
-- ordinary outputs and 'FreydLeft' for pure wires beside Kleisli arrows.
type PositiveAction :: forall {c} {v} {r}. ((r, c) +-> c) -> (c +-> v) -> Constraint
class (Corepresentable p, Monoidal v, MonoidalAction t) => PositiveAction (t :: (r, c) +-> c) (p :: c +-> v) | p -> t where
  cutWithP
    :: forall a x y z w
     . (Ob a, Ob x, Ob y, Ob z, Ob w)
    => p x (Act t y (p %% a)) -> p (a ** z) w -> p (x ** z) (Act t y w)

-- | Cut at a computation object @b@. The residual input acts on the right.
-- Use 'RightTensor' for ordinary inputs and 'FreydRight' for pure wires
-- beside Kleisli arrows. When both cuts use the ordinary tensors, a
-- negative cut followed by a positive cut must associate along a chain.
-- The other mixed order and interchange of independent cuts are unrestricted.
type NegativeAction :: forall {c} {v} {r}. ((REV r, v) +-> v) -> (c +-> v) -> Constraint
class
  (Representable p, Monoidal c, Monoidal r, MonoidalAction t) =>
  NegativeAction (t :: (REV r, v) +-> v) (p :: c +-> v)
    | p -> t
  where
  cutWithN
    :: forall b x y (z :: r) w
     . (Ob b, Ob x, Ob y, Ob z, Ob w)
    => p x (y ** b) -> p (Act t (R z) (p % b)) w -> p (Act t (R z) x) (y ** w)

-- | Focus on the value unit. Supply the extra output next to the
-- residual @r@. For ordinary tensor this takes a map @Unit ~> p %% Unit@
-- together with the inverse right unitor.
unitCutP
  :: forall {c} {v} {j} (p :: c +-> v) (r :: j) {t} x y z w
   . (PositiveAction t p, Ob r)
  => (y ~> Act t r (p %% Unit)) -> p x y -> p z w -> p (x ** z) (Act t r w)
unitCutP supply f g =
  cutWithP @t @p @Unit @x @r @z @w (rmap supply f) (lmap (leftUnitor @v @z) g) \\ f \\ g

-- | Focus on the computation unit. Consume the extra input next to
-- the residual @r@. For ordinary tensor this takes a map @p % Unit ~> Unit@
-- together with the left unitor.
unitCutN
  :: forall {c} {v} {j} (p :: c +-> v) (r :: j) {t} x y z w
   . (NegativeAction t p, Ob r)
  => (Act t (R r) (p % Unit) ~> z) -> p x y -> p z w -> p (Act t (R r) x) (y ** w)
unitCutN consume f g =
  cutWithN @t @p @Unit @x @y @r @w (rmap (rightUnitorInv @c @y) f) (lmap consume g) \\ f \\ g

-- | Connect the last output of the first command to the first input
-- of the second, running their effects in that order.
orderedCut
  :: forall {k} (p :: CAT k) a y z x w
   . (Freyd p, Ob a, Ob y, Ob z)
  => p x (y ** a) -> p (a ** z) w -> p (x ** z) (y ** w)
orderedCut f g = second' @y g . rmap (associator @k @y @a @z) (first' @z f)

-- Adapt the action-based SMC interface at its single Kleisli endpoint.
instance (Freyd p) => PositiveAction (FreydLeft p) (KleisliForget p) where
  cutWithP @a @x @y @z @w f g =
    case cutP @(Values (KleisliForget p)) @a @x @y @z @(UN KL w) (Restricted (OnV f)) (Restricted (OnV g)) of
      Restricted (OnV h) -> h

instance (Freyd p) => NegativeAction (FreydRight p) (KleisliFree p) where
  cutWithN @b @x @y @z @w f g =
    case cutN @(Stacks (KleisliFree p)) @b @(UN KL x) @y @z @w (Restricted (OnC f)) (Restricted (OnC g)) of
      Restricted (OnC h) -> h

instance (Monoidal k) => PositiveAction Tensor (Id :: CAT k) where
  cutWithP @a @_ @y @z (Id f) (Id g) = Id (second @y g . associator @k @y @a @z . first @z f)

instance (Monoidal k) => NegativeAction RightTensor (Id :: CAT k) where
  cutWithN @a @x @y @z = cutWithP @Tensor @Id @a @x @y @z

instance PositiveAction Tensor (->) where
  cutWithP f g (x, z) = let (y, a) = f x in (y, g (a, z))

instance NegativeAction RightTensor (->) where
  cutWithN = cutWithP

-- | Pass the updated state along with the focused result.
instance PositiveAction Tensor (Costar ((,) s)) where
  cutWithP (Costar f) (Costar g) = Costar \(s, (x, z)) ->
    let (y, (s', a)) = f (s, x)
    in (y, g (s', (a, z)))

-- | The consumer chooses the state at which to observe the focused result.
-- The residual output is observed at the incoming state.
instance NegativeAction RightTensor (Costar ((,) s)) where
  cutWithN (Costar f) (Costar g) = Costar \(s, (x, z)) ->
    let (y, _) = f (s, x)
        b s' = snd (f (s', x))
    in (y, g (s, (b, z)))

-- Group the two input pairs by command. The consumer supplies the
-- continuation for a positive cut, the producer for a negative cut.
instance (Dialogue k) => PositiveAction Tensor (Pole @k) where
  cutWithP @a @x @(OP y) @z @(OP w) (Pole f) (Pole g) =
    withOb2 @k @x @z $
      withOb2 @k @y @w $
        withOb2 @k @z @w $
          withObDual @k @a $
            let h = unOp (coindex (Pole @a @(z ** w) (g . associatorInv @k @a @z @w)))
            in Pole (f . associator @k @x @y @(Dual a) . (obj2 @x @y ** h) . swapInner @x @z @y @w)

instance (Dialogue k) => NegativeAction RightTensor (Pole @k) where
  cutWithN @(OP b) @x @(OP y) @z @(OP w) (Pole f) (Pole g) =
    withOb2 @k @x @z $
      withOb2 @k @y @w $
        withOb2 @k @x @y $
          withObDual @k @b $
            let h = index (Pole @(x ** y) @b (f . associator @k @x @y @b))
            in Pole (g . associatorInv @k @(Dual b) @z @w . (h ** obj2 @z @w) . swapInner @x @z @y @w)

-- Once a focus is chosen both cuts have the same residual ports.
newtype CutAt (p :: c +-> v) (a :: v) (b :: c)
  = CutAt
      ( forall x y z w
         . (Ob x, Ob y, Ob z, Ob w)
        => p x (y ** b) -> p (a ** z) w -> p (x ** z) (y ** w)
      )

-- The tensor need not determine either factor.
atP :: forall p a. (PositiveAction Tensor p, Ob a) => CutAt p a (p %% a)
atP = CutAt \ @x @y @z @w f g ->
  case cutP @(Values (Stacks p)) @a @x @y @z @w (Restricted (OnV (OnC f))) (Restricted (OnV (OnC g))) of
    Restricted (OnV (OnC h)) -> h

atN :: forall p b. (NegativeAction RightTensor p, Ob b) => CutAt p (p % b) b
atN = CutAt \ @x @y @z @w f g ->
  case cutN @(Values (Stacks p)) @b @x @y @z @w (Restricted (OnV (OnC f))) (Restricted (OnV (OnC g))) of
    Restricted (OnV (OnC h)) -> h

-- The laws need commands with connected ports. Draw arbitrary arrows
-- between their transposes so the middle objects agree by construction.
type Draw k m = forall (a :: k) b. (Ob a, Ob b) => String -> m (a ~> b)

positive
  :: forall {c} {v} (p :: c +-> v) x b m
   . (Corepresentable p, Ob x, Ob b, Applicative m)
  => Draw c m -> String -> m (p x b)
positive gen name = withObCorep @p @x (cotabulate <$> gen @(p %% x) @b name)

negative
  :: forall {c} {v} (p :: c +-> v) x b m
   . (Representable p, Ob x, Ob b, Applicative m)
  => Draw v m -> String -> m (p x b)
negative gen name = withObRep @p @b (tabulate <$> gen @x @(p % b) name)

-- Reassociate the two intermediate commands to expose the next focus.
chain
  :: forall {c} {v} (p :: c +-> v) a b d e x y z w t u m
   . (Profunctor p, Monoidal c, Monoidal v, Applicative m, Ob a, Ob b, Ob d, Ob e, Ob x, Ob y, Ob z, Ob w, Ob t, Ob u)
  => CutAt p a b -> CutAt p d e -> p x (y ** b) -> p (a ** z) (w ** e) -> p (d ** t) u -> m (ProEquation p)
chain (CutAt ab) (CutAt de) f g h =
  withOb2 @c @w @e $
    withOb2 @v @a @z $
      withOb2 @c @y @w $
        withOb2 @v @x @z $
          withOb2 @c @w @u $
            withOb2 @v @z @t $
              let fg = rmap (associatorInv @c @y @w @e) (ab @x @y @z @(w ** e) f g)
                  gh = lmap (associatorInv @v @a @z @t) (de @(a ** z) @w @t @u g h)
              in de @(x ** z) @(y ** w) @t @u fg h
                   =:= dimap (associator @v @x @z @t) (associatorInv @c @y @w @u) (ab @x @y @(z ** t) @(w ** u) f gh)

-- Naturality in the four external ports, with the input arrows contravariant.
natural
  :: forall {c} {v} (p :: c +-> v) a b x y z w x' y' z' w' m
   . (Profunctor p, Monoidal c, Monoidal v, Applicative m, Ob a, Ob b, Ob x, Ob y, Ob z, Ob w, Ob x', Ob y', Ob z', Ob w')
  => CutAt p a b
  -> p x (y ** b)
  -> p (a ** z) w
  -> (x' ~> x)
  -> (y ~> y')
  -> (z' ~> z)
  -> (w ~> w')
  -> m (ProEquation p)
natural (CutAt cut) f g i j k l =
  cut @x' @y' @z' @w' (dimap i (first @b j) f) (dimap (second @a k) l g)
    =:= dimap (i ** k) (j ** l) (cut @x @y @z @w f g)

instance ProLaws (PositiveAction Tensor) where
  proLaws =
    [ ProLaw "left identity" \ @p @z @w @a _ _ mc ->
        withObCorep @p @a $ withOb2 @_ @a @z $ do
          g <- positive @p @(a ** z) @w mc "g"
          g =:= rmap leftUnitor (cutWithP @Tensor @p @a @a @Unit @z @w (rmap leftUnitorInv (corepUniv @p @a)) g)
    , ProLaw "right identity" \ @p @x @y @a _ _ mc ->
        withObCorep @p @a $ withOb2 @_ @y @(p %% a) $ do
          f <- positive @p @x @(y ** (p %% a)) mc "f"
          f =:= lmap rightUnitorInv (cutWithP @Tensor @p @a @x @y @Unit @(p %% a) f (lmap rightUnitor (corepUniv @p @a)))
    , ProLaw "closed composition" \ @p @x @w @a _ _ mc ->
        withObCorep @p @a $ do
          f <- positive @p @x @(p %% a) mc "f"
          g <- positive @p @a @w mc "g"
          case atP @p @a of
            CutAt cut ->
              rmap (coindex g) f
                =:= dimap
                  rightUnitorInv
                  leftUnitor
                  (cut @x @Unit @Unit @w (rmap leftUnitorInv f) (lmap rightUnitor g))
    , ProLaw "naturality" \ @p @x @y @a @b @z @w _ mv mc ->
        withObCorep @p @a $ withOb2 @_ @y @(p %% a) $ withOb2 @_ @a @z $ do
          f <- positive @p @x @(y ** (p %% a)) mc "f"
          g <- positive @p @(a ** z) @w mc "g"
          i <- mv @z @x "i"
          j <- mc @y @b "j"
          k <- mv @a @z "k"
          l <- mc @w @b "l"
          natural @p @a @(p %% a) @x @y @z @w @z @b @a @b (atP @p @a) f g i j k l
    , ProLaw "associativity" \ @p @x @y @a @b @z _ _ mc ->
        withObCorep @p @a $
          withObCorep @p @z $
            withOb2 @_ @y @(p %% a) $
              withOb2 @_ @a @z $
                withOb2 @_ @b @(p %% z) $
                  withOb2 @_ @z @x $ do
                    f <- positive @p @x @(y ** (p %% a)) mc "f"
                    g <- positive @p @(a ** z) @(b ** (p %% z)) mc "g"
                    h <- positive @p @(z ** x) @y mc "h"
                    chain @p @a @(p %% a) @z @(p %% z) @x @y @z @b @x @y (atP @p @a) (atP @p @z) f g h
    ]

instance ProLaws (NegativeAction RightTensor) where
  proLaws =
    [ ProLaw "left identity" \ @p @z @w @_ @b _ mv _ ->
        withObRep @p @b $ withOb2 @_ @(p % b) @z $ do
          g <- negative @p @((p % b) ** z) @w mv "g"
          g =:= rmap leftUnitor (cutWithN @RightTensor @p @b @(p % b) @Unit @z @w (rmap leftUnitorInv (repUniv @p @b)) g)
    , ProLaw "right identity" \ @p @x @y @_ @b _ mv _ ->
        withObRep @p @b $ withOb2 @_ @y @b $ do
          f <- negative @p @x @(y ** b) mv "f"
          f =:= lmap rightUnitorInv (cutWithN @RightTensor @p @b @x @y @Unit @b f (lmap rightUnitor (repUniv @p @b)))
    , ProLaw "closed composition" \ @p @x @w @_ @b _ mv _ ->
        withObRep @p @b $ do
          f <- negative @p @x @b mv "f"
          g <- negative @p @(p % b) @w mv "g"
          case atN @p @b of
            CutAt cut ->
              lmap (index f) g
                =:= dimap
                  rightUnitorInv
                  leftUnitor
                  (cut @x @Unit @Unit @w (rmap leftUnitorInv f) (lmap rightUnitor g))
    , ProLaw "naturality" \ @p @x @y @a @b @z @w _ mv mc ->
        withObRep @p @b $ withOb2 @_ @y @b $ withOb2 @_ @(p % b) @z $ do
          f <- negative @p @x @(y ** b) mv "f"
          g <- negative @p @((p % b) ** z) @w mv "g"
          i <- mv @z @x "i"
          j <- mc @y @b "j"
          k <- mv @a @z "k"
          l <- mc @w @b "l"
          natural @p @(p % b) @b @x @y @z @w @z @b @a @b (atN @p @b) f g i j k l
    , ProLaw "associativity" \ @p @x @y @_ @b @z @w _ mv _ ->
        withObRep @p @b $
          withObRep @p @w $
            withOb2 @_ @y @b $
              withOb2 @_ @(p % b) @z $
                withOb2 @_ @b @w $
                  withOb2 @_ @(p % w) @x $ do
                    f <- negative @p @x @(y ** b) mv "f"
                    g <- negative @p @((p % b) ** z) @(b ** w) mv "g"
                    h <- negative @p @((p % w) ** x) @y mv "h"
                    chain @p @(p % b) @b @(p % w) @w @x @y @z @b @x @y (atN @p @b) (atN @p @w) f g h
    ]
