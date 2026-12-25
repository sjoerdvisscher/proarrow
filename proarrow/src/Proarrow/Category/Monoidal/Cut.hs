{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Connect the first output of one command to the last input of another.
-- The other inputs and outputs stay in order. The two polarities use
-- opposite transposes of a profunctor element.
module Proarrow.Category.Monoidal.Cut
  ( PositiveCut (..)
  , NegativeCut (..)
  , CutUp
  , CutDn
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
  , SymMonoidal (swap)
  , Tensor
  , first
  , obj2
  , second
  )
import Proarrow.Category.Monoidal.Action (Act, MonoidalAction)
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..))
import Proarrow.Category.Monoidal.Rev (REV (..), RightTensor)
import Proarrow.Category.Monoidal.Strength (Freyd, first', second')
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), UN, lmap, obj, rmap, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Restricted
  ( Plain
  , Restricted
  , ViaForget
  , ViaFree
  , plain
  , unPlain
  , pattern ViaForget
  , pattern ViaFree
  )
import Proarrow.Profunctor.Representable (Representable (..), withObRep)
import Proarrow.Tools.Laws (ProEquation, ProLaw (..), ProLaws (..), (=:=))
import Prelude (Applicative, String, fst, ($), (<$>))

-- | Object shifts for the two cut identities. They need not represent
-- the profunctor on the categories where the residual tensors live.
type CutUp :: forall {c} {v}. (c +-> v) -> v -> c
type family CutUp p a

type CutDn :: forall {c} {v}. (c +-> v) -> c -> v
type family CutDn p b

-- | Connect a returned value to a value input. Cutting against 'var'
-- on either side is the identity up to unitors.
type PositiveCut :: forall {c} {v}. (c +-> v) -> Constraint
class (Profunctor p, Monoidal v, Monoidal c) => PositiveCut (p :: c +-> v) where
  var :: forall a. (Ob a) => p a (CutUp p a)
  cutP
    :: forall a x y z w
     . (Ob a, Ob x, Ob y, Ob z, Ob w)
    => p x (CutUp p a ** y) -> p (z ** a) w -> p (z ** x) (w ** y)

-- | Connect a computation to a suspended input. Cutting against 'covar'
-- on either side is the identity up to unitors. Negative then positive
-- cuts associate along a chain.
type NegativeCut :: forall {c} {v}. (c +-> v) -> Constraint
class (Profunctor p, Monoidal v, Monoidal c) => NegativeCut (p :: c +-> v) where
  covar :: forall b. (Ob b) => p (CutDn p b) b
  cutN
    :: forall b x y z w
     . (Ob b, Ob x, Ob y, Ob z, Ob w)
    => p x (b ** y) -> p (z ** CutDn p b) w -> p (z ** x) (w ** y)

-- | Shift at the original profunctor, then strip the object wrapper.
-- Shifting at 'Restricted' itself would also shift through an endpoint.
type UpAt p a = UN KL (p %% KL a)

-- | The input object of a suspended computation, in the value base.
type DnAt p b = UN KL (p % KL b)

type instance CutUp (Restricted p) a = UpAt p a
type instance CutDn (Restricted p) b = DnAt p b

instance (Freyd (q :: CAT k)) => PositiveCut (Restricted (ViaForget q)) where
  var = ViaForget id
  cutP @a @_ @y @z (ViaForget f) (ViaForget g) =
    ViaForget (orderedCut @q @a @y @z f g)
instance (Freyd (q :: CAT k)) => NegativeCut (Restricted (ViaFree q)) where
  covar = ViaFree id
  cutN @b @_ @y @z (ViaFree f) (ViaFree g) =
    ViaFree (orderedCut @q @b @y @z f g)

-- Ordinary endpoints already have structural tensors on both sides.
instance
  (Monoidal v, Monoidal c, PositiveAction RightTensor (p :: c +-> v))
  => PositiveCut (Restricted (Plain p))
  where
  var = plain corepUniv
  cutP @a @x @y @z @w f g =
    plain (cutWithP @RightTensor @p @a @x @y @z @w (unPlain f) (unPlain g))
instance
  (Monoidal v, Monoidal c, NegativeAction Tensor (p :: c +-> v))
  => NegativeCut (Restricted (Plain p))
  where
  covar = plain repUniv
  cutN @b @x @y @z @w f g =
    plain (cutWithN @Tensor @p @b @x @y @z @w (unPlain f) (unPlain g))

-- | Cut at a value object @a@. The residual output acts on the right.
-- Its maps must be natural across the consumer. Use 'RightTensor' for
-- ordinary outputs and 'FreydRight' for pure wires beside Kleisli arrows.
type PositiveAction :: forall {c} {v} {r}. ((REV r, c) +-> c) -> (c +-> v) -> Constraint
class
  (Corepresentable p, Monoidal v, Monoidal r, MonoidalAction t) =>
  PositiveAction (t :: (REV r, c) +-> c) (p :: c +-> v)
    | p -> t
  where
  cutWithP
    :: forall a x (y :: r) z w
     . (Ob a, Ob x, Ob y, Ob z, Ob w)
    => p x (Act t (R y) (p %% a)) -> p (z ** a) w -> p (z ** x) (Act t (R y) w)

-- | Cut at a computation object @b@. The residual input acts on the left.
-- Use 'Tensor' for ordinary inputs and 'FreydLeft' for pure wires
-- beside Kleisli arrows. When both cuts use the ordinary tensors, a
-- negative cut followed by a positive cut must associate along a chain.
-- The other mixed order and interchange of independent cuts are unrestricted.
type NegativeAction :: forall {c} {v} {r}. ((r, v) +-> v) -> (c +-> v) -> Constraint
class
  (Representable p, Monoidal c, MonoidalAction t) =>
  NegativeAction (t :: (r, v) +-> v) (p :: c +-> v)
    | p -> t
  where
  cutWithN
    :: forall b x y (z :: r) w
     . (Ob b, Ob x, Ob y, Ob z, Ob w)
    => p x (b ** y) -> p (Act t z (p % b)) w -> p (Act t z x) (w ** y)

-- | Focus on the value unit. Supply the extra output next to the
-- residual @r@. For ordinary tensor this takes a map @Unit ~> p %% Unit@
-- together with the inverse left unitor.
unitCutP
  :: forall {c} {v} {j} (p :: c +-> v) (r :: j) {t} x y z w
   . (PositiveAction t p, Ob r)
  => (y ~> Act t (R r) (p %% Unit)) -> p x y -> p z w -> p (z ** x) (Act t (R r) w)
unitCutP supply f g =
  cutWithP @t @p @Unit @x @r @z @w (rmap supply f) (lmap (rightUnitor @v @z) g) \\ f \\ g

-- | Focus on the computation unit. Consume the extra input next to
-- the residual @r@. For ordinary tensor this takes a map @p % Unit ~> Unit@
-- together with the right unitor.
unitCutN
  :: forall {c} {v} {j} (p :: c +-> v) (r :: j) {t} x y z w
   . (NegativeAction t p, Ob r)
  => (Act t r (p % Unit) ~> z) -> p x y -> p z w -> p (Act t r x) (w ** y)
unitCutN consume f g =
  cutWithN @t @p @Unit @x @y @r @w (rmap (leftUnitorInv @c @y) f) (lmap consume g) \\ f \\ g

-- | Connect the first output of the producer to the last input
-- of the second, running their effects in that order.
orderedCut
  :: forall {k} (p :: CAT k) a y z x w
   . (Freyd p, Ob a, Ob y, Ob z)
  => p x (a ** y) -> p (z ** a) w -> p (z ** x) (w ** y)
orderedCut f g = first' @y g . rmap (associatorInv @k @z @a @y) (second' @z f)

-- Both presentations use the same order of effects.
instance (Freyd p) => PositiveAction (FreydRight p) (KleisliForget p) where
  cutWithP @a @_ @y @z (KleisliForget f) (KleisliForget g) =
    KleisliForget (orderedCut @p @a @y @z f g)

instance (Freyd p) => NegativeAction (FreydLeft p) (KleisliFree p) where
  cutWithN @b @_ @y @z (KleisliFree f) (KleisliFree g) =
    KleisliFree (orderedCut @p @b @y @z f g)

instance (Monoidal k) => PositiveAction RightTensor (Id :: CAT k) where
  cutWithP @a @_ @y @z (Id f) (Id g) = Id (first @y g . associatorInv @k @z @a @y . second @z f)

instance (Monoidal k) => NegativeAction Tensor (Id :: CAT k) where
  cutWithN @a @x @y @z = cutWithP @RightTensor @Id @a @x @y @z

instance PositiveAction RightTensor (->) where
  cutWithP f g (z, x) = let (a, y) = f x in (g (z, a), y)

instance NegativeAction Tensor (->) where
  cutWithN = cutWithP

-- | Pass the updated state along with the focused result.
instance PositiveAction RightTensor (Costar ((,) s)) where
  cutWithP (Costar f) (Costar g) = Costar \(s, (z, x)) ->
    let ((s', a), y) = f (s, x)
    in (g (s', (z, a)), y)

-- | The consumer chooses the state at which to observe the focused result.
-- The residual output is observed at the incoming state.
instance NegativeAction Tensor (Costar ((,) s)) where
  cutWithN (Costar f) (Costar g) = Costar \(s, (z, x)) ->
    let (_, y) = f (s, x)
        b s' = fst (f (s', x))
    in (g (s, (z, b)), y)

-- Group the two input pairs by command. The consumer supplies the
-- continuation for a positive cut, the producer for a negative cut.
instance (Dialogue k) => PositiveAction RightTensor (Pole @k) where
  cutWithP @a @x @(OP y) @z @(OP w) (Pole f) (Pole g) =
    withOb2 @k @z @x $
      withOb2 @k @w @y $
        withOb2 @k @z @w $
          withObDual @k @a $
            let h = unOp (coindex (Pole @a @(z ** w) (g . first @w (swap @k @a @z) . associatorInv @k @a @z @w)))
            in Pole
                 ( f
                     . second @x (h ** obj @y)
                     . second @x (associatorInv @k @z @w @y)
                     . associator @k @x @z @(w ** y)
                     . (swap @k @z @x ** obj2 @w @y)
                 )

instance (Dialogue k) => NegativeAction Tensor (Pole @k) where
  cutWithN @(OP b) @x @(OP y) @z @(OP w) (Pole f) (Pole g) =
    withOb2 @k @z @x $
      withOb2 @k @w @y $
        withOb2 @k @x @y $
          withObDual @k @b $
            let h = index (Pole @(x ** y) @b (f . second @x (swap @k @y @b) . associator @k @x @y @b))
            in Pole
                 ( g
                     . first @w (obj @z ** h)
                     . first @w (associator @k @z @x @y)
                     . associatorInv @k @(z ** x) @y @w
                     . (obj2 @z @x ** swap @k @w @y)
                 )

-- Once a focus is chosen both cuts have the same residual ports.
newtype CutAt (p :: c +-> v) (a :: v) (b :: c)
  = CutAt
      ( forall x y z w
         . (Ob x, Ob y, Ob z, Ob w)
        => p x (b ** y) -> p (z ** a) w -> p (z ** x) (w ** y)
      )

-- The tensor need not determine either factor.
atP :: forall p a. (PositiveAction RightTensor p, Ob a) => CutAt p a (p %% a)
atP = CutAt \ @x @y @z @w f g ->
  unPlain (cutP @(Restricted (Plain p)) @a @x @y @z @w (plain f) (plain g))

atN :: forall p b. (NegativeAction Tensor p, Ob b) => CutAt p (p % b) b
atN = CutAt \ @x @y @z @w f g ->
  unPlain (cutN @(Restricted (Plain p)) @b @x @y @z @w (plain f) (plain g))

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
  => CutAt p a b -> CutAt p d e -> p x (b ** y) -> p (z ** a) (e ** w) -> p (t ** d) u -> m (ProEquation p)
chain (CutAt ab) (CutAt de) f g h =
  withOb2 @c @e @w $
    withOb2 @v @z @a $
      withOb2 @c @w @y $
        withOb2 @v @z @x $
          withOb2 @c @u @w $
            withOb2 @v @t @z $
              let fg = rmap (associator @c @e @w @y) (ab @x @y @z @(e ** w) f g)
                  gh = lmap (associator @v @t @z @a) (de @(z ** a) @w @t @u g h)
              in de @(z ** x) @(w ** y) @t @u fg h
                   =:= dimap (associatorInv @v @t @z @x) (associator @c @u @w @y) (ab @x @y @(t ** z) @(u ** w) f gh)

-- Naturality in the four external ports, with the input arrows contravariant.
natural
  :: forall {c} {v} (p :: c +-> v) a b x y z w x' y' z' w' m
   . (Profunctor p, Monoidal c, Monoidal v, Applicative m, Ob a, Ob b, Ob x, Ob y, Ob z, Ob w, Ob x', Ob y', Ob z', Ob w')
  => CutAt p a b
  -> p x (b ** y)
  -> p (z ** a) w
  -> (x' ~> x)
  -> (y ~> y')
  -> (z' ~> z)
  -> (w ~> w')
  -> m (ProEquation p)
natural (CutAt cut) f g i j k l =
  cut @x' @y' @z' @w' (dimap i (second @b j) f) (dimap (first @a k) l g)
    =:= dimap (k ** i) (l ** j) (cut @x @y @z @w f g)

instance ProLaws (PositiveAction RightTensor) where
  proLaws =
    [ ProLaw "left identity" \ @p @z @w @a _ _ mc ->
        withObCorep @p @a $ withOb2 @_ @z @a $ do
          g <- positive @p @(z ** a) @w mc "g"
          case atP @p @a of
            CutAt cut -> g =:= rmap rightUnitor (cut @a @Unit @z @w (rmap rightUnitorInv (unPlain (var @(Restricted (Plain p)) @a))) g)
    , ProLaw "right identity" \ @p @x @y @a _ _ mc ->
        withObCorep @p @a $ withOb2 @_ @(p %% a) @y $ do
          f <- positive @p @x @((p %% a) ** y) mc "f"
          case atP @p @a of
            CutAt cut -> f =:= lmap leftUnitorInv (cut @x @y @Unit @(p %% a) f (lmap leftUnitor (unPlain (var @(Restricted (Plain p)) @a))))
    , ProLaw "closed composition" \ @p @x @w @a _ _ mc ->
        withObCorep @p @a $ do
          f <- positive @p @x @(p %% a) mc "f"
          g <- positive @p @a @w mc "g"
          case atP @p @a of
            CutAt cut ->
              rmap (coindex g) f
                =:= dimap
                  leftUnitorInv
                  rightUnitor
                  (cut @x @Unit @Unit @w (rmap rightUnitorInv f) (lmap leftUnitor g))
    , ProLaw "naturality" \ @p @x @y @a @b @z @w _ mv mc ->
        withObCorep @p @a $ withOb2 @_ @(p %% a) @y $ withOb2 @_ @z @a $ do
          f <- positive @p @x @((p %% a) ** y) mc "f"
          g <- positive @p @(z ** a) @w mc "g"
          i <- mv @z @x "i"
          j <- mc @y @b "j"
          k <- mv @a @z "k"
          l <- mc @w @b "l"
          natural @p @a @(p %% a) @x @y @z @w @z @b @a @b (atP @p @a) f g i j k l
    , ProLaw "associativity" \ @p @x @y @a @b @z _ _ mc ->
        withObCorep @p @a $
          withObCorep @p @z $
            withOb2 @_ @(p %% a) @y $
              withOb2 @_ @z @a $
                withOb2 @_ @(p %% z) @b $
                  withOb2 @_ @x @z $ do
                    f <- positive @p @x @((p %% a) ** y) mc "f"
                    g <- positive @p @(z ** a) @((p %% z) ** b) mc "g"
                    h <- positive @p @(x ** z) @y mc "h"
                    chain @p @a @(p %% a) @z @(p %% z) @x @y @z @b @x @y (atP @p @a) (atP @p @z) f g h
    ]

instance ProLaws (NegativeAction Tensor) where
  proLaws =
    [ ProLaw "left identity" \ @p @z @w @_ @b _ mv _ ->
        withObRep @p @b $ withOb2 @_ @z @(p % b) $ do
          g <- negative @p @(z ** (p % b)) @w mv "g"
          case atN @p @b of
            CutAt cut ->
              g =:= rmap rightUnitor (cut @(p % b) @Unit @z @w (rmap rightUnitorInv (unPlain (covar @(Restricted (Plain p)) @b))) g)
    , ProLaw "right identity" \ @p @x @y @_ @b _ mv _ ->
        withObRep @p @b $ withOb2 @_ @b @y $ do
          f <- negative @p @x @(b ** y) mv "f"
          case atN @p @b of
            CutAt cut -> f =:= lmap leftUnitorInv (cut @x @y @Unit @b f (lmap leftUnitor (unPlain (covar @(Restricted (Plain p)) @b))))
    , ProLaw "closed composition" \ @p @x @w @_ @b _ mv _ ->
        withObRep @p @b $ do
          f <- negative @p @x @b mv "f"
          g <- negative @p @(p % b) @w mv "g"
          case atN @p @b of
            CutAt cut ->
              lmap (index f) g
                =:= dimap
                  leftUnitorInv
                  rightUnitor
                  (cut @x @Unit @Unit @w (rmap rightUnitorInv f) (lmap leftUnitor g))
    , ProLaw "naturality" \ @p @x @y @a @b @z @w _ mv mc ->
        withObRep @p @b $ withOb2 @_ @b @y $ withOb2 @_ @z @(p % b) $ do
          f <- negative @p @x @(b ** y) mv "f"
          g <- negative @p @(z ** (p % b)) @w mv "g"
          i <- mv @z @x "i"
          j <- mc @y @b "j"
          k <- mv @a @z "k"
          l <- mc @w @b "l"
          natural @p @(p % b) @b @x @y @z @w @z @b @a @b (atN @p @b) f g i j k l
    , ProLaw "associativity" \ @p @x @y @_ @b @z @w _ mv _ ->
        withObRep @p @b $
          withObRep @p @w $
            withOb2 @_ @b @y $
              withOb2 @_ @z @(p % b) $
                withOb2 @_ @w @b $
                  withOb2 @_ @x @(p % w) $ do
                    f <- negative @p @x @(b ** y) mv "f"
                    g <- negative @p @(z ** (p % b)) @(w ** b) mv "g"
                    h <- negative @p @(x ** (p % w)) @y mv "h"
                    chain @p @(p % b) @b @(p % w) @w @x @y @z @b @x @y (atN @p @b) (atN @p @w) f g h
    ]
