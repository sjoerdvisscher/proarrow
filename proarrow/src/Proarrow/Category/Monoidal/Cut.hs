{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Connect the first output of one command to the last input of another.
-- The other inputs and outputs stay in order. The two polarities use
-- opposite transposes of a profunctor element.
module Proarrow.Category.Monoidal.Cut
  ( cutPViaChirality
  , cutNViaChirality
  , PositiveCut (..)
  , NegativeCut (..)
  , rightFromCutP
  , rightFromCutN
  , actFromCutP
  , actFromCutN
  ) where

import Data.Kind (Constraint, Type)
import Proarrow.Category.Instance.Opposite (OPPOSITE (..))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , SymMonoidal (swap)
  , first
  , second
  )
import Proarrow.Category.Monoidal.Chirality (Chirality (..), moveOutput, restoreOutput)
import Proarrow.Category.Monoidal.Closed (LeftClosed, RightClosed)
import Proarrow.Category.Monoidal.Dialogue (Dialogue, Pole)
import Proarrow.Core (CAT, CategoryOf (..), Profunctor (..), Promonad (..), UN, lmap, rmap, type (+->))
import Proarrow.Object (pattern Objs)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), withObCorep)
import Proarrow.Profunctor.Instance.Costar (Costar, pattern Costar)
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..), NegativeBind, PositiveBind, bindN, bindP)
import Proarrow.Profunctor.Instance.Pairing (PairingP)
import Proarrow.Profunctor.Representable (Rep, Representable (..), withObRep)
import Proarrow.Tools.Laws (ProEquation, ProLaw (..), ProLaws (..), (=:=))
import Prelude (Applicative, String, fst, ($), (<$>))

-- | Cut at a value object. The residual output stays on the right.
-- With no residual output, cut must agree with the positive bind,
-- including when the induced strength is supplied independently.
--
-- @bindP f g = rmap rightUnitor (cutWithP (rmap rightUnitorInv f) g)@
type PositiveCut :: forall {c} {v}. (c +-> v) -> Constraint
class (PositiveBind p, Monoidal v, Monoidal c) => PositiveCut (p :: c +-> v) where
  cutWithP
    :: forall a x y z w
     . (Ob a, Ob x, Ob y, Ob z, Ob w)
    => p x ((p %% a) ** y) -> p (z ** a) w -> p (z ** x) (w ** y)

-- | Cut at a computation object. The residual input stays on the left.
-- With no residual input, cut must agree with the negative bind,
-- including when the coinduced strength is supplied independently.
--
-- @bindN f g = lmap leftUnitorInv (cutWithN f (lmap leftUnitor g))@
--
-- A negative cut followed by a positive cut must associate along a chain.
-- The other mixed order and interchange of independent cuts are unrestricted.
type NegativeCut :: forall {c} {v}. (c +-> v) -> Constraint
class (NegativeBind p, Monoidal v, Monoidal c) => NegativeCut (p :: c +-> v) where
  cutWithN
    :: forall b x y z w
     . (Ob b, Ob x, Ob y, Ob z, Ob w)
    => p x (b ** y) -> p (z ** (p % b)) w -> p (z ** x) (w ** y)

-- | Carry an input on the left through a positive cut.
actFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b. (PositiveCut p, Ob z) => Induced p a b -> Induced p (z ** a) (z ** b)
actFromCutP (Induced f@Objs) =
  withOb2 @v @z @b $
    withObCorep @p @(z ** b) $
      Induced @(z ** b) (rmap rightUnitor (cutWithP @p @b @a @Unit @z @(p %% (z ** b)) (rmap rightUnitorInv f) corepUniv))

-- | Carry an input on the right by exchanging it before and after the cut.
rightFromCutP
  :: forall {c} {v} (p :: c +-> v) z a b
   . (SymMonoidal v, PositiveCut p, Ob z) => Induced p a b -> Induced p (a ** z) (b ** z)
rightFromCutP f = dimap (swap @v @a @z) (swap @v @z @b) (actFromCutP @p @z f) \\ f

-- | Carry an output on the right through a negative cut.
rightFromCutN
  :: forall {c} {v} (p :: c +-> v) y a b. (NegativeCut p, Ob y) => Coinduced p a b -> Coinduced p (a ** y) (b ** y)
rightFromCutN (Coinduced g@Objs) =
  withOb2 @c @a @y $
    withObRep @p @(a ** y) $
      Coinduced @(a ** y) (lmap leftUnitorInv (cutWithN @p @a @(p % (a ** y)) @y @Unit @b repUniv (lmap leftUnitor g)))

-- | Carry an output on the left by exchanging it before and after the cut.
actFromCutN
  :: forall {c} {v} (p :: c +-> v) y a b
   . (SymMonoidal c, NegativeCut p, Ob y) => Coinduced p a b -> Coinduced p (y ** a) (y ** b)
actFromCutN f = dimap (swap @c @y @a) (swap @c @b @y) (rightFromCutN @p @y f) \\ f

-- | Move the captured input of the consumer to its outputs. Coindex
-- the result to replace the focused output, then restore the input.
cutPViaChirality
  :: forall {c} {v} (p :: c +-> v) a x y z w
   . (Chirality p, Corepresentable p, SymMonoidal v, Ob a, Ob x, Ob y, Ob z, Ob w)
  => p x ((p %% a) ** y) -> p (z ** a) w -> p (z ** x) (w ** y)
cutPViaChirality f g =
  withOb2 @c @w @y $
    withObCorep @(Negation p) @z $
      let h = coindex (move @p @a @z @w (lmap (swap @v @a @z) g))
          k = rmap (associator @c @(UN OP (Negation p %% z)) @w @y . first @y h) f
      in lmap (swap @v @z @x) (restore @p @x @z @(w ** y) k)

-- | Move the residual output of the producer to its inputs. Index
-- the result to replace the focused input, then restore the output.
cutNViaChirality
  :: forall {c} {v} (p :: c +-> v) b x y z w
   . (Chirality p, Representable p, SymMonoidal c, Ob b, Ob x, Ob y, Ob z, Ob w)
  => p x (b ** y) -> p (z ** (p % b)) w -> p (z ** x) (w ** y)
cutNViaChirality f g =
  withOb2 @v @z @x $
    withObRep @(Negation p) @(OP y) $
      let h = index (moveOutput @p @x @y @b (rmap (swap @c @b @y) f))
          k = lmap (second @z h . associator @v @z @x @(Negation p % OP y)) g
      in rmap (swap @c @y @w) (restoreOutput @p @(z ** x) @y @w k)

instance (Monoidal k) => PositiveCut (Id :: CAT k) where
  cutWithP @a @_ @y @z (Id f) (Id g) = Id (first @y g . associatorInv @k @z @a @y . second @z f)

instance (Monoidal k) => NegativeCut (Id :: CAT k) where
  cutWithN @a @x @y @z = cutWithP @Id @a @x @y @z

instance PositiveCut (->) where
  cutWithP f g (z, x) = let (a, y) = f x in (g (z, a), y)

instance NegativeCut (->) where
  cutWithN = cutWithP

-- | In Hask we can supply the captured input pointwise, then carry
-- the residual output through the resulting computation morphism.
instance
  (Monoidal c, Corepresentable (Rep f), Representable (Rep f))
  => PositiveCut (Rep f :: c +-> Type)
  where
  cutWithP @_ @_ @y @_ @w f g = withOb2 @c @w @y $
    tabulate \(z, x) -> index (rmap (first @y (coindex (lmap (z,) g))) f) x

-- | Pass the updated state along with the focused result.
instance PositiveCut (Costar ((,) s)) where
  cutWithP (Costar f) (Costar g) = Costar \(s, (z, x)) ->
    let ((s', a), y) = f (s, x)
    in (g (s', (z, a)), y)

-- | The consumer chooses the state at which to observe the focused result.
-- The residual output is observed at the incoming state.
instance NegativeCut (Costar ((,) s)) where
  cutWithN (Costar f) (Costar g) = Costar \(s, (z, x)) ->
    let (_, y) = f (s, x)
        b s' = fst (f (s', x))
    in (g (s, (z, b)), y)

-- These models derive both cuts from port movement.
instance (Dialogue k) => PositiveCut (Pole @k) where
  cutWithP @a @x @y @z @w = cutPViaChirality @_ @a @x @y @z @w
instance (Dialogue k) => NegativeCut (Pole @k) where
  cutWithN @b @x @y @z @w = cutNViaChirality @_ @b @x @y @z @w

instance (LeftClosed k, SymMonoidal k, Representable p, Ob r) => PositiveCut (PairingP (p :: j +-> k) r) where
  cutWithP @a @x @y @z @w = cutPViaChirality @_ @a @x @y @z @w
instance (RightClosed k, SymMonoidal k, Representable p, Ob r) => NegativeCut (PairingP (p :: j +-> k) r) where
  cutWithN @b @x @y @z @w = cutNViaChirality @_ @b @x @y @z @w

-- Once a focus is chosen both cuts have the same residual ports.
newtype CutAt (p :: c +-> v) (a :: v) (b :: c)
  = CutAt
      ( forall x y z w
         . (Ob x, Ob y, Ob z, Ob w)
        => p x (b ** y) -> p (z ** a) w -> p (z ** x) (w ** y)
      )

-- The tensor need not determine either factor.
atP :: forall p a. (PositiveCut p, Ob a) => CutAt p a (p %% a)
atP = CutAt \ @x @y @z @w f g ->
  cutWithP @p @a @x @y @z @w f g

atN :: forall p b. (NegativeCut p, Ob b) => CutAt p (p % b) b
atN = CutAt \ @x @y @z @w f g ->
  cutWithN @p @b @x @y @z @w f g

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

instance ProLaws PositiveCut where
  proLaws =
    [ ProLaw "left identity" \ @p @z @w @a _ _ mc ->
        withObCorep @p @a $ withOb2 @_ @z @a $ do
          g <- positive @p @(z ** a) @w mc "g"
          case atP @p @a of
            CutAt cut -> g =:= rmap rightUnitor (cut @a @Unit @z @w (rmap rightUnitorInv (corepUniv @p @a)) g)
    , ProLaw "right identity" \ @p @x @y @a _ _ mc ->
        withObCorep @p @a $ withOb2 @_ @(p %% a) @y $ do
          f <- positive @p @x @((p %% a) ** y) mc "f"
          case atP @p @a of
            CutAt cut -> f =:= lmap leftUnitorInv (cut @x @y @Unit @(p %% a) f (lmap leftUnitor (corepUniv @p @a)))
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
    , ProLaw "bind agrees with cut" \ @p @x @w @a @_ @z _ _ mc ->
        withObCorep @p @a $ withOb2 @_ @z @a $ do
          f <- positive @p @x @(p %% a) mc "f"
          g <- positive @p @(z ** a) @w mc "g"
          let cut = cutWithP @p @a @x @Unit @z @w (rmap rightUnitorInv f) g
          bindP @p @a @z f g =:= rmap rightUnitor cut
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

instance ProLaws NegativeCut where
  proLaws =
    [ ProLaw "left identity" \ @p @z @w @_ @b _ mv _ ->
        withObRep @p @b $ withOb2 @_ @z @(p % b) $ do
          g <- negative @p @(z ** (p % b)) @w mv "g"
          case atN @p @b of
            CutAt cut ->
              g =:= rmap rightUnitor (cut @(p % b) @Unit @z @w (rmap rightUnitorInv (repUniv @p @b)) g)
    , ProLaw "right identity" \ @p @x @y @_ @b _ mv _ ->
        withObRep @p @b $ withOb2 @_ @b @y $ do
          f <- negative @p @x @(b ** y) mv "f"
          case atN @p @b of
            CutAt cut -> f =:= lmap leftUnitorInv (cut @x @y @Unit @b f (lmap leftUnitor (repUniv @p @b)))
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
    , ProLaw "bind agrees with cut" \ @p @x @w @_ @b @_ @y _ mv _ ->
        withObRep @p @b $ withOb2 @_ @b @y $ do
          f <- negative @p @x @(b ** y) mv "f"
          g <- negative @p @(p % b) @w mv "g"
          let cut = cutWithN @p @b @x @y @Unit @w f (lmap leftUnitor g)
          bindN @p @b @y f g =:= lmap leftUnitorInv cut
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
