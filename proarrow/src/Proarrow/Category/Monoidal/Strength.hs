{-# LANGUAGE AllowAmbiguousTypes #-}

-- | Profunctor strength for a monoidal action: @'Strong' t p@ lets @p@ absorb the action of @t@
-- via 'act', with 'MonStrong' the self-action (tensor) case; 'Costrong' is the dual, and the
-- two tensor actions give 'LeftTraced' and 'RightTraced' on hom-profunctors.
module Proarrow.Category.Monoidal.Strength where

import Data.Kind (Constraint, Type)
import Prelude qualified as P

import Type.Reflection (SomeTypeRep (..), typeRep)

import Proarrow.Category.Instance.Free
  ( Elems
  , FREE
  , Free (..)
  , FreeChild (..)
  , HasStructure (..)
  , Lower
  , WithShow
  , checkFree
  , freeObjectPair
  , withLowerOb
  )
import Proarrow.Category.Instance.Opposite (OPPOSITE (OP), Op (..))
import Proarrow.Category.Instance.Prof (Prof (..))
import Proarrow.Category.Monoidal
  ( Monoidal
  , MonoidalProfunctor (..)
  , Premonoidal (..)
  , SymMonoidal (..)
  , Tensor
  , type (**!)
  )
import Proarrow.Category.Monoidal.Action (Act, CoprodAction, MonoidalAction, ProdAction, actHom)
import Proarrow.Category.Monoidal.Rev (REV (..), Rev (..), RightTensor)
import Proarrow.Colimit.BinaryCoproduct (COPROD (..), HasBinaryCoproducts (..), swapCoprod)
import Proarrow.Core (CAT, CategoryOf (..), Hom, Kind, Profunctor (..), Promonad (..), obj, ($), type (+->))
import Proarrow.Object (SomeOf (..))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..), corepUniv)
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Coproduct ((:+:) (..))
import Proarrow.Profunctor.Instance.Identity (Id (..))
import Proarrow.Profunctor.Instance.Product ((:*:) (..))
import Proarrow.Profunctor.Representable (Representable (..), repUniv)
import Proarrow.Tools.Laws (Law (..), Laws (..), ProLaw (..), ProLaws (..), (=:=), (===))

-- | Profunctorial strength for a monoidal action.
-- Gives functorial strength for representable profunctors,
-- and functorial costrength for corepresentable profunctors.
type Strong :: forall {m} {k}. (m, k) +-> k -> k +-> k -> Constraint
class (MonoidalAction t, Profunctor p) => Strong t p where
  act :: (Ob a) => p x y -> p (Act t a x) (Act t a y)

instance (Strong t p, Strong t q) => Strong t (p :*: q) where
  act @a (p :*: q) = act @t @_ @a p :*: act @t @_ @a q

instance (Strong t p, Strong t q) => Strong t (p :+: q) where
  act @a (InjL p) = InjL (act @t @_ @a p)
  act @a (InjR q) = InjR (act @t @_ @a q)

instance (MonoidalAction t) => Strong t (Id :: CAT k) where
  act @a (Id g) = Id (actHom @t (obj @a) g)

instance (Strong t p, Strong t q) => Strong t (p :.: q) where
  act @x (p :.: q) = act @t @_ @x p :.: act @t @_ @x q

instance (CategoryOf j, CategoryOf k) => Strong ProdAction (Prof :: CAT (j +-> k)) where
  act (Prof n) = Prof \(p :*: q) -> p :*: n q

-- | The laws of strength for the tensor acting on its own category: acting by the 'Unit' does
-- nothing and acting by a tensor is acting twice, up to the unitor and the associator, and 'act' is
-- natural in the element and dinatural in the acting object.
instance ProLaws (Strong Tensor) where
  proLaws =
    [ ProLaw "act unit" \ @p @a @b p _ _ -> p =:= dimap (leftUnitorInv @_ @a) (leftUnitor @_ @b) (act @Tensor @p @Unit p)
    , ProLaw "act tensor" \ @p @a @b @c @d p _ _ ->
        withOb2 @_ @c @d $
          act @Tensor @p @(c ** d) p
            =:= dimap (associator @_ @c @d @a) (associatorInv @_ @c @d @b) (act @Tensor @p @c (act @Tensor @p @d p))
    , ProLaw "act naturality" \ @p @a @b @c @d @e p morK morJ -> do
        g <- morK @c @a "g"
        h <- morJ @b @d "h"
        act @Tensor @p @e (dimap g h p) =:= dimap (obj @e ** g) (obj @e ** h) (act @Tensor @p @e p)
    , ProLaw "act dinaturality" \ @p @a @b @c @_ @e p morK _ -> do
        g <- morK @e @c "g"
        lmap (g ** obj @a) (act @Tensor @p @c p) =:= rmap (g ** obj @b) (act @Tensor @p @e p)
    ]

type MonStrong (p :: k +-> k) = (Strong Tensor p, SymMonoidal k)

-- | A promonad with compatible left and right strengths. Carrying
-- a fixed object preserves identity and composition in the Kleisli
-- category. Dinaturality of 'act' then makes lifted base maps central.
-- 'preone' must be the identity at the unit.
-- 'premon' must run the left arrow first, as in its default definition.
-- Independent effects need not commute.
type Freyd :: forall {k}. CAT k -> Constraint
class (Monoidal k, Promonad p, Strong Tensor p, Strong RightTensor p) => Freyd (p :: CAT k) where
  preone :: p Unit Unit
  preone = id

  premon :: forall a b c d. p a b -> p c d -> p (a ** c) (b ** d)
  premon f g = second' @b g . first' @c f \\ f \\ g

instance Strong Tensor (->) where
  act @x f = obj @x ** f

instance Strong RightTensor (->) where
  act @(R x) f = f ** obj @x

instance Freyd (->)

instance (Monoidal k) => Freyd (Id :: CAT k)

-- Reversing composition and tensor together preserves effect order.
instance (Freyd p) => Strong Tensor (Rev (Op p)) where
  act @(R (OP x)) (Rev (Op f)) = Rev (Op (first' @x f))
instance (Freyd p) => Strong RightTensor (Rev (Op p)) where
  act @(R (R (OP x))) (Rev (Op f)) = Rev (Op (second' @x f))
instance (Freyd p) => Freyd (Rev (Op p)) where
  preone = Rev (Op preone)
  premon (Rev (Op f)) (Rev (Op g)) = Rev (Op (premon g f))

instance ProLaws Freyd where
  proLaws =
    [ ProLaw "act preserves identity" \ @p @a @_ @x _ _ _ ->
        withOb2 @_ @x @a P.$ act @Tensor @p @x (id @p @a) =:= id
    , ProLaw3 "act preserves composition" \ @p @_ @b @c @_ @x f g _ mor _ -> do
        h <- mor @b @c "h"
        let q = lmap h g
        act @Tensor @p @x (q . f) =:= (act @Tensor @p @x q . act @Tensor @p @x f)
    , ProLaw "right action unit" \ @_ @a @b p _ _ ->
        p =:= dimap (rightUnitorInv @_ @a) (rightUnitor @_ @b) (first' @Unit p)
    , ProLaw "right action tensor" \ @_ @a @b @x @y p _ _ ->
        withOb2 @_ @x @y P.$
          first' @(x ** y) p
            =:= dimap (associatorInv @_ @a @x @y) (associator @_ @b @x @y) (first' @y (first' @x p))
    , ProLaw "right action naturality" \ @_ @a @b @c @d @x p morK morJ -> do
        g <- morK @c @a "g"
        h <- morJ @b @d "h"
        first' @x (dimap g h p) =:= dimap (g ** obj @x) (h ** obj @x) (first' @x p)
    , ProLaw "right action dinaturality" \ @_ @a @b @c @_ @e p morK _ -> do
        g <- morK @e @c "g"
        lmap (obj @a ** g) (first' @c p) =:= rmap (obj @b ** g) (first' @e p)
    , ProLaw "right action preserves identity" \ @p @a @_ @x _ _ _ ->
        withOb2 @_ @a @x P.$ first' @x (id @p @a) =:= id
    , ProLaw3 "right action preserves composition" \ @_ @_ @b @c @_ @x f g _ mor _ -> do
        h <- mor @b @c "h"
        let q = lmap h g
        first' @x (q . f) =:= (first' @x q . first' @x f)
    , ProLaw "left and right actions commute" \ @_ @a @b @x @y f _ _ ->
        first' @y (second' @x f)
          =:= dimap (associator @_ @x @a @y) (associatorInv @_ @x @b @y) (second' @x (first' @y f))
    , ProLaw "preone is identity" \ @p _ _ _ -> preone @p =:= id @p @Unit
    , ProLaw3 "premon runs left to right" \ @_ @_ @b @c f g _ _ _ ->
        premon f g =:= (second' @b g . first' @c f)
    ]

-- | If a strong profunctor is representable, we get the usual strength for the representing functor.
strength
  :: forall {m} t p a b. (Representable p, Strong t p, Ob (a :: m), Ob b) => Act t a (p % b) ~> p % Act t a b
strength = index (act @t @p @a (repUniv @p @b))

-- | If a strong profunctor is corepresentable, we get the usual costrength for the representing functor.
costrength
  :: forall {m} t p a b. (Corepresentable p, Strong t p, Ob (a :: m), Ob b) => p %% Act t a b ~> Act t a (p %% b)
costrength = coindex (act @t @p @a (corepUniv @p @b))

-- | Derive the right action from the left one in a symmetric category.
-- An instance can use @act \@(R x) = firstViaSwap \@x@.
firstViaSwap
  :: forall {k} {p :: k +-> k} c a b. (MonStrong p, Ob c) => p a b -> p (a ** c) (b ** c)
firstViaSwap p = dimap (swap @k @a @c) (swap @k @c @b) (second' @c p) \\ p

-- | Derive the left action from the right one in a symmetric category.
-- An instance can use @act \@x = secondViaSwap \@x@.
secondViaSwap
  :: forall {k} {p :: k +-> k} x a b. (SymMonoidal k, Strong RightTensor p, Ob x) => p a b -> p (x ** a) (x ** b)
secondViaSwap f = dimap (swap @k @x @a) (swap @k @b @x) (first' @x f) \\ f

first'
  :: forall {k} {p :: k +-> k} c a b. (Strong RightTensor p, Ob c) => p a b -> p (a ** c) (b ** c)
first' = act @RightTensor @p @(R c)

second'
  :: forall {k} {p :: k +-> k} c a b. (Strong Tensor p, Ob c) => p a b -> p (c ** a) (c ** b)
second' p = act @Tensor @p @c p

left'
  :: forall {k} (p :: k +-> k) c a b. (Strong CoprodAction p, HasBinaryCoproducts k, Ob c) => p a b -> p (a || c) (b || c)
left' p = dimap (swapCoprod @a @c) (swapCoprod @c @b) (right' @_ @c p) \\ p

right' :: forall {k} (p :: k +-> k) c a b. (Strong CoprodAction p, Ob c) => p a b -> p (c || a) (c || b)
right' p = act @CoprodAction @p @(COPR c) p

strongId :: forall {k} {p :: k +-> k} a. (MonStrong p, MonoidalProfunctor p, Ob a) => p a a
strongId = dimap rightUnitorInv rightUnitor (second' @a one)

-- | A monoidal promonad is automatically strong.
monActDefault :: forall {p} a x y. (MonoidalProfunctor p, Promonad p, Ob a) => p x y -> p (a ** x) (a ** y)
monActDefault p = id @p @a ** p

type Costrong :: forall {m} {k}. (m, k) +-> k -> k +-> k -> Constraint
class (MonoidalAction t, Profunctor p) => Costrong t p where
  coact :: forall a x y. (Ob a, Ob x, Ob y) => p (Act t a x) (Act t a y) -> p x y

instance Costrong Tensor (->) where
  coact f x = let (u, y) = f (u, x) in y

instance Costrong RightTensor (->) where
  coact @(R u) = trace @(->) @u

instance (MonoidalAction t, Costrong t (Hom k)) => Costrong t (Id :: CAT k) where
  coact @a (Id g) = Id (coact @t @(Hom k) @a g)

-- | The laws of costrength for the tensor acting on its own category: 'coact' is natural in the
-- element and dinatural in the acting object (sliding), and coacting by the 'Unit' or by a tensor
-- is doing nothing or coacting twice (vanishing). An element with tensored endpoints is made from
-- the drawn element @p@ with arbitrary arrows into and out of it.
instance ProLaws (Costrong Tensor) where
  proLaws =
    [ ProLaw "coact unit" \ @p @a @b p _ _ ->
        withOb2 @_ @Unit @a $
          withOb2 @_ @Unit @b $
            p =:= coact @Tensor @p @Unit (dimap (leftUnitor @_ @a) (leftUnitorInv @_ @b) p)
    , ProLaw "coact tensor" \ @p @a @b @c @d @e @f p morK _ ->
        withOb2 @_ @c @e $
          withOb2 @_ @(c ** e) @d $
            withOb2 @_ @(c ** e) @f $
              withOb2 @_ @e @d $
                withOb2 @_ @e @f $
                  withOb2 @_ @c @(e ** d) $ withOb2 @_ @c @(e ** f) do
                    g <- morK @((c ** e) ** d) @a "g"
                    h <- morK @b @((c ** e) ** f) "h"
                    let q = dimap g h p
                    coact @Tensor @p @(c ** e) q
                      =:= coact @Tensor @p @e @d @f (coact @Tensor @p @c (dimap (associatorInv @_ @c @e @d) (associator @_ @c @e @f) q))
    , ProLaw "coact naturality" \ @p @a @b @c @d @e @f p morK _ ->
        withOb2 @_ @c @d $ withOb2 @_ @c @f $ withOb2 @_ @c @e do
          g <- morK @(c ** d) @a "g"
          h <- morK @b @(c ** f) "h"
          g' <- morK @e @d "g'"
          h' <- morK @f @e "h'"
          let q = dimap g h p
          coact @Tensor @p @c (dimap (obj @c ** g') (obj @c ** h') q) =:= dimap g' h' (coact @Tensor @p @c q)
    , ProLaw "coact sliding" \ @p @a @b @c @d @e @f p morK _ ->
        withOb2 @_ @c @d $ withOb2 @_ @c @f $ withOb2 @_ @e @d $ withOb2 @_ @e @f do
          g <- morK @(c ** d) @a "g"
          h <- morK @b @(e ** f) "h"
          k <- morK @e @c "k"
          let q = dimap g h p
          coact @Tensor @p @e @d @f (lmap (k ** obj @d) q) =:= coact @Tensor @p @c @d @f (rmap (k ** obj @f) q)
    ]

-- | Feed back the right wire using left costrength and symmetry.
-- The costrength counterpart of 'firstViaSwap'. A 'RightTensor' instance
-- can use @coact \@(R u) = trace \@p \@u@.
trace
  :: forall {k} (p :: k +-> k) u x y
   . (Costrong Tensor p, Ob x, Ob y, Ob u, SymMonoidal k) => p (x ** u) (y ** u) -> p x y
trace p = coact @Tensor @p @u @x @y (dimap (swap @k @u @x) (swap @k @y @u) p) \\ p

-- | Feed back the left wire using right costrength and symmetry.
traceL
  :: forall {k} (p :: k +-> k) u x y
   . (Costrong RightTensor p, Ob x, Ob y, Ob u, SymMonoidal k) => p (u ** x) (u ** y) -> p x y
traceL p = coact @RightTensor @p @(R u) @x @y (dimap (swap @k @x @u) (swap @k @u @y) p) \\ p

-- | Trace the leftmost wire. Tensoring on the right commutes with this trace.
class (Monoidal k, Costrong Tensor (Hom k)) => LeftTraced k

instance (Monoidal k, Costrong Tensor (Hom k)) => LeftTraced k

-- | Trace the rightmost wire. Tensoring on the left commutes with this trace.
class (Monoidal k, Costrong RightTensor (Hom k)) => RightTraced k

instance (Monoidal k, Costrong RightTensor (Hom k)) => RightTraced k

-- | Both traces agree under symmetry and tracing a swap gives the identity.
-- An instance asserts these additional laws.
class (SymMonoidal k, LeftTraced k, RightTraced k) => TracedMonoidal k

instance TracedMonoidal Type

leftTrace :: forall {k} (p :: CAT k) u x y. (Costrong Tensor p, Ob u, Ob x, Ob y) => p (u ** x) (u ** y) -> p x y
leftTrace = coact @Tensor @p @u @x @y

rightTrace :: forall {k} (p :: CAT k) u x y. (Costrong RightTensor p, Ob u, Ob x, Ob y) => p (x ** u) (y ** u) -> p x y
rightTrace = coact @RightTensor @p @(R u) @x @y

type LeftTracedStructures = '[Monoidal, LeftTraced]
type RightTracedStructures = '[Monoidal, RightTraced]
type TracedStructures :: [Kind -> Constraint]
type TracedStructures = '[Monoidal, SymMonoidal, LeftTraced, RightTraced, TracedMonoidal]

instance (TracedStructures `Elems` cs) => TracedMonoidal (FREE cs p)
instance (TracedStructures `Elems` cs) => HasStructure cs (p :: CAT k) TracedMonoidal where
  data Struct TracedMonoidal a b
  sameStructure x = case x of {}
  foldStructure _ x = case x of {}

instance P.Show (Struct TracedMonoidal a b) where
  showsPrec _ x = case x of {}

instance (LeftTracedStructures `Elems` cs) => HasStructure cs (p :: CAT k) LeftTraced where
  data Struct LeftTraced a b where
    CoactTensor :: forall u a b. (Ob u, Ob a, Ob b) => (u **! a) ~> (u **! b) -> Struct LeftTraced a b
  sameStructure CoactTensor{} CoactTensor{} = P.True
  rebuildStructure @x @y (CoactTensor _) resolve [FreeChild @input body] = do
    (Some @u, _) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @input))
    body' <- checkFree @(u **! x) @(u **! y) body
    P.pure (coact @Tensor @Free @u body')
  rebuildStructure _ _ _ = P.Nothing
  foldStructure @f go (CoactTensor @u @a @b body) =
    withLowerOb @f @u (withLowerOb @f @a (withLowerOb @f @b (coact @Tensor @_ @(Lower f u))))
      P.<$> go body

instance (WithShow a) => P.Show (Struct LeftTraced a b) where
  showsPrec d (CoactTensor body) = P.showParen (d P.> 10) (P.showString "coact " . P.showsPrec 11 body)

instance (LeftTracedStructures `Elems` cs) => Costrong Tensor (Free :: CAT (FREE cs p)) where
  coact @u body = St (CoactTensor @u body) Nil

instance (RightTracedStructures `Elems` cs) => HasStructure cs (p :: CAT k) RightTraced where
  data Struct RightTraced a b where
    CoactRightTensor :: forall u a b. (Ob u, Ob a, Ob b) => (a **! u) ~> (b **! u) -> Struct RightTraced a b
  sameStructure CoactRightTensor{} CoactRightTensor{} = P.True
  rebuildStructure @x @y (CoactRightTensor _) resolve [FreeChild @input body] = do
    (_, Some @u) <- freeObjectPair (typeRep @(x **! x)) resolve (SomeTypeRep (typeRep @input))
    body' <- checkFree @(x **! u) @(y **! u) body
    P.pure (coact @RightTensor @Free @(R u) body')
  rebuildStructure _ _ _ = P.Nothing
  foldStructure @f go (CoactRightTensor @u @a @b body) =
    withLowerOb @f @u (withLowerOb @f @a (withLowerOb @f @b (coact @RightTensor @_ @(R (Lower f u)))))
      P.<$> go body

instance (WithShow a) => P.Show (Struct RightTraced a b) where
  showsPrec d (CoactRightTensor body) = P.showParen (d P.> 10) (P.showString "coactR " . P.showsPrec 11 body)

instance (RightTracedStructures `Elems` cs) => Costrong RightTensor (Free :: CAT (FREE cs p)) where
  coact @(R u) body = St (CoactRightTensor @u body) Nil

instance Laws LeftTracedStructures where
  laws =
    [ Law "naturality" \ @x @y @u @d @e mor -> withOb2 @_ @u @x $ withOb2 @_ @u @y $ withOb2 @_ @u @e $ withOb2 @_ @u @d do
        f <- mor @(u ** x) @(u ** y) "f"
        g <- mor @y @d "g"
        h <- mor @e @x "h"
        leftTrace @(~>) @u @e @d ((obj @u ** g) . f . (obj @u ** h)) === g . leftTrace @(~>) @u @x @y f . h
    , Law "sliding" \ @x @y @u @v mor -> withOb2 @_ @u @x $ withOb2 @_ @u @y $ withOb2 @_ @v @x $ withOb2 @_ @v @y do
        f <- mor @(v ** x) @(u ** y) "f"
        g <- mor @u @v "g"
        leftTrace @(~>) @u @x @y (f . (g ** obj @x)) === leftTrace @(~>) @v @x @y ((g ** obj @y) . f)
    , Law "vanishing (unit)" \ @x @y mor -> withOb2 @_ @Unit @x $ withOb2 @_ @Unit @y do
        f <- mor @(Unit ** x) @(Unit ** y) "f"
        leftTrace @(~>) @Unit @x @y f === leftUnitor @_ @y . f . leftUnitorInv @_ @x
    , Law "vanishing (tensor)" \ @x @y @u @v mor ->
        withOb2 @_ @u @v $
          withOb2 @_ @(u ** v) @x $
            withOb2 @_ @(u ** v) @y $
              withOb2 @_ @v @x $
                withOb2 @_ @v @y $
                  withOb2 @_ @u @(v ** x) $ withOb2 @_ @u @(v ** y) do
                    f <- mor @((u ** v) ** x) @((u ** v) ** y) "f"
                    leftTrace @(~>) @(u ** v) @x @y f
                      === leftTrace @(~>) @v @x @y
                        (leftTrace @(~>) @u @(v ** x) @(v ** y) (associator @_ @u @v @y . f . associatorInv @_ @u @v @x))
    , Law "superposing" \ @x @y @u @w mor ->
        withOb2 @_ @u @x $
          withOb2 @_ @u @y $
            withOb2 @_ @x @w $
              withOb2 @_ @y @w $
                withOb2 @_ @(u ** x) @w $ withOb2 @_ @(u ** y) @w do
                  f <- mor @(u ** x) @(u ** y) "f"
                  leftTrace @(~>) @u @(x ** w) @(y ** w) (associator @_ @u @y @w . (f ** obj @w) . associatorInv @_ @u @x @w)
                    === leftTrace @(~>) @u @x @y f ** obj @w
    ]

instance Laws RightTracedStructures where
  laws =
    [ Law "naturality" \ @x @y @u @d @e mor -> withOb2 @_ @x @u $ withOb2 @_ @y @u $ withOb2 @_ @e @u $ withOb2 @_ @d @u do
        f <- mor @(x ** u) @(y ** u) "f"
        g <- mor @y @d "g"
        h <- mor @e @x "h"
        rightTrace @(~>) @u @e @d ((g ** obj @u) . f . (h ** obj @u)) === g . rightTrace @(~>) @u @x @y f . h
    , Law "sliding" \ @x @y @u @v mor -> withOb2 @_ @x @u $ withOb2 @_ @y @u $ withOb2 @_ @x @v $ withOb2 @_ @y @v do
        f <- mor @(x ** v) @(y ** u) "f"
        g <- mor @u @v "g"
        rightTrace @(~>) @u @x @y (f . (obj @x ** g)) === rightTrace @(~>) @v @x @y ((obj @y ** g) . f)
    , Law "vanishing (unit)" \ @x @y mor -> withOb2 @_ @x @Unit $ withOb2 @_ @y @Unit do
        f <- mor @(x ** Unit) @(y ** Unit) "f"
        rightTrace @(~>) @Unit @x @y f === rightUnitor @_ @y . f . rightUnitorInv @_ @x
    , Law "vanishing (tensor)" \ @x @y @u @v mor ->
        withOb2 @_ @u @v $
          withOb2 @_ @x @(u ** v) $
            withOb2 @_ @y @(u ** v) $
              withOb2 @_ @x @u $
                withOb2 @_ @y @u $
                  withOb2 @_ @(x ** u) @v $
                    withOb2 @_ @(y ** u) @v do
                      f <- mor @(x ** (u ** v)) @(y ** (u ** v)) "f"
                      rightTrace @(~>) @(u ** v) @x @y f
                        === rightTrace @(~>) @u @x @y
                          (rightTrace @(~>) @v @(x ** u) @(y ** u) (associatorInv @_ @y @u @v . f . associator @_ @x @u @v))
    , Law "superposing" \ @x @y @u @w mor ->
        withOb2 @_ @x @u $
          withOb2 @_ @y @u $
            withOb2 @_ @w @x $
              withOb2 @_ @w @y $
                withOb2 @_ @w @(x ** u) $
                  withOb2 @_ @w @(y ** u) do
                    f <- mor @(x ** u) @(y ** u) "f"
                    rightTrace @(~>) @u @(w ** x) @(w ** y) (associatorInv @_ @w @y @u . (obj @w ** f) . associator @_ @w @x @u)
                      === obj @w ** rightTrace @(~>) @u @x @y f
    ]

instance Laws TracedStructures where
  laws =
    [Law ("left " P.++ name) (\ @a @b @c @d @e @f -> law @a @b @c @d @e @f) | Law name law <- laws @LeftTracedStructures]
      P.++ [Law ("right " P.++ name) (\ @a @b @c @d @e @f -> law @a @b @c @d @e @f) | Law name law <- laws @RightTracedStructures]
      P.++ [ Law "coherence" \ @x @y @u mor -> withOb2 @_ @x @u $ withOb2 @_ @y @u do
               f <- mor @(x ** u) @(y ** u) "f"
               trace @(~>) @u @x @y f === rightTrace @(~>) @u @x @y f
           , Law "yanking" \ @u _ -> withOb2 @_ @u @u (rightTrace @(~>) @u @u @u (swap @_ @u @u) === obj @u)
           ]
