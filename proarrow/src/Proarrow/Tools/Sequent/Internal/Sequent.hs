{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE TypeData #-}

-- | Internal module of "Proarrow.Tools.Sequent": sequents, composition and cuts. It
-- exports everything, also what the public module keeps hidden.
module Proarrow.Tools.Sequent.Internal.Sequent
  ( Judgement (Judged, Sequent, unSequent)
  , Arrow
  , pattern Value
  , pattern Command
  , pattern Stack
  , IsArrow (..)
  , mapJudgement
  , zipJudgement
  , compose
  , Interface (..)
  , Single
  , FreePorts
  , IsClosed
  , Morphism
  , closed
  , ObjectOf
  , reindexTerm
  , Sequent
  , opSequent
  , Expr
  , Coexpr
  , Out
  , In
  , Wiring
  , plug
  , cutPositive
  , cutNegative
  , connect
  , var
  , covar
  ) where

import Data.Kind (Type)
import GHC.TypeNats (Nat)
import Proarrow.Category.Monoidal (Monoidal, Premonoidal (..))
import Proarrow.Category.Monoidal.Cut (NegativeCut (..), PositiveCut (..))
import Proarrow.Core (CategoryOf (..), Profunctor (..), lmap, rmap)
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Representable (Representable (..))
import Prelude (($), type (~))

import Proarrow.Tools.Sequent.Internal.Context
import Proarrow.Tools.Sequent.Internal.Syntax

-- | Open ports have names. A focus sits outside that context, on the
-- right of the inputs or the left of the outputs.
type data Interface p s = Focused (Form p s) (Ports p s) | Open (Ports p s)

type Single a = Focused a '[]

-- | The named ports of an interface, excluding its focus.
type FreePorts :: Interface p s -> Ports p s
type family FreePorts x where
  FreePorts (Open g) = g
  FreePorts (Focused a g) = g

-- | An interface with no named ports. It may still have a focus.
type IsClosed x = FreePorts x ~ '[]

type ObjectOf :: forall {v} {c} {p :: Model c v} {s}. Interface p s -> Base s
type family ObjectOf x where
  ObjectOf (Single a) = Interp a
  ObjectOf (Open g) = Env g
  ObjectOf (Focused (a :: Form p P) (x ': xs)) = Env (x ': xs) ** V a
  ObjectOf (Focused (b :: Form p N) (x ': xs)) = C b ** Env (x ': xs)

-- | The nominal scope @sc@ belongs to a single runner. Its role prevents
-- changing the scope with 'Data.Coerce.coerce', even though the arrow
-- carries no scope information at runtime.
-- The depth supplies the next free id for either polarity.
-- Start above all free ports. Only a binder advances the depth.
-- Quantify the polarity just before the outputs. Otherwise the two
-- context arguments can have the same kind and GHC considers a term
-- a possible match for a polymorphic constant @Unit ~> b@ in ToExpr.
type Judgement
  :: forall {c} {v}
   . forall (p :: Model c v) -> forall {i}. Type -> Nat -> Interface p i -> forall {s}. Interface p s -> Type

type role Judgement nominal nominal nominal nominal nominal
newtype Judgement p sc depth (g :: Interface p i) (delta :: Interface p s)
  = Judged (Arrow p i s (ObjectOf g) (ObjectOf delta))

pattern Sequent
  :: forall {sc} p i s (g :: Interface p i) (delta :: Interface p s) depth
   . (IsArrow (Arrow p i s))
  => Native (Arrow p i s) (ObjectOf g) (ObjectOf delta) -> Judgement p sc depth (g :: Interface p i) (delta :: Interface p s)
pattern Sequent{unSequent} <- Judged (lower -> unSequent)
  where
    Sequent f = Judged (inject f)
{-# COMPLETE Sequent #-}

-- | Transform the arrow without changing its polarities.
mapJudgement
  :: forall {sc} p i s (g :: Interface p i) (d :: Interface p s) (h :: Interface p i) (e :: Interface p s) depth depth'
   . (Arrow p i s (ObjectOf g) (ObjectOf d) -> Arrow p i s (ObjectOf h) (ObjectOf e))
  -> Judgement p sc depth (g :: Interface p i) (d :: Interface p s)
  -> Judgement p sc depth' (h :: Interface p i) (e :: Interface p s)
mapJudgement f (Judged x) = Judged (f x)

zipJudgement
  :: forall
    {sc}
    p
    i
    s
    (g :: Interface p i)
    (d :: Interface p s)
    (h :: Interface p i)
    (e :: Interface p s)
    (x :: Interface p i)
    (y :: Interface p s)
    depth
   . ( Arrow p i s (ObjectOf g) (ObjectOf d)
       -> Arrow p i s (ObjectOf h) (ObjectOf e)
       -> Arrow p i s (ObjectOf x) (ObjectOf y)
     )
  -> Judgement p sc depth (g :: Interface p i) (d :: Interface p s)
  -> Judgement p sc depth (h :: Interface p i) (e :: Interface p s)
  -> Judgement p sc depth (x :: Interface p i) (y :: Interface p s)
zipJudgement f (Judged x) (Judged y) = Judged (f x y)

-- | Change the indices of a judgement while preserving the exact stored
-- arrow type. The caller is responsible for port names and freshness.
reindexTerm
  :: (ObjectOf g ~ ObjectOf h, ObjectOf d ~ ObjectOf e)
  => Judgement p sc depth (g :: Interface p i) (d :: Interface p s)
  -> Judgement p sc depth' (h :: Interface p i) (e :: Interface p s)
reindexTerm (Judged f) = Judged f

-- | Reuse a judgement with no free ports at any scope and depth.
-- The body starts at depth zero in a fresh scope.
closed
  :: forall {p} {i} {s} {sc} {depth} {g :: Interface p i} {h :: Interface p s}
   . (IsClosed g, IsClosed h)
  => (forall r. Judgement p r 0 g h) -> Judgement p sc depth g h
closed body = reindexTerm body

-- | A judgement with two open interfaces and no focus.
type Sequent :: forall p -> Type -> Nat -> forall {i} {o}. Ports p i -> Ports p o -> Type
type Sequent p sc d g e = Judgement p sc d (Open g) (Open e)

-- | Exchange the inputs and outputs of a command. Mirrored ports keep
-- their ids and rotate their formulas with @OpSyn (ToOp a)@.
{-# INLINE opSequent #-}
opSequent
  :: forall {sc} {c} {v} {p :: Model c v} {g :: Context p} {d :: CoContext p} {depth}
   . (KnownCtx g, KnownCtx d)
  => Sequent p sc depth g d -> Sequent (OpModel p) sc depth (Mirrored d) (Mirrored g)
opSequent (Judged (Command h)) = withMirror @p @g (withMirror @p @d (Sequent (rotate h)))

-- | An expression has value inputs and one focused output.
-- A positive output gives a value and a negative output gives a computation.
type Expr :: forall {v} {c} (p :: Model c v) {s}. Type -> Nat -> Context p -> Form p s -> Type
type Expr @p sc d g a = Judgement p sc d (Open g) (Single a)

-- | A coexpression has one focused input and computation
-- outputs. A positive input gives a command and a negative input gives a stack.
type Coexpr :: forall {v} {c} (p :: Model c v) {s}. Type -> Nat -> CoContext p -> Form p s -> Type
type Coexpr @p sc d delta a = Judgement p sc d (Single a) (Open delta)

-- | A morphism has one focused input and one focused output. Use 'plug'
-- to supply its input or connect its output to another judgement.
type Morphism :: forall {v} {c} (p :: Model c v) {i} {s}. Type -> Nat -> Form p i -> Form p s -> Type
type Morphism @p sc d a b = Judgement p sc d (Single a) (Single b)

-- | A command with a focused output to the left of the named outputs.
type Out p sc depth g d b = Judgement p sc depth (Open (g :: Context p)) (Focused (b :: Form p N) d)

-- | A command with a focused input to the right of the named inputs.
type In p sc depth h e a = Judgement p sc depth (Focused (a :: Form p P) h) (Open (e :: CoContext p))

type Wiring p (g :: Context p) (d :: CoContext p) h e = (Merge @p h g, Unmerge @p e d)

-- | Compose at a common interface, including a single shared focus.
{-# INLINE plug #-}
plug
  :: forall {sc} {p} {i} {j} {o} {depth} {g :: Interface p i} {x :: Interface p j} {d :: Interface p o}
   . (Profunctor p) => Judgement p sc depth g x -> Judgement p sc depth x d -> Judgement p sc depth g d
plug (Judged f) (Judged k) = Judged (compose f k)

{-# INLINE cutPositive #-}
cutPositive
  :: forall {sc} {v} {c} (p :: Model c v) depth g d h e a
   . (PositiveCut p, Wiring p g d h e, KnownObj a)
  => Out p sc depth g d (Up a) -> In p sc depth h e a -> Sequent p sc depth (Union h g) (Union e d)
cutPositive =
  withSynOb @p @a
    ( connect @p @g @d @h @e @a @(Up a)
        (cutWithP @p @(V a) @(Env g) @(Env d) @(Env h) @(Env e))
    )

{-# INLINE cutNegative #-}
cutNegative
  :: forall {sc} {v} {c} (p :: Model c v) depth g d h e b
   . (NegativeCut p, Wiring p g d h e, KnownObj b)
  => Out p sc depth g d b -> In p sc depth h e (Dn b) -> Sequent p sc depth (Union h g) (Union e d)
cutNegative =
  withSynOb @p @b
    ( connect @p @g @d @h @e @(Dn b) @b
        (cutWithN @p @(C b) @(Env g) @(Env d) @(Env h) @(Env e))
    )

{-# INLINE connect #-}
connect
  :: forall {sc} {v} {c} (p :: Model c v) (g :: Context p) (d :: CoContext p) h e a b depth
   . (Wiring p g d h e, Profunctor p, Monoidal v, Monoidal c)
  => ( (Ob (Env g), Ob (Env h), Ob (Env d), Ob (Env e))
       => p (Env g) (C b ** Env d)
       -> p (Env h ** V a) (Env e)
       -> p (Env h ** Env g) (Env e ** Env d)
     )
  -> Out p sc depth g d b
  -> In p sc depth h e a
  -> Sequent p sc depth (Union h g) (Union e d)
connect cutHere (Judged (Command f)) (Judged (Command k)) =
  withCtxOb @p @g $
    withCtxOb @p @h $
      withCtxOb @p @d $
        withCtxOb @p @e $
          Sequent
            ( dimap
                (merge @p @h @g)
                (unmerge @p @e @d)
                (cutHere (ctxCase @p @d (rmap rightUnitorInv f \\ f) f) (ctxCase @p @h (lmap leftUnitor k \\ k) k))
            )

-- | The positive identity. Return the input at the focus.
{-# INLINE var #-}
var
  :: forall {sc} n {v} {c} {p :: Model c v} {depth} (a :: Form p P)
   . (Corepresentable p, Ob (V a)) => Expr @p sc depth (Local n a) (Up a)
var = Sequent (corepUniv @p @(V a))

-- | The negative identity. Resume the suspended input at the focus.
{-# INLINE covar #-}
covar
  :: forall {sc} n {v} {c} {p :: Model c v} {depth} (b :: Form p N)
   . (Representable p, Ob (C b)) => Coexpr @p sc depth (Local n b) (Dn b)
covar = Sequent (repUniv @p @(C b))
