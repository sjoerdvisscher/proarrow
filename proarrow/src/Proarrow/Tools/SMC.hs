-- | A HOAS front end for building morphisms in any symmetric monoidal category, with
-- "Proarrow.Tools.CCC" as its cartesian specialization. It grows with the structure of the target: traces,
-- duals, additives, and the polarised System L reading of inputs and outputs in a dialogue
-- category. A 'Term' is indexed by its context, the variables it uses, so a variable is the
-- identity on its own type. Terms combine by merging their contexts, which reorders wires. A
-- variable used exactly once needs nothing more. One that two terms both use is copied, which needs
-- a 'Proarrow.Monoid.CocommutativeComonoid' on its type, and one that its binder's body does not use is discarded,
-- which needs a 'Proarrow.Monoid.Comonoid'. So the types ask for copying and discarding only where a term does it.
--
-- Copying a variable copies the value it stands for. A Haskell function that uses its argument
-- twice uses the term it is given twice, so in a category where copying is not natural, a term to
-- be shared should be bound to a variable first, with a bind in @do@ notation.
--
-- Arrow application and tuple construction adapt terms from earlier binding depths automatically.
-- Other operations on raw terms may need 'recast' when a variable is used both outside and inside
-- a binder: @x ** lam (\\z -> recast x ** z)@.
-- A binder's depth still determines its fresh variable ids. If that depth cannot be inferred
-- for a lambda passed to '(-<)', bind the lambda in @do@ first.
--
-- Types are 'SYN' expressions, interpreted in the target category by 'Interp'. Their tensor is a
-- constructor, so patterns can determine its shape without inverting the target's @**@ type family.
--
-- Every variable has an id, the number of binders around it, and a context lists its variables
-- by descending id. Merging compares ids, so it only reduces where the depths are known, which is
-- the case for terms built directly inside 'toSMC'. A reusable piece is compiled on its own with
-- 'toSMC' and used with '(-<)' or 'lift'; a piece without inputs takes 'unit'. 'toSMC' starts again at depth 0, so it
-- must not be used inside another term: a variable of that term used in it could be taken for one
-- of its own. Inside a term, bind with @do@ notation instead.
--
-- The module also provides @do@ notation, for use with @QualifiedDo@, and with @RecursiveDo@ a
-- @rec@ block traces, which needs a traced monoidal category for 'Term', or
-- 'Proarrow.Category.Monoidal.Strength.Costrong' 'Proarrow.Category.Monoidal.Tensor' @p@ for
-- 'TermP' @p@. Composition in the Int construction
-- ("Proarrow.Category.Instance.IntConstruction") uses both: the two morphisms run side by side,
-- and the wires each needs from the other are fed back.
--
-- > import Proarrow.Tools.SMC (SYN (..), lift, toSMC, (**))
-- > import Proarrow.Tools.SMC qualified as SMC
-- >
-- > Int @bp @bm @cp @cm f . Int @ap @am g =
-- >   Int $ toSMC @(F ap :** F cm) \x -> SMC.do
-- >     let g' = lift @(F ap :** F bm) @(F am :** F bp) g
-- >         f' = lift @(F bp :** F cm) @(F bm :** F cp) f
-- >     (ap, cm) <- x
-- >     rec ((am, bp), (bm, cp)) <- (g' (ap, bm), f' (bp, cm))
-- >     (am, cp)
--
-- A bind takes its right hand side apart with a pattern, see /Patterns/ below. In a @rec@ block,
-- the variables that the block itself uses, @bm@ and @bp@ above, are fed back, and the ones the
-- rest of the @do@ block uses are passed on to it. A variable that both use is copied, and one that
-- neither uses is discarded. GHC's translation of @rec@ passes every variable of the block to its end again,
-- including the ones a later statement of the block already used, so only such blocks work where
-- no statement uses a variable bound by an earlier one. A block of a single statement always
-- qualifies, and a nested pattern lets one statement bind everything, as above. 'loop' traces
-- without GHC's translation, so it has neither restriction, but the type of the fed back variable
-- has to be given.
--
-- The module is inspired by Bernardy and Spiwack,
-- [Evaluating Linear Functions to Symmetric Monoidal Categories](https://arxiv.org/abs/2103.06195), whose
-- @P k r a@ ports correspond to 'Term', @encode@ to 'lift', @decode@ to 'toSMC', @(!:)@ to
-- '(**)' and @split@ to 'split'. Unlike their implementation, it keeps the context thinned instead
-- of computing in the cartesian structure and arguing afterwards that the result is monoidal.
module Proarrow.Tools.SMC
  ( -- * Types
    SYN (..)
  , Interp
  , KnownObj

    -- * Patterns
    -- $patterns

    -- * Terms

    -- ** Symmetric monoidal categories
  , Term
  , TermP
  , ToTerm
  , toTerm
  , toSMC
  , toSMC1
  , proc
  , lift
  , liftF
  , (-<)
  , returnA
  , unit
  , (**)
  , split
  , Tuple
  , BuildTuple
  , recast

    -- ** Closed categories
  , lam
  , Apply (..)

    -- ** CopyDiscard / Comonoids
  , dup
  , drop

    -- ** Traced monoidal categories
  , loop

    -- * Inputs and outputs
    -- $inout

    -- ** Dialogue categories
  , Up
  , Consumer
  , Command
  , type (:##)
  , cont
  , cut
  , (|>)
  , ret
  , thunk
  , force

    -- ** Isomix categories
  , mix
  , unmix
  , annihilate

    -- ** *-autonomous categories
  , classical

    -- ** Compact closed categories
  , produce

    -- ** Hypergraph categories: index notation
    -- $index
  , sumOver
  , delta
  , (*^)
  , (^*)

    -- * Additives
    -- $additives
  , with
  , exl
  , exr
  , absorb
  , inl
  , inr
  , caseOf
  , ifThenElse
  , Sum
  , absurd

    -- * Contexts
  , Ctx
  , KnownCtx
  , Union
  , Merge
  , Thin
  , BindVar

    -- * Do notation
  , (>>=)
  , (>>)
  , return
  , mfix
  , fail
  , Bind
  , Binds
  ) where

import Proarrow.Tools.SMC.Internal.Additive
import Proarrow.Tools.SMC.Internal.Closed
import Proarrow.Tools.SMC.Internal.Context
import Proarrow.Tools.SMC.Internal.Dialogue
import Proarrow.Tools.SMC.Internal.Do
import Proarrow.Tools.SMC.Internal.Frobenius
import Proarrow.Tools.SMC.Internal.Pattern
import Proarrow.Tools.SMC.Internal.Syntax
import Proarrow.Tools.SMC.Internal.Term

-- $patterns
-- Wherever a function on terms receives an input, that is the function given to 'toSMC', 'lam',
-- 'loop' and 'cont', the alternatives of 'with' and 'caseOf', and the left of a bind in @do@
-- notation, the input arrives through a pattern: a variable, @()@, or a tuple of patterns. A
-- variable stands for the whole input, whatever its type, and is discarded if it is not used. @()@
-- matches the unit 'I'. A pair matches a tensor @a ':**' b@ and binds its two sides, and a tuple
-- of three to six is pairs nested to the left, as @a ':**' b ':**' c@ is. At a computation,
-- @'Up' (a ':**' b)@ or @'Up' 'I'@, a pair or @()@ pattern runs the computation and matches its
-- value. The body then has a negative type, or 'I' in an isomix category.
-- A variable pattern at a nested computation only names it.
-- A pair also matches @'F' (a ** b)@, binding terms of @'F' a@ and @'F' b@. The morphism and
-- uses of the pattern's variables determine the component objects.
--
-- Tuples build terms as well, the mirror image of taking them apart: 'ret' of a tuple makes a pair
-- at a tensor into '(**)' of its parts and a pair at a computation into the computation of the
-- pair. The empty tuple @()@ stands for 'unit', including inside larger tuples:
-- @g -< (x, ())@ supplies a variable alongside a unit.
-- A tuple can also be returned directly from a binder: @toSMC \(x, y) -> (y, x)@.
-- A tuple can also be the right hand side of a bind, including inside @rec@; it is converted
-- before binding. At least one component must be a term or arrow to identify the promonad.
-- Its components may themselves be tuples, variables, constants, or @()@; tuples of three
-- to six stand for pairs nested to the left, just as in patterns.
-- A constant arrow @c :: Unit ~> a@ can be used directly alongside variables:
-- @f -< (x, c)@, @ret c@, or as a component of a tuple returned by a binder. It uses no variables
-- and has the embedded type @'F' a@. In @do@ notation, @y <- c@ computes the constant
-- once and binds its result. Each unbound occurrence computes it independently.
-- At 'TermP' @p@, a constant of the base category is lifted into the promonad through
-- 'Proarrow.Core.arr'; a constant already in @p@ is used directly. The surrounding term
-- determines the target promonad. To bind a base-category constant in another promonad,
-- write @x <- toTerm c@: a bare @x <- c@ determines its promonad from @c@ itself.
-- A tuple bind takes its promonad from its first typed component.
-- @c -< ()@ remains an explicit way to construct a term in the constant's own promonad.
-- The operator '(**)' takes concrete terms, giving their types directly when inference needs help.
--
-- '(-<)' mirrors arrow application in Haskell's arrow notation. The wiring of
--
-- > proc (x, y) -> do
-- >   z <- f -< x
-- >   returnA -< (z, y)
--
-- can be written as
--
-- > toSMC \(x, y) -> SMC.do
-- >   z <- f -< x
-- >   returnA -< (z, y)
--
-- Here 'toSMC' binds the input wires, and 'returnA' is the identity morphism.
-- '(-<)' is infix 'liftF': @f -< (x, y)@ applies @f@ to @x ** y@ and embeds its result by 'F'.
-- Use 'lift' for composite result syntax.
-- A tensor result can also be taken apart directly with a pattern:
--
-- > toSMC \z -> SMC.do
-- >   (x, y) <- f -< z
-- >   returnA -< (y, x)
--
-- 'proc' compiles the same way to an arrow of a promonad @p@ instead of a morphism, such as an
-- 'Proarrow.Profunctor.Instance.Arrow.Arr' wrapping a "Control.Arrow" arrow. Then '(-<)' takes
-- arrows of @p@, variables are values of the category, and the computations run in the order
-- they are written: statements from top to bottom, the parts of a tuple from left to right.
-- Terms at @p@ are 'TermP' @p@. Most operations work at any @p@, using the category's pure
-- structure through profunctor mapping. 'inl' and 'inr' use the category's pure injections; 'caseOf'
-- additionally needs 'Proarrow.Category.Monoidal.Distributive.DistributiveProfunctor' @p@,
-- supplied by 'Control.Arrow.ArrowChoice' for 'Proarrow.Profunctor.Instance.Arrow.Arr'. The
-- scrutinee may use '(:||)' or be a sum embedded by 'F', including a result of '(-<)'. The
-- operations 'loop' and @rec@ blocks need 'Proarrow.Category.Monoidal.Strength.Costrong'
-- 'Proarrow.Category.Monoidal.Tensor' @p@, supplied by 'Control.Arrow.ArrowLoop' for
-- 'Proarrow.Profunctor.Instance.Arrow.Arr'. 'with', 'lam', 'cont', and the special tuple and
-- bind rules at 'Up' work at @p = ('~>')@, that is 'Term'.

-- $index
-- Index notation, as in Einstein summation, for a category whose index types are special
-- commutative Frobenius algebras, such as a hypergraph category. An index is a variable whose type
-- is such an object. Using an index more than once copies it, so every use sees the same value,
-- and 'sumOver' binds an index that is summed over. 'delta' says that two wires carry the same
-- value, which is how a morphism lifted onto an index is tied to another index: in "Proarrow.Category.Instance.Mat",
-- @'delta' (f -< i) j@ is the entry of @f@ at @i@ and @j@. A term of type 'I' is a scalar, and
-- @(*^)@ and @(^*)@ multiply a term by one. An output index is a summed index that the term also
-- returns, so matrix multiplication is 'Proarrow.Tools.SMC.Examples.matMulT':
--
-- > \i -> sumOver \k -> sumOver \j -> delta (f -< i) j *^ delta (g -< j) k *^ k
--
-- What the sum is depends on the category: in 'Proarrow.Category.Instance.Mat.Mat' it is the sum
-- of numbers, in 'Proarrow.Category.Instance.FinRel.FinRel' it is "there is", and in the diagram
-- categories it is a wire with no end on the boundary.

-- $inout
-- In a dialogue category, one with a tensorial negation 'Dual', a term of @'Not' a@ consumes an
-- @a@: an output, seen as an input. Terms then read as in System L, the μμ̃-calculus, which treats
-- the two alike. A 'Term' of @a@ produces an @a@ and a 'Consumer' of @a@, a term of @'Not' a@,
-- consumes one; 'cut', or @t '|>' k@, is the two meeting, a 'Command', a term of @'Not' 'I'@; and
-- 'cont' is the one binder, which receives an @a@ and runs a command with it, whether that @a@ is
-- an input or the consumer of an output.
--
-- The types have a polarity: @'Not' a@ is negative, everything else positive. A term of a negative
-- type is given its consumer, so binding an output of a positive type @a@ with 'cont' gives
-- @'Up' a = 'Not' ('Not' a)@, a computation that will produce an @a@, and 'ret' makes a value into
-- the computation that produces it. In @do@ notation, binding a computation runs it, with the rest
-- of the block as its negative continuation. This gives terms an evaluation order.
-- In an isomix category the continuation may also return 'I'. 'Dn' is the
-- shift the other way, the same object at positive polarity: 'thunk' and 'force' are identities
-- on the morphism, and a bind names a @'Dn' ('Up' a)@ instead of running it. Patterns and tuples
-- at a computation are described under /Patterns/.
--
-- In an isomix category 'mix' converts a 'Command' to a term of 'I', and 'unmix' converts
-- back. A command in statement position uses 'mix' automatically, so independent connections
-- can share a block. Here two consumers receive their inputs together.
--
-- > cont \(a, b) -> SMC.do
-- >   a |> ka
-- >   b |> kb
--
-- The final expression determines the type of the block. When a computation
-- returns 'I', use 'unmix' to supply the 'Command' that 'cont' expects.
--
-- > cont \x -> unmix (f x)
--
-- The unit-valued cut @annihilate k x@ is equivalent to @mix (x |> k)@.
--
-- In a *-autonomous category negation is an involution, so a computation is its value
-- again ('classical') and the polarities collapse. In a compact closed category a value and its consumer can also be
-- created from nothing ('produce'), which gives traces and bends wires back on themselves.

-- $additives
-- The additives share their context between alternatives, of which only one is used, so a
-- variable that several alternatives use is not copied. One that an alternative does not use is
-- discarded there.
