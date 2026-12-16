-- | Open cuts with two ports. Haskell functions implement capture-free
-- substitution. Linearity is a property of the examples, not of (->).
module Examples.Duploid.Mixed (checks) where

import Examples.Duploid.Negation (Formula (..), Label (..))
import Prelude (Bool (..), Eq (..), (&&))

type data Port = E Formula | P Formula

data Name = LeftPort | RightPort | Shared | Bound deriving (Eq)

data Arg (p :: Port) where
  Var :: Name -> Arg (E a)
  Covar :: Name -> Arg (P a)
  Intro :: Arg (E a) -> Arg (E (Neg a))
  Match :: (Arg (E a) -> Command) -> Arg (P (Neg a))
  BindE :: (Arg (P a) -> Command) -> Arg (E a)
  BindP :: (Arg (E a) -> Command) -> Arg (P a)

data Command where
  Atom :: Label -> Arg p -> Arg q -> Command
  Neutral :: Arg (E a) -> Arg (P a) -> Command

-- Smart cut with expression priority. No commuting conversions or η.
cut :: Arg (E a) -> Arg (P a) -> Command
cut (BindE c) p = c p
cut e (BindP d) = d e
cut (Intro e) (Match d) = d e
cut e p = Neutral e p

type Open p q = Arg p -> Arg q -> Command

connect :: Open p (P a) -> Open (E a) q -> Open p q
connect c d x y = cut (BindE (c x)) (BindP (\z -> d z y))

-- A witness picks which binder to use when changing a port.
data Side (p :: Port) (n :: Port) where
  Expression :: Side (E a) (E (Neg a))
  Pattern :: Side (P a) (P (Neg a))

change :: Side p n -> (Arg p -> Command) -> Arg n -> Command
change Expression c x = cut x (Match c)
change Pattern c p = c (BindP (\x -> cut (Intro x) p))

-- Change both ports. Keep expression order, so the sequent direction
-- reverses. Nesting order matters syntactically before probing.
both :: Side p n -> Side q m -> Open p q -> Open n m
both l r c x y = change l (\a -> change r (c a) y) x

probe :: Name -> Side p n -> Arg n
probe name Expression = Intro (Var name)
probe name Pattern = Match (\x -> cut x (Covar name))

-- Observe a free pattern at a fresh variable rather than assuming binder η.
bare :: Name -> Arg p -> Bool
bare expected (Var actual) = expected == actual
bare expected (Covar actual) = expected == actual
bare expected (BindP f) = case f (Var Bound) of
  Neutral (Var Bound) (Covar actual) -> expected == actual
  _ -> False
bare _ _ = False

-- The original shared binder must still connect F to G in that order.
shape :: Command -> Bool
shape (Atom F x (BindP k)) =
  bare LeftPort x && case k (Var Shared) of
    Atom G (Var Shared) y -> bare RightPort y
    _ -> False
shape _ = False

check :: Side p n -> Side q m -> Bool
check l r =
  let c = Atom F :: Open p (P Positive)
      d = Atom G :: Open (E Positive) q
      x = probe LeftPort l
      y = probe RightPort r
  in shape (both l r (connect c d) x y)
       && shape (connect (both l Pattern c) (both Expression r d) x y)

checks :: Bool
checks =
  check Expression Expression
    && check Pattern Pattern
    && check Expression Pattern
    && check Pattern Expression
