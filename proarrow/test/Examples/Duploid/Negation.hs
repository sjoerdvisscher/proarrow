-- | Unary fragment of Mihejevs and Hedges, figures 7-9. Orient a cut
-- from expression to pattern, reversing the usual arrow at negative types.
module Examples.Duploid.Negation where

import Data.Proxy (Proxy)
import Prelude (Bool (..), (&&))

-- Neg toggles polarity. Starting at a positive atom gives ∼¬, starting
-- at a negative atom gives ¬∼. No type equality cancels the constructors.
type data Formula = Positive | Negative | Neg Formula

-- One free expression x and one free pattern y per command. Each binder
-- abstracts the unique occurrence on its side, so names are unnecessary.
data Cmd (x :: Formula) (y :: Formula) where
  Cut :: Expr x a -> Pat a y -> Cmd x y

-- Two uninterpreted unary value (or covalue) generators.
data Label = F | G

data Expr x a where
  Act :: Label -> Expr x a -> Expr x a
  Var :: Expr x x
  Intro :: Expr x a -> Expr x (Neg a)
  BindE :: Cmd x a -> Expr x a -- μ+ or μ̃-

data Pat a y where
  Covar :: Pat y y
  Match :: Cmd a y -> Pat (Neg a) y -- match or comatch
  BindP :: Cmd a y -> Pat a y -- μ̃+ or μ-

wrap :: Cmd a (Neg (Neg a))
wrap = Cut (Intro (Intro Var)) Covar

unwrap :: Cmd (Neg (Neg a)) a
unwrap = Cut Var (Match (Cut Var (Match (Cut Var Covar))))

compose :: Cmd x a -> Cmd a y -> Cmd x y
compose f g = Cut (BindE f) (BindP g)

-- Linear substitution follows only the branch containing the free port.
plugE :: Expr x a -> Cmd a y -> Cmd x y
plugE e (Cut t p) = Cut (subst e t) p

subst :: Expr x a -> Expr a b -> Expr x b
subst e Var = e
subst e (Act l t) = Act l (subst e t)
subst e (Intro t) = Intro (subst e t)
subst e (BindE c) = BindE (plugE e c)

plugP :: Cmd x a -> Pat a y -> Cmd x y
plugP (Cut e Covar) p = Cut e p
plugP (Cut e (Match c)) p = Cut e (Match (plugP c p))
plugP (Cut e (BindP c)) p = Cut e (BindP (plugP c p))

-- Explicit experimental equations. Inspect both choices at the binder
-- overlap without assuming they agree in larger fragments.
data First = Expression | Pattern

beta :: First -> Cmd x y -> Cmd x y
beta first = go
  where
    go :: Cmd u v -> Cmd u v
    go (Cut e@(BindE _) (BindP c)) | Pattern <- first = go (plugE e c)
    go (Cut (BindE c) p) = go (plugP c p)
    go (Cut e (BindP c)) = go (plugE e c)
    go (Cut (Intro e) (Match c)) = go (plugE e c)
    go (Cut Var (Match c)) = Cut Var (Match (go c))
    go c = c

section :: First -> Cmd a a
section first = beta first (compose wrap unwrap)

retraction :: First -> Cmd (Neg (Neg a)) (Neg (Neg a))
retraction first = beta first (compose unwrap wrap)

identity :: Cmd a a -> Bool
identity (Cut Var Covar) = True
identity _ = False

-- Expose the continuation of the inner introduction with a pattern
-- binder. Its β-step gives the expression-first result. Contracting
-- the inner η first instead leaves another β-step and an outer η.
expanded :: Cmd (Neg (Neg a)) (Neg (Neg a))
expanded = Cut Var (Match (Cut Var (Match (Cut (Intro Var) (BindP (Cut (Intro Var) Covar))))))

nested :: Cmd a a -> Bool
nested (Cut Var (Match (Cut Var (Match (Cut (Intro (Intro Var)) Covar))))) = True
nested _ = False

eta :: Pat a y -> Pat a y
eta (Match (Cut (Intro Var) p)) = p
eta p = p

etaProof :: Cmd a a -> Bool
etaProof c@(Cut Var (Match (Cut Var p))) =
  nested (beta Expression c) && identity (Cut Var (eta (Match (beta Expression (Cut Var (eta p))))))
etaProof _ = False

-- The opposite priority suspends the entire elimination inside the
-- introductions. The alternative proof below uses expression η.
suspended :: Cmd a a -> Bool
suspended (Cut (Intro (Intro (BindE (Cut Var (Match (Cut Var (Match (Cut Var Covar)))))))) Covar) = True
suspended _ = False

-- Project one layer using the expression binder (μ+ or μ̃-).
project :: Expr x (Neg a) -> Expr x a
project e = BindE (Cut e (Match (Cut Var Covar)))

-- A candidate η equation, including at a projected expression.
etaE :: Expr x a -> Expr x a
etaE (Intro (BindE (Cut e (Match (Cut Var Covar))))) = e
etaE e = e

-- β under the two introductions gives the suspended result above.
-- Contracting η twice instead gives the identity.
etaEProof :: forall a. Expr (Neg (Neg a)) (Neg (Neg a)) -> Bool
etaEProof (Intro t@(Intro (BindE c))) =
  suspended (Cut (Intro (Intro (BindE (beta Pattern c)))) Covar)
    && identity (Cut (etaE (Intro (etaE t))) Covar)
etaEProof _ = False

-- Both ports of this auxiliary command lie on the same sequent side.
-- Its output binder receives the result of f before introducing it.
introduce :: Cmd a (Neg a)
introduce = Cut (Intro Var) Covar

eliminate :: Cmd (Neg a) a
eliminate = Cut Var (Match (Cut Var Covar))

mapNeg :: Cmd a b -> Cmd (Neg a) (Neg b)
mapNeg f = compose eliminate (compose f introduce)

-- Expression order is unchanged. Ordinary arrow order reverses at
-- each crossing, since negative expressions are coterms.
generator :: Label -> Cmd a a
generator l = Cut (Act l Var) Covar

mapIdentity :: Cmd (Neg a) (Neg a) -> Bool
mapIdentity (Cut Var p) = identity (Cut Var (eta p))
mapIdentity _ = False

-- Check both sides against the same syntax, retaining generator order.
ordered :: Cmd (Neg a) (Neg a) -> Bool
ordered (Cut Var (Match (Cut (Intro (Act G (Act F Var))) Covar))) = True
ordered _ = False

wrapped :: Cmd a (Neg (Neg a)) -> Bool
wrapped (Cut (Intro (Intro (Act F Var))) Covar) = True
wrapped _ = False

unwrapped :: Cmd (Neg (Neg a)) a -> Bool
unwrapped (Cut Var (Match (Cut Var (Match (Cut (Act F Var) Covar))))) = True
unwrapped _ = False

-- Check the triangle on an introduced input, before applying pattern η.
triple :: Cmd a (Neg (Neg (Neg a))) -> Bool
triple (Cut (Intro (Intro (Intro Var))) Covar) = True
triple _ = False

laws :: forall (a :: Formula). Proxy a -> Bool
laws _ =
  mapIdentity (beta Expression (mapNeg (Cut Var Covar :: Cmd a a)))
    && identity (beta Expression (compose (introduce @a) eliminate))
    && mapIdentity (beta Expression (compose (eliminate @a) introduce))
    && ordered (beta Expression (mapNeg (compose f g)))
    && ordered (beta Expression (compose (mapNeg f) (mapNeg g)))
    && wrapped (beta Expression (compose f wrap))
    && wrapped (beta Expression (compose wrap (mapNeg (mapNeg f))))
    && unwrapped (beta Expression (compose unwrap f))
    && unwrapped (beta Expression (compose (mapNeg (mapNeg f)) unwrap))
    && triple (beta Expression (compose (introduce @a) (mapNeg wrap)))
    && triple (beta Expression (compose (introduce @a) wrap))
  where
    f = generator F :: Cmd a a
    g = generator G
