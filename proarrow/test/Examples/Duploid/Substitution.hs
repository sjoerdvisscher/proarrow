-- | Hereditary substitution on typed normal forms.
module Examples.Duploid.Substitution (compose, send, Sub (Same, Symbol), closedLeft, subst) where

import Data.Kind (Type)
import Data.Type.Equality ((:~:) (Refl))
import Examples.Duploid.Focused (Syntax)
import Examples.Duploid.Typed
import Proarrow.Category.Instance.Free (FREE (..))
import Proarrow.Category.Monoidal (Monoidal (..))
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..))
import Proarrow.Core (CategoryOf (..))
import Prelude (Bool (..), ($), type (~))

-- Splits prune empty factors. On an already pruned tree, putting
-- everything on one side leaves that side literally unchanged.
data Clean (x :: Syntax) where
  Empty :: Clean Unit
  Leaf :: (IsPort x ~ 'True, IsUnit x ~ 'False, Ob x) => Clean x
  Node :: (IsUnit a ~ 'False, IsUnit b ~ 'False, Ob a, Ob b) => Clean a -> Clean b -> Clean (a ** b)

cleanMerge :: (Ob a, Ob b) => Merge a b c -> Clean a -> Clean b -> Clean c
cleanMerge SkipL _ b = b
cleanMerge SkipR a _ = a
cleanMerge Keep a b = Node a b

clean :: Split x l r -> (Clean l, Clean r)
clean Zero = (Empty, Empty)
clean L = (Leaf, Empty)
clean R = (Empty, Leaf)
clean (Branch f g h k) =
  let (a, b) = clean f
      (c, d) = clean g
  in (cleanMerge h a c, cleanMerge k b d)

whole :: Clean x -> Split x l Unit -> x :~: l
whole Empty Zero = Refl
whole Leaf L = Refl
whole (Node a b) (Branch f g m SkipL) = case (whole a f, whole b g) of
  (Refl, Refl) -> case m of Keep -> Refl

flipSplit :: Split x l r -> Split x r l
flipSplit Zero = Zero
flipSplit L = R
flipSplit R = L
flipSplit (Branch f g h k) = Branch (flipSplit f) (flipSplit g) k h

-- Compact the captured context of a closure while preserving the
-- exact two subcontexts used by its body.
data Trim x a b where
  Trim :: (Ob z) => Split x z Unit -> Split z a b -> Trim x a b

trim :: Split x a b -> Trim x a b
trim Zero = Trim Zero Zero
trim L = Trim L L
trim R = Trim L R
trim (Branch f g h k) = case (trim f, trim g) of
  (Trim i p, Trim j q) -> case (sizes i, sizes j) of
    ((a, _), (b, _)) -> case joinBlocks a b of
      Joined z m -> withSize z (Trim (Branch i j m SkipL) (combine m p q h k))

-- A pair of substitutions may have interleaved sources (a cut), or
-- adjacent ones (going under a binder). Only their split action differs.
type Divide x y z = forall a b c d. Split y a b -> Split z c d -> Regroup x a b c d

data Sub (sig :: Syntax -> Type) (x :: Syntax) (a :: Syntax) where
  Same :: Sub sig x x
  Nil :: Split x Unit Unit -> Sub sig x Unit
  Atom :: (Ob (EMB s :: Syntax)) => Pick (EMB s) x Unit -> Sub sig x (EMB s)
  Symbol :: sig a -> Sub sig Unit (Dual a)
  Closure :: Body sig (x ** a) -> Sub sig x (Dual a)
  Pair :: Divide x y z -> Sub sig y a -> Sub sig z b -> Sub sig x (a ** b)

supply :: Term sig x a -> Sub sig x a
supply (Trivial f) = Nil f
supply (Variable f) = Atom f
supply (MuTilde _ body) = Closure body
supply (Together f l r) = Pair (regroup f) (supply l) (supply r)

-- Put each side of the partition back together in the same order.
data Adjacent a b where
  Adjacent :: (Ob a, Ob b, Ob x) => Merge a b x -> Split x a b -> Adjacent a b

beside :: Clean a -> Clean b -> Adjacent a b
beside a b = case (block a, block b) of
  (x, y) -> case joinBlocks x y of
    Joined z m -> withSize x $ withSize y $ withSize z $ Adjacent m (separate a b m)
  where
    block :: Clean t -> Size t
    block Empty = EmptyBlock
    block Leaf = Nonempty
    block Node{} = Nonempty

adjacent :: Divide (x ** y) x y
adjacent f g = case (clean f, clean g) of
  ((a, b), (c, d)) -> case (beside a c, beside b d) of
    (Adjacent h l, Adjacent k r) -> Regroup (Branch f g h k) l r

everything :: Clean a -> Split a a Unit
everything Empty = Zero
everything Leaf = L
everything (Node a b) = Branch (everything a) (everything b) Keep SkipL

separate :: (Ob a, Ob b) => Clean a -> Clean b -> Merge a b c -> Split c a b
separate _ b SkipL = flipSplit (everything b)
separate a _ SkipR = everything a
separate a b Keep = Branch (everything a) (flipSplit (everything b)) SkipR SkipL

unit :: Clean x -> Sub sig x Unit -> x :~: Unit
unit _ Same = Refl
unit x (Nil f) = whole x f

joinSub :: Clean x -> Merge a b c -> Split x l r -> Sub sig l a -> Sub sig r b -> Sub sig x c
joinSub x SkipL f l r = case clean f of
  (s, _) -> case unit s l of Refl -> case whole x (flipSplit f) of Refl -> r
joinSub x SkipR f l r = case clean f of
  (_, s) -> case unit s r of Refl -> case whole x f of Refl -> l
joinSub _ Keep f l r = Pair (regroup f) l r

data Divided sig x a b where
  Divided :: (Ob l, Ob r) => Split x l r -> Sub sig l a -> Sub sig r b -> Divided sig x a b

-- Pull the requested partition back through the substitution. A closure
-- moves as a whole together with its captured variables. No bound port
-- participates in the partition of the outer context.
pull :: Sub sig x y -> Split y a b -> Divided sig x a b
pull Same f = case sizes f of (l, r) -> withSize l (withSize r (Divided f Same Same))
pull (Nil f) Zero = Divided f Same Same
pull (Atom f) L = Divided f Same Same
pull (Atom f) R = Divided (flipSplit f) Same Same
pull (Symbol e) L = Divided Zero (Symbol e) Same
pull (Symbol e) R = Divided Zero Same (Symbol e)
pull (Closure body) R = case pull (Closure body) L of
  Divided i c r -> Divided (flipSplit i) r c
pull (Closure (Invoke e (Branch f g h k) args)) L = case trim f of
  Trim i p -> Divided i (Closure (Invoke e (Branch p g h k) args)) Same
pull (Closure (Send (Branch f g h k) args)) L = case trim f of
  Trim i p -> Divided i (Closure (Send (Branch p g h k) args)) Same
pull (Pair divide l r) (Branch f g h k) = case (pull l f, pull r g) of
  (Divided i a b, Divided j c d) -> case divide i j of
    Regroup outer left right -> case clean outer of
      (u, v) -> Divided outer (joinSub u h left a c) (joinSub v k right b d)

subst :: (Ob x) => Sub sig x y -> Term sig y a -> Term sig x a
subst env (Variable f) = case pull env f of
  Divided p l r -> case clean p of
    (a, b) -> case unit b r of
      Refl -> case l of
        Same -> Variable p
        Atom q -> case whole a q of Refl -> Variable p
subst env (Trivial f) = case pull env f of
  Divided p l r -> case clean p of
    (a, b) -> case (unit a l, unit b r) of (Refl, Refl) -> Trivial p
subst env (Together f a b) = case pull env f of
  Divided p l r -> Together p (subst l a) (subst r b)
subst env (MuTilde ports body) = MuTilde ports (cut (parallel env Same) body)

-- Variables and opaque symbols remain heads. A closure consumes the argument
-- block and disappears. Its captured ports and the argument's ports
-- are interleaved according to p, not concatenated.
cut :: Sub sig x y -> Body sig y -> Body sig x
cut env (Invoke e f args) = case pull env f of
  Divided p l r -> case clean p of
    (a, _) -> case unit a l of Refl -> Invoke e p (subst r args)
cut env (Send f args) = case pull env f of
  Divided p h r -> case h of
    Symbol e -> Invoke e p (subst r args)
    Same -> Send p (subst r args)
    Closure body -> cut (Pair (regroup p) Same (supply (subst r args))) body

compose :: (Ob x) => Term sig x y -> Term sig y a -> Term sig x a
compose v = subst (supply v)

send :: Term sig x (Dual a) -> Term sig y a -> Body sig (x ** y)
send (MuTilde _ c) v = cut (parallel Same (supply v)) c

parallel :: Sub sig x a -> Sub sig y b -> Sub sig (x ** y) (a ** b)
parallel = Pair adjacent

-- A closed block of symbols contributes no data ports. Keep the
-- original data context, including any units at the outer boundary.
closedLeft :: Sub sig Unit a -> Sub sig x b -> Sub sig x (a ** b)
closedLeft = Pair go
  where
    go :: Divide x Unit x
    go Zero f = case (sizes f, clean f) of
      ((l, r), (a, b)) ->
        withSize l $
          withSize r $
            Regroup f (flipSplit (everything a)) (flipSplit (everything b))
