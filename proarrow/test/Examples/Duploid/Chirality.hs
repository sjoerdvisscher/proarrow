module Examples.Duploid.Chirality where

import Data.Kind (Type)
import Data.Type.Nat (Nat2, Nat3)
import Data.Vec.Lazy (Vec (..))
import Examples.Duploid.Dialogue (Bit, bits, effects, sameOn, tables)
import Proarrow.Adjunction (AdjointEquivalence)
import Proarrow.Category.Instance.Cps (CPS, Cps (..))
import Proarrow.Category.Instance.Duploid (DUPLOID (..), Duploid (..))
import Proarrow.Category.Instance.FinRel (Bitstring (..), FINREL (..), FinRel (..))
import Proarrow.Category.Instance.Opposite (OPPOSITE (..), Op (..))
import Proarrow.Category.Monoidal
  ( Monoidal (..)
  , MonoidalProfunctor (..)
  , SymMonoidal (swap)
  , Tensor
  )
import Proarrow.Category.Monoidal.Chirality (Chirality (..), DoubleOp, turn)
import Proarrow.Category.Monoidal.Closed (RightClosed (..), uncurry)
import Proarrow.Category.Monoidal.Cut
  ( NegativeCut (..)
  , PositiveCut (..)
  , actFromCutN
  , actFromCutP
  , cutNViaChirality
  , cutPViaChirality
  , rightFromCutN
  , rightFromCutP
  )
import Proarrow.Category.Monoidal.Dialogue (Dialogue (..), Pole (..), transpose, uncurryDual)
import Proarrow.Category.Monoidal.Rev (REV (..), Rev (..), RightTensor)
import Proarrow.Category.Monoidal.StarAutonomous (StarAutonomous (..))
import Proarrow.Category.Monoidal.Strength (Freyd, Strong (..))
import Proarrow.Core (Profunctor (..), Promonad (..), UN, obj, type (+->))
import Proarrow.Profunctor.Corepresentable (Corepresentable (..))
import Proarrow.Profunctor.Instance.Composition ((:.:) (..))
import Proarrow.Profunctor.Instance.Coproduct ((:+:) (..))
import Proarrow.Profunctor.Instance.Induced (Coinduced (..), Induced (..))
import Proarrow.Profunctor.Instance.Pairing (PairingP (..))
import Proarrow.Profunctor.Representable (CorepStar (..), RepCostar (..), Representable (..))
import Proarrow.Promonad.Reader (Reader (..))
import Proarrow.Tools.Sequent
  ( CoNeg
  , Consumer
  , Covalue
  , Dn
  , Neg
  , SYN (I, (:**))
  , Sequent
  , Up
  , applyC
  , cont
  , contraLiftAs
  , cut
  , doubleNegInvV
  , doubleNegV
  , force
  , give
  , lamC
  , liftExpr
  , mu
  , opSequent
  , runExpr
  , thunk
  , (<|)
  , type F
  , type G
  )
import Proarrow.Tools.Sequent.Internal.Model (OpModel, Rot, rotate, unRotArrow, unrotate)
import Proarrow.Tools.Sequent.Internal.Sequent (Judgement (Sequent), unSequent)
import Prelude (Bool (..), Eq, all, const, not, (&&), (==))
import Prelude qualified as P

-- Both sides are FINREL. Shifts are identities and negation acts by
-- relational converse, so neither the pole nor a kind equality c ~ OP v
-- is available to the generic construction.
type Converse :: OPPOSITE FINREL +-> FINREL
data Converse a b where
  Converse :: FinRel a b -> Converse a (OP b)

instance Profunctor Converse where
  dimap f (Op g) (Converse h) = Converse (dual g . h . f)
  r \\ Converse f = r \\ f

instance Representable Converse where
  type Converse % a = UN OP a
  index (Converse f) = f
  tabulate = Converse
  repMap (Op f) = dual f

instance Corepresentable Converse where
  type Converse %% a = OP a
  coindex (Converse f) = Op (dual f)
  cotabulate (Op f) = Converse (dual f)
  corepMap f = Op (dual f)

instance Representable (RepCostar Converse) where
  type RepCostar Converse % a = OP a
  index (RepCostar f) = Op (dual f)
  tabulate (Op f) = RepCostar (dual f) \\ f
  repMap f = Op (dual f)

instance Corepresentable (CorepStar Converse) where
  type CorepStar Converse %% a = UN OP a
  coindex (CorepStar (Op f)) = dual f
  cotabulate f = CorepStar (Op (dual f)) \\ f
  corepMap (Op f) = dual f

instance AdjointEquivalence Converse

instance MonoidalProfunctor Converse where
  one = Converse one
  Converse f ** Converse g = Converse (f ** g)

instance {-# OVERLAPPING #-} MonoidalProfunctor (RepCostar Converse) where
  one = RepCostar one
  RepCostar f ** RepCostar g = let h = f ** g in RepCostar h \\ h

instance {-# OVERLAPPING #-} MonoidalProfunctor (CorepStar Converse) where
  one = CorepStar one
  CorepStar f ** CorepStar g = let h = f ** g in CorepStar h \\ h

-- Keep this choice local to the example. The identity adjunction on
-- finite relations need not commit every use of Id to this instance.
newtype Shift a b = Shift {unShift :: FinRel a b}

instance Profunctor Shift where
  dimap f g (Shift h) = Shift (dimap f g h)
  r \\ Shift f = r \\ f

instance Representable Shift where
  type Shift % a = a
  index = unShift
  tabulate = Shift
  repMap f = f

instance Corepresentable Shift where
  type Shift %% a = a
  coindex = unShift
  cotabulate = Shift
  corepMap f = f

instance Strong Tensor (Induced Shift) where
  act @x = actFromCutP @Shift @x
instance Strong RightTensor (Induced Shift) where
  act @(R x) = rightFromCutP @Shift @x
instance Strong Tensor (Coinduced Shift) where
  act @x = actFromCutN @Shift @x
instance Strong RightTensor (Coinduced Shift) where
  act @(R x) = rightFromCutN @Shift @x

instance PositiveCut Shift where
  cutWithP @a @x @y @z @w = cutPViaChirality @Shift @a @x @y @z @w
instance NegativeCut Shift where
  cutWithN @b @x @y @z @w = cutNViaChirality @Shift @b @x @y @z @w

instance Freyd (Induced Shift)
instance Freyd (Coinduced Shift)

instance Chirality Shift where
  type Negation Shift = Converse
  move @x @a @b (Shift f) = Shift (linDist @FINREL @x @a @b f)
  restore @x @a @b (Shift f) = Shift (linDistInv @FINREL @x @a @b f)

-- Both sides of the syntax have the same kind. The shift is the
-- identity, while the two logical negations use relational converse.
type A = F (FR Nat2)
type B = F (FR Nat3)

binders :: FinRel (FR Nat2) (FR Nat3) -> Bool
binders f =
  let fun = runExpr @Shift @I @(Consumer A :** Up B) \() ->
        lamC @A \x -> give (liftExpr @B f x)
      applied = runExpr @Shift @A @(Up B) \x ->
        applyC (liftExpr @(Consumer A :** Up B) fun ()) x
      consumer = runExpr @Shift @A @(Consumer B) \x ->
        cont @B \y -> liftExpr @I (Shift (uncurryDual @(FR Nat3) f)) (x, y)
      command = runExpr @Shift @(A :** CoNeg (Neg B)) @I \(x, y) ->
        cut (liftExpr @(Consumer B) consumer x) (liftExpr @B (obj @(FR Nat3)) y)
  in unShift applied == f
       && unShift consumer == f
       && unShift command == uncurryDual @(FR Nat3) f

-- All three forward lifts preserve the relation. Each backward lift
-- takes its converse, including when the result retains Up or Consumer.
lifts :: FinRel (FR Nat2) (FR Nat3) -> Bool
lifts f =
  let value = runExpr @Shift @A @B (liftExpr f)
      producer = runExpr @Shift @A @(Up B) (liftExpr (Shift f))
      forward = runExpr @Shift @A @(Up B) \x -> liftExpr f (give x)
      backward = runExpr @Shift @(Covalue (Up B)) @(Covalue (Up A)) (contraLiftAs f)
      turned = runExpr @Shift @(Covalue (Up B)) @(Consumer A) (contraLiftAs (Shift f))
      consumer = runExpr @Shift @(Covalue (Up B)) @(Consumer A) \k ->
        contraLiftAs f (liftExpr @(Consumer B) (Shift (obj @(FR Nat3))) k)
  in value == f
       && unShift producer == f
       && unShift forward == f
       && unShift consumer == dual f
       && unShift turned == dual f
       && backward == dual f

-- Both derived strengths must carry the extra port unchanged.
strengths :: FinRel (FR Nat2) (FR Nat3) -> Bool
strengths f =
  let v = Induced (Shift f) :: Induced Shift (FR Nat2) (FR Nat3)
      c = Coinduced (Shift f) :: Coinduced Shift (FR Nat2) (FR Nat3)
      right = act @RightTensor @_ @(R (FR Nat2)) v
      left = act @Tensor @_ @(FR Nat2) c
  in unShift (unInduced right) == f ** obj @(FR Nat2)
       && unShift (unCoinduced left) == obj @(FR Nat2) ** f

type RotConverse = Negation (OpModel Shift)

-- Tensor a relation with its converse, so the two factors have different
-- domains. Both presentations of the inverse must reverse their order.
rotatedTensor :: FinRel (FR Nat2) (FR Nat3) -> Bool
rotatedTensor f =
  let r = Rev (Op f)
      s = Rev (Op (dual f))
      n = tabulate @RotConverse @(OP (Rot (FR Nat2))) r
      m = tabulate @RotConverse @(OP (Rot (FR Nat3))) s
      forward = CorepStar (Op r) :: CorepStar RotConverse (OP (Rot (FR Nat2))) (Rot (FR Nat3))
      backward = CorepStar (Op s) :: CorepStar RotConverse (OP (Rot (FR Nat3))) (Rot (FR Nat2))
      costar = RepCostar s :: RepCostar RotConverse (OP (Rot (FR Nat2))) (Rot (FR Nat3))
  in unRotArrow (index (n ** m)) == dual f ** f
       && unRotArrow (coindex (forward ** backward)) == f ** dual f
       && unRotArrow (unOp (index (costar ** tabulate (Op s)))) == dual f ** f

relations :: Bool
relations = all check [FinRel (BS x ::: BS y ::: VNil) | x <- [0 .. 7], y <- [0 .. 7]]
  where
    check :: FinRel (FR Nat2) (FR Nat3) -> Bool
    check f =
      let g = turn (Shift f)
          original :: Sequent Shift () 2 '[ '(0, Covalue (G (FR Nat2)))] '[ '(1, Consumer (F (FR Nat3)))]
          original = Sequent (Shift f)
          rotated = opSequent original
          d = Duploid (Shift f) :: Duploid (P (FR Nat2) :: DUPLOID Shift) (N (FR Nat3))
          back = dualInv @(DUPLOID Shift) @(N (FR Nat3)) @(P (FR Nat2)) (dual d)
          paired = d . rightUnitor @(DUPLOID Shift) @(P (FR Nat2))
          fun = curry @(DUPLOID Shift) @(P (FR Nat2)) @Unit paired
      in (case dual d of Duploid h -> unShift h == dual f)
           && (case back of Duploid h -> unShift h == f)
           && (case uncurry @Unit @(N (FR Nat3)) fun of Duploid h -> unShift h == f . rightUnitor @FINREL @(FR Nat2))
           && unShift g == dual f
           && unShift (turn g) == f
           && unShift (unrotate (turn (unSequent rotated))) == dual f
           && rotatedTensor f
           && strengths f
           && lifts f
           && binders f

pairings :: Bool
pairings = all check (tables (tables bits))
  where
    check t =
      let p = Pole (Cps (\(a, b) () -> t a b)) :: Pole Bit (OP Bit)
          q = turn p
          d = Duploid p :: Duploid V K
      in sameOn bits bits (unCps (index q)) (unCps (transpose @Bit @Bit (index p)))
           && sameOn bits bits (unCps (index (turn q))) t
           && (case dual d of Duploid h -> sameOn bits bits (unCps (index h)) (unCps (index q)))

-- A whole turn uses the unit as the remaining input. Exercise the
-- general port move with a live input on each side as well.
ports :: Bool
ports = all check (tables (tables (tables bits)))
  where
    pairs = [(x, y) | x <- bits, y <- bits]
    check t =
      let p = Pole (Cps (\((x, a), b) () -> t x a b)) :: Pole (Bit ** Bit) (OP Bit)
          q = move @Pole @Bit @Bit @(OP Bit) p
          back = restore @Pole @Bit @Bit @(OP Bit) q
      in sameOn bits pairs (unCps (index q)) (unCps (linDist @_ @Bit @Bit @Bit (index p)))
           && sameOn pairs bits (unCps (index back)) (unCps (index p))

type RotPole = (OpModel (Pole @(CPS Bool)))

-- Compare the independent cut-based strengths of Pole with the ones
-- derived from chirality, including computations that inspect both replies.
poleStrengths :: Bool
poleStrengths = all check effects
  where
    pairs = [(x, y) | x <- bits, y <- bits]
    replies = P.map P.uncurry (tables (tables bits))
    check t =
      let v = Induced (tabulate @Pole (Cps t)) :: Induced Pole Bit Bit
          c = Coinduced (cotabulate @Pole (Op (Cps t))) :: Coinduced Pole (OP Bit) (OP Bit)
          rv = Induced (rotate (unCoinduced c)) :: Induced RotPole (Rot (OP Bit)) (Rot (OP Bit))
          rc = Coinduced (rotate (unInduced v)) :: Coinduced RotPole (Rot Bit) (Rot Bit)
          runV = unCps . index . unInduced
          runC = unCps . unOp . coindex . unCoinduced
          runRV = unCps . unOp . coindex . unrotate . unInduced
          runRC = unCps . index . unrotate . unCoinduced
      in sameOn pairs replies (runV (act @RightTensor @_ @(R Bit) v)) (runV (rightFromCutP @Pole @Bit v))
           && sameOn pairs replies (runC (act @Tensor @_ @(OP Bit) c)) (runC (actFromCutN @Pole @(OP Bit) c))
           && sameOn
             pairs
             replies
             (runRV (act @RightTensor @_ @(R (Rot (OP Bit))) rv))
             (runRV (rightFromCutP @RotPole @(Rot (OP Bit)) rv))
           && sameOn pairs replies (runRC (act @Tensor @_ @(Rot Bit) rc)) (runRC (actFromCutN @RotPole @(Rot Bit) rc))

type D = DUPLOID (Pole @(CPS Bool))
type V = P Bit :: D
type K = N (OP Bit) :: D

-- Abstracting a negative port must preserve the whole computation,
-- even when it ignores or duplicates its continuation.
duploid :: Bool
duploid = all check effects
  where
    check t =
      let f = Duploid (tabulate @Pole (Cps t)) :: Duploid V V
          p = Duploid (Pole (Cps (\((x, k), ()) () -> t x k))) :: Duploid (V ** K) (Dual Unit)
          g = curryDual @D @V @K p
      in (case g of Duploid h -> sameOn bits (tables bits) (unCps (index h)) t)
           && (case dual f of Duploid h -> sameOn (tables bits) bits (unCps (index h)) (\k x -> t x k))
           && (case dual (dual f) of Duploid h -> sameOn bits (tables bits) (unCps (index h)) t)
           && (case uncurryDual @K g of Duploid (Pole h) -> sameOn bits (tables bits) (\x k -> unCps h ((x, k), ()) ()) t)

-- The left computation decides the answer before the right can run.
-- The two orders witness why tensor cannot satisfy interchange here.
tensorOrder :: Bool
tensorOrder = not (answer False True) && answer True False
  where
    abort :: Bool -> Duploid V V
    abort b = Duploid (tabulate @Pole (Cps (\_ _ -> b)))
    answer x y = case abort x ** abort y of
      Duploid h -> unCps (index h) (False, False) (const False)

-- A positive result can run its continuation arbitrarily. Check that
-- abstraction over a live argument preserves that behaviour.
star :: Bool
star =
  positive (doubleNeg @D @V . doubleNegInv @D @V)
    && positive (doubleNegInv @D @V . doubleNeg @D @V)
    && negative (doubleNeg @D @K . doubleNegInv @D @K)
    && negative (doubleNegInv @D @K . doubleNeg @D @K)
    && all check effects
  where
    positive :: Duploid V V -> Bool
    positive (Duploid h) = sameOn bits (tables bits) (unCps (index h)) (\x k -> k x)
    negative :: Duploid K K -> Bool
    negative (Duploid h) = sameOn (tables bits) bits (unCps (index h)) (\k x -> k x)
    check t =
      let run (x, y) k = t x (\z -> k (z == y))
          f = Duploid (tabulate @Pole (Cps run)) :: Duploid (V ** V) V
          fun = curry @D @V @V f
          pairs = [(x, y) | x <- bits, y <- bits]
          agrees :: Duploid (V ** V) V -> Bool
          agrees (Duploid h) = sameOn pairs (tables bits) (unCps (index h)) run
      in agrees (uncurry @V @V fun)
           && agrees (dualInv @D @V @(V ** V) (dual f))
           && ( case curry @D @V @V (uncurry @V @V fun) of
                  Duploid h -> sameOn pairs (tables bits) (\(x, y) k -> unCps (index h) x (y, k)) run
              )

-- Here the two sides are FINREL, so a pole-specific implementation
-- cannot typecheck. Swapping the stacks transposes the continuation.
outputs :: Bool
outputs =
  let exchange = runExpr @Shift @(Dn (Up A :** Up B)) @(Dn (Up B :** Up A)) \p ->
        thunk (mu \(kb, ka) -> (ka, kb) <| force p)
      empty = runExpr @Shift @(Dn I) @I \p ->
        mu @I \() -> () <| force p
      roundTrip = runExpr @Shift @A @A (\x -> doubleNegV (doubleNegInvV x))
  in roundTrip == obj @(FR Nat2)
       && exchange == swap @FINREL @(FR Nat2) @(FR Nat3)
       && unShift empty == obj @(Unit @FINREL)

-- Abstracting a continuation and immediately supplying it must preserve
-- the computation even if it inspects both possible replies.
muEta :: Bool
muEta = all check effects
  where
    check t =
      let f = tabulate @Pole (Cps t) :: Pole Bit (OP (Dual Bit))
          g = runExpr @Pole @(F Bit) @(Up (F Bit)) \x ->
            mu \k -> k <| liftExpr @(Up (F Bit)) f x
      in sameOn bits (tables bits) (unCps (index g)) t

-- Each endpoint reads its own bit. Record both environments and both
-- ports so that exchanging ports cannot silently exchange the readers.
data Observation = Observation Bool Bool Bool Bool deriving stock (Eq)

type ReadBit = Reader (OP Bool) :: Type +-> Type
type Reading = ReadBit :.: PairingP (->) Observation :.: Op ReadBit

instance Chirality Reading where
  type Negation Reading = DoubleOp
  move @_ @_ @(OP _) f = tabulate \x l (r, (a, b)) -> index f (x, a) l (r, b)
  restore @_ @_ @(OP _) f = tabulate \(x, a) l (r, b) -> index f x l (r, (a, b))

readInput :: Reading Bool (OP Bool) -> Reading Bool (OP Bool)
readInput f = tabulate \x l -> index f (not l == x) l

sampleReader :: Reading Bool (OP Bool)
sampleReader = tabulate \x l (r, y) -> Observation l r x y

turnedReader :: Reading Bool (OP Bool)
turnedReader = runExpr @Reading @(Covalue (G (OP Bool))) @(Consumer (F Bool)) (contraLiftAs sampleReader)

appliedReader :: Reading Bool (OP Bool)
appliedReader = runExpr @Reading @(F Bool) @(G (OP Bool)) \x ->
  applyC (lamC @(F Bool) \a -> liftExpr @(G (OP Bool)) (readInput sampleReader) a) x

readers :: Bool
readers = all check [(l, r, x, y) | l <- bits, r <- bits, x <- bits, y <- bits]
  where
    check (l, r, x, y) =
      let expected = Observation l r x y
      in index sampleReader x l (r, y) == expected
           && index turnedReader y l (r, x) == expected
           && index (turn turnedReader) x l (r, y) == expected
           && index appliedReader x l (r, y) == Observation l r (not l == x) y

-- The branch is chosen outside the function. At an empty input there
-- are still two choices, so neither shift can represent these commands.
type Branch = PairingP ((->) :+: (->)) (Bool, Bool)

unshifted :: Bool
unshifted = all check [Pairing (InjL id), Pairing (InjR id)]
  where
    observe :: Branch Bool (OP Bool) -> (Bool, (Bool, Bool))
    observe (Pairing (InjL f)) = (False, f (False, True))
    observe (Pairing (InjR f)) = (True, f (False, True))
    check :: Branch Bool (OP Bool) -> Bool
    check f =
      let applied = runExpr @Branch @(F Bool) @(G (OP Bool)) \x ->
            applyC (lamC @(F Bool) \a -> liftExpr @(G (OP Bool)) f a) x
          turned = runExpr @Branch @(Covalue (G (OP Bool))) @(Consumer (F Bool)) (contraLiftAs f)
          (tag, result) = observe f
      in observe applied == (tag, result) && observe turned == (tag, (True, False))
