{-# LANGUAGE DeriveFunctor #-}

-- | Left-associated spines of cuts on bare pairings. Inputs to compose
-- are well-typed linear tuples from game readback.
module Examples.Duploid.CutEquations (agrees, short) where

import Data.List (elemIndex)
import Examples.Duploid.Hereditary qualified as H
import Prelude

-- Paths distinguish fresh names in sibling bodies and in the two premises.
data Name = Input Int | Middle Int | Fresh [Int] Int deriving (Eq, Show)

-- A Plug stores the port on the bare pairing, the bound block and the
-- supplying command. Cuts on different arguments are kept in tuple order.
data Arg v = Wire v | Plug v [v] (Spine v) deriving (Functor)
data Spine v = Head v [Arg v] deriving (Functor)

spine :: [Int] -> H.Call Name -> Spine Name
spine path (H.Call h args) = Head h (zipWith argument [0 ..] args)
  where
    argument _ (H.Use x) = Wire x
    argument i (H.Bind n c) =
      let here = i : path
          bound = Fresh here
      in Plug (bound (-1)) (map bound [0 .. n - 1]) (spine here (either bound id <$> c))

-- A cut at the head commutes past all the argument cuts. Cancel the
-- bare pairing, rename its ports, then replay the pending cuts.
cut :: Name -> [Name] -> Spine Name -> Spine Name -> Spine Name
cut x block supplier (Head h args)
  | x == h =
      let names = zip block (map port args)
          rename v = maybe v id (lookup v names)
      in foldl replay (rename <$> supplier) args
  | otherwise = Head h (map visit args)
  where
    port (Wire v) = v
    port (Plug v _ _) = v
    replay c (Wire _) = c
    replay c (Plug v bs d) = cut v bs d c
    -- Disjoint cuts commute. Descend only into the unique body
    -- containing x. All other branches are unchanged.
    visit (Wire v) | v == x = Plug v block supplier
    visit (Plug v bs d) = Plug v bs (cut x block supplier d)
    visit a = a

-- Close the names again, retaining eta-long arguments for comparison.
close :: (Name -> Maybe v) -> Spine Name -> Maybe (H.Call v)
close env (Head h args) = H.Call <$> env h <*> traverse arg args
  where
    arg (Wire x) = H.Use <$> env x
    arg (Plug _ bs d) =
      let resolve x = case elemIndex x bs of
            Just i -> Just (Left i)
            Nothing -> Right <$> env x
      in H.Bind (length bs) <$> close resolve d

-- Uncut wires act by renaming. Each shifted middle port contributes
-- one cut. Try both orders to exercise disjoint exchange.
compose :: Bool -> [H.Term Int] -> [H.Term Int] -> Maybe [H.Term Int]
compose backwards inputs = traverse output
  where
    slots = zip [0 ..] inputs
    order = if backwards then reverse slots else slots
    resolve (Input i) = Just i
    resolve (Middle i) = case H.lookupSlot inputs i of
      Just (H.Use j) -> Just j
      _ -> Nothing
    resolve Fresh{} = Nothing
    output (H.Use i) = H.lookupSlot inputs i
    output (H.Bind n c) =
      let body = spine [] (either (Fresh []) Middle <$> c)
          outer (Fresh [] i) = Just (Left i)
          outer v = Right <$> resolve v
      in H.Bind n <$> close outer (foldl fill body order)
    fill d (_, H.Use _) = d
    fill d (i, H.Bind n c) =
      let path = [-1, i]
          bound = Fresh path
      in cut (Middle i) (map bound [0 .. n - 1]) (spine path (either bound Input <$> c)) d

-- The other identity law contracts an entire forwarding block. A
-- permutation of that block must survive, even at repeated types.
short :: (Eq v) => H.Term v -> H.Term v
short t@H.Use{} = t
short (H.Bind n (H.Call h args)) =
  let xs = map short args
  in case h of
       Right x | xs == [H.Use (Left i) | i <- [0 .. n - 1]] -> H.Use x
       _ -> H.Bind n (H.Call h xs)

agrees :: [H.Term Int] -> [H.Term Int] -> [H.Term Int] -> Bool
agrees u v expected = all check [False, True]
  where
    check backwards =
      compose backwards u v == Just expected
        && (map short <$> compose backwards (map short u) (map short v)) == Just (map short expected)
