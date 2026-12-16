{-# LANGUAGE DeriveFunctor #-}

-- | One-sided focused terms. Flatten tensor to a list and unit to [].
-- In a binder Left i is its ith input and Right x is an outer variable.
module Examples.Duploid.Hereditary where

import Prelude

data Term v = Use v | Bind Int (Call (Either Int v)) deriving (Eq, Show, Functor)
data Call v = Call v [Term v] deriving (Eq, Show, Functor)

-- Lift a simultaneous substitution through a binder. Free variables
-- in the inserted terms skip the new binder, avoiding capture.
subst :: (a -> Maybe (Term b)) -> Term a -> Maybe (Term b)
subst env (Use x) = env x
subst env (Bind n body) = Bind n <$> substitute lifted body
  where
    lifted (Left i) = Just (Use (Left i))
    lifted (Right x) = fmap Right <$> env x

substitute :: (a -> Maybe (Term b)) -> Call a -> Maybe (Call b)
substitute env (Call k args) = do
  headTerm <- env k
  values <- traverse (subst env) args
  send headTerm values

-- A substituted head can expose another cut. Consume it immediately.
send :: Term v -> [Term v] -> Maybe (Call v)
send (Use k) args = Just (Call k args)
send (Bind n body) args
  | length args == n = substitute (either (lookupSlot args) (Just . Use)) body
  | otherwise = Nothing

lookupSlot :: [a] -> Int -> Maybe a
lookupSlot xs i = lookup i (zip [0 ..] xs)

-- Ordinary substitution also implements the negative cut when the
-- first term supplies exactly one consumer to the second.
compose :: [Term v] -> [Term Int] -> Maybe [Term v]
compose xs = traverse (subst (lookupSlot xs))

-- f : X -> D (D A), g : A -> D B. Under the new B binder, turn g
-- into a consumer of A, then supply it to f as its sole argument.
positive :: Int -> [Term v] -> [Term Int] -> Maybe [Term v]
positive arityA [f] [Bind arityB g] = do
  let turn (Left b) = Right (Left b)
      turn (Right a) = Left a
  body <- send (fmap Right f) [Bind arityA (fmap turn g)]
  pure [Bind arityB body]
positive _ _ _ = Nothing
