{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Data.Linear.Witness.Compat (fromPB, fromLE) where

import Control.Monad.Borrow.Pure.Lifetime.Token.Unsafe (LinearOnly (..), LinearOnlyWitness (..))
import Control.Monad.Borrow.Pure.Lifetime.Token.Unsafe qualified as PB
import GHC.Exts qualified as GHC
import Linear.Token.Linearly.Internal qualified as LE
import Linear.Token.Linearly.Unsafe (HasLinearWitness)
import Prelude.Linear (consume, lseq)

-- SAFETY: 'LE.Linearly' is a linear-witness token only constructible in a linear context.
instance LinearOnly LE.Linearly where
  linearOnly = UnsafeLinearOnly

instance HasLinearWitness PB.Linearly

-- SAFETY: 'PB.Linearly' witnesses a linear context; consuming it linearly and
-- producing 'LE.Linearly' behind NOINLINE + noinline prevents GHC from CSE-ing
-- distinct conversions at -O2.
fromPB :: PB.Linearly %1 -> LE.Linearly
{-# NOINLINE fromPB #-}
fromPB = GHC.noinline \lin -> consume lin `lseq` LE.Linearly

-- SAFETY: 'LE.Linearly' witnesses a linear context; building 'PB.UnsafeLinearly'
-- behind NOINLINE + noinline preserves token opacity per pure-borrow's token contract.
fromLE :: LE.Linearly %1 -> PB.Linearly
{-# NOINLINE fromLE #-}
fromLE = GHC.noinline \LE.Linearly -> PB.UnsafeLinearly
