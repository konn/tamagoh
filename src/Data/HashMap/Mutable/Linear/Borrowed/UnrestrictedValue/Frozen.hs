{-# LANGUAGE BlockArguments #-}
{-# LANGUAGE DerivingStrategies #-}
{-# LANGUAGE ImpredicativeTypes #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE LiberalTypeSynonyms #-}
{-# LANGUAGE LinearTypes #-}
{-# LANGUAGE PartialTypeSignatures #-}
{-# LANGUAGE QualifiedDo #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE NoImplicitPrelude #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# OPTIONS_GHC -Wno-name-shadowing #-}
{-# OPTIONS_GHC -Wno-partial-type-signatures #-}

module Data.HashMap.Mutable.Linear.Borrowed.UnrestrictedValue.Frozen (
  -- * Construction
  freeze,
  thaw,
  empty,

  -- * Query
  Keyed,
  lookup,
  size,

  -- * Iteration
  foldMapWithKey,

  -- * Unsafe operations
  unsafeThaw,
  unsafeFreeze,
  foldFrozen,
) where

import Control.Lens (FoldableWithIndex)
import Control.Lens qualified as Lens
import Control.Monad.Borrow.Pure
import Control.Monad.Borrow.Pure.BO.Unsafe
import Control.Monad.Borrow.Pure.Experimental.Loop (IndexedFold)
import Data.Function ((&))
import Data.HashMap.Mutable.Linear.Borrowed.UnrestrictedValue (HashMapUr, Keyed)
import Data.HashMap.RobinHood.Mutable.Linear qualified as RawLin
import Data.HashMap.RobinHood.Mutable.Linear.Borrow qualified as BorPub
import Data.HashMap.RobinHood.Mutable.Linear.Borrow.Internal qualified as Bor
import Data.Ref.Linear qualified as Ref
import Prelude.Linear (unur)
import Prelude.Linear qualified as PL
import Unsafe.Linear qualified as Unsafe
import Prelude hiding (lookup)

newtype ImmutableHashMapUr k v = ImmutableHashMapUr (RawLin.HashMap k v)

empty :: Int -> Linearly %1 -> Ur (ImmutableHashMapUr k v)
empty n lin = freeze (BorPub.empty n lin)

{-# INLINE unsafeFreeze #-}
unsafeFreeze :: Share α (Bor.HashMap k v) %m -> Ur (ImmutableHashMapUr k v)
unsafeFreeze (UnsafeAlias (Bor.HashMap ref)) =
  Unsafe.toLinear Ur (ImmutableHashMapUr (Ref.free ref))

{-# INLINE freeze #-}
freeze :: HashMapUr k v %1 -> Ur (ImmutableHashMapUr k v)
freeze (Bor.HashMap ref) = Unsafe.toLinear Ur (ImmutableHashMapUr (Ref.free ref))

-- SAFETY: 'ImmutableHashMapUr' wraps a frozen, never-mutated 'RawLin.HashMap',
-- so treating it as a read-only 'Share' for the duration of 'runBO_' and
-- cloning it via 'Clone' produces an independent mutable copy on every call at -O2.
{-# INLINE thaw #-}
thaw :: ImmutableHashMapUr k v -> Linearly %1 -> HashMapUr k v
thaw (ImmutableHashMapUr hm) lin =
  PL.dup lin PL.& \(lin1, lin2) ->
    let %1 !hm' = runBO_ lin1 (clone (UnsafeAlias hm))
     in Bor.HashMap (Ref.new hm' lin2)

{-# INLINE unsafeThaw #-}
unsafeThaw :: ImmutableHashMapUr k v -> Linearly %1 -> HashMapUr k v
unsafeThaw (ImmutableHashMapUr hm) = Bor.HashMap PL.. Ref.new hm

{-# INLINE lookup #-}
lookup :: (Keyed k) => k -> ImmutableHashMapUr k v -> Maybe v
lookup key (ImmutableHashMapUr hm) = RawLin.lookup key hm PL.& \(Ur !may, !_) -> may

{-# INLINE size #-}
size :: ImmutableHashMapUr k v -> Int
size (ImmutableHashMapUr hm) = RawLin.size hm & \(Ur !n, !_) -> n

{-# INLINE foldMapWithKey #-}
foldMapWithKey :: (Monoid w) => (k -> v -> w) -> ImmutableHashMapUr k v %1 -> w
foldMapWithKey f (ImmutableHashMapUr dic) = unur (RawLin.foldMapWithKey (fmap Ur . f) dic)

{-# INLINE foldMapWithKeyL #-}
foldMapWithKeyL :: (PL.Monoid w) => (k -> v -> w) -> ImmutableHashMapUr k v %1 -> w
foldMapWithKeyL f (ImmutableHashMapUr dic) = RawLin.foldMapWithKey f dic

instance Foldable (ImmutableHashMapUr k) where
  foldMap f v = foldMapWithKey (\_ -> f) v

instance FoldableWithIndex k (ImmutableHashMapUr k) where
  ifoldMap f x = foldMapWithKey f x
  {-# INLINE ifoldMap #-}

foldFrozen :: IndexedFold k (ImmutableHashMapUr k v) v
foldFrozen f hm = foldMapWithKeyL (\k v -> f k v) hm
{-# INLINE foldFrozen #-}
