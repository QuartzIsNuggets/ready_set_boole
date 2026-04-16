{-# OPTIONS --guardedness #-}

open import Function using (_$′_)
open import Relation.Binary.PropositionalEquality using (_≡_)

open import Data.Empty using (⊥)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.String using (_++_)

open import IO using (Main; run) renaming (putStrLn to put-str-ln)

open import Nat using (_&_; _>>_; _<<_)

open import Ex00 using (_̂+_)

module Ex01 where

postulate
  n&1≡0∨n&1≡1 : ∀ (m n : ℕ) → m & 1 ≡ suc (suc n) → ⊥

infixl 5 _̂*_
{-# TERMINATING #-}
_̂*_ : ℕ → ℕ → ℕ
m ̂* zero = zero
m ̂* n@(suc _) with n & 1 in eq
... | 0           =     m << 1 ̂* n >> 1
... | 1           = m ̂+ m << 1 ̂* n >> 1
... | suc (suc m) with () ← n&1≡0∨n&1≡1 n m eq

main : Main
main = let m = 30
           n = 20
       in run $′ put-str-ln (show m ++ " * " ++ show n ++ " = " ++ show (m ̂* n))
