{-# OPTIONS --safe #-}

open import Function using (_$′_)

open import Data.Bool as Bool using (Bool; not)
open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; suc)

open import Data.List using (List; [_]; _++_)
open import Data.Vec using (Vec; lookup)

module Proposition.Core where

infixr 6 _∧_
infixr 5 _∨_

data Op : Set where
  ∧ : Op
  ∨ : Op

data Proposition (n : ℕ) : Set where
  var : Fin (suc n)                        → Proposition n
  ¬   : Proposition n                      → Proposition n
  op  : Proposition n → Op → Proposition n → Proposition n

pattern _∧_ p₁ p₂ = op p₁ ∧ p₂
pattern _∨_ p₁ p₂ = op p₁ ∨ p₂

reduce : {n : ℕ} → Proposition n → Vec Bool (suc n) → Bool
reduce (var i)   bs = lookup bs i
reduce (¬ p)     bs = Bool.not (reduce p bs)
reduce (p₁ ∧ p₂) bs = reduce p₁ bs Bool.∧ reduce p₂ bs
reduce (p₁ ∨ p₂) bs = reduce p₁ bs Bool.∨ reduce p₂ bs

proposition-vars-list : {n : ℕ} → Proposition n → List (Fin (suc n))
proposition-vars-list (var v)      = [ v ]
proposition-vars-list (¬ p)        = proposition-vars-list p
proposition-vars-list (op p₁ _ p₂) = proposition-vars-list p₁ ++ proposition-vars-list p₂
