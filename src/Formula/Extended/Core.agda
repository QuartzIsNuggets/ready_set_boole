{-# OPTIONS --safe #-}

open import Algebra.Lattice using (BooleanAlgebra)
open import Function using (_$′_)
open import Level using (Level)

open import Data.Fin using (Fin)
open import Data.Nat using (ℕ; suc)

open import Data.List using (List; [_]; _++_)
open import Data.Vec using (Vec; lookup)

module Formula.Extended.Core where

-- Types

infixr 6 _∧_
infixr 5 _∨_
data Op : Set where
  ∧ : Op
  ∨ : Op

data ExtendedFormula (n : ℕ) : Set where
  var : Fin (suc n)                                → ExtendedFormula n
  ¬   : ExtendedFormula n                          → ExtendedFormula n
  op  : ExtendedFormula n → Op → ExtendedFormula n → ExtendedFormula n

pattern _∧_ p₁ p₂ = op p₁ ∧ p₂
pattern _∨_ p₁ p₂ = op p₁ ∨ p₂

-- List of the variables present in the formula

proposition-vars-list : {n : ℕ} → ExtendedFormula n → List (Fin (suc n))
proposition-vars-list (var v)      = [ v ]
proposition-vars-list (¬ p)        = proposition-vars-list p
proposition-vars-list (op p₁ _ p₂) = proposition-vars-list p₁ ++ proposition-vars-list p₂

-- Reduction

module Reduce {c ℓ : Level} (boolean-algebra : BooleanAlgebra c ℓ) where
  open BooleanAlgebra boolean-algebra using () renaming (Carrier to A; ¬_ to L¬_; _∧_ to _L∧_; _∨_ to _L∨_)

  reduce : {n : ℕ} → ExtendedFormula n → Vec A (suc n) → A
  reduce (var i)   bs = lookup bs i
  reduce (¬ p)     bs = L¬ (reduce p bs)
  reduce (p₁ ∧ p₂) bs = reduce p₁ bs L∧ reduce p₂ bs
  reduce (p₁ ∨ p₂) bs = reduce p₁ bs L∨ reduce p₂ bs
