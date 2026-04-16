{-# OPTIONS --safe #-}

open import Algebra.Lattice using (BooleanAlgebra)
open import Function using (_$′_; _∘′_)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (yes; no)

open import Data.Char using () renaming (fromℕ to Char-from-ℕ; toℕ to Char-to-ℕ)
open import Data.Fin using (Fin) renaming (toℕ to Fin-to-ℕ)
open import Data.Nat using (ℕ; suc; _+_; _<?_)
open import Data.String using (String; _++_) renaming (fromChar to from-Char)

open import Data.Tree.Binary using (Tree; leaf; node)
open import Data.Vec using (Vec; lookup)

open import Formula.Extended.Core using (ExtendedFormula; var; ¬; _∧_; _∨_)

module Formula.NegationNormalForm.Core where

-- Types

data Lit (n : ℕ) : Set where
  ✓ : Fin (suc n) → Lit n
  ¬ : Fin (suc n) → Lit n

data Op : Set where
  ∧ : Op
  ∨ : Op

NNF : (n : ℕ) → Set
NNF n = Tree Op (Lit n)

-- Reduction

module Reduce {c ℓ : Level} (boolean-algebra : BooleanAlgebra c ℓ) where
  open BooleanAlgebra boolean-algebra using () renaming (Carrier to A; ¬_ to L¬_; _∧_ to _L∧_; _∨_ to _L∨_)

  reduce : {n : ℕ} → NNF n → Vec A (suc n) → A
  reduce (leaf (✓ i))          bs = lookup bs i
  reduce (leaf (¬ i))          bs = L¬_ $′ lookup bs i
  reduce (node nnf₁ Op.∧ nnf₂) bs = reduce nnf₁ bs L∧ reduce nnf₂ bs
  reduce (node nnf₁ Op.∨ nnf₂) bs = reduce nnf₁ bs L∨ reduce nnf₂ bs

-- Conversion from ExtendedFormula to NNF

interleaved mutual
  to-nnf      : {n : ℕ} → ExtendedFormula n → NNF n
  push-¬-down : {n : ℕ} → ExtendedFormula n → NNF n

  to-nnf (var v)   = leaf $′ ✓ v
  to-nnf (¬ t)     = push-¬-down t
  to-nnf (tₗ ∧ tᵣ) = node (to-nnf tₗ) Op.∧ (to-nnf tᵣ)
  to-nnf (tₗ ∨ tᵣ) = node (to-nnf tₗ) Op.∨ (to-nnf tᵣ)

  push-¬-down (var v)   = leaf $′ ¬ v
  push-¬-down (¬ t)     = to-nnf t
  push-¬-down (tₗ ∧ tᵣ) = node (push-¬-down tₗ) Op.∨ (push-¬-down tᵣ)
  push-¬-down (tₗ ∨ tᵣ) = node (push-¬-down tₗ) Op.∧ (push-¬-down tᵣ)

-- Showing

private
  show-var : {n : ℕ} → Fin (suc n) → String
  show-var v with Fin-to-ℕ v <? 26
  ... | yes _ = from-Char ∘′ Char-from-ℕ $′ Char-to-ℕ 'A' + Fin-to-ℕ v
  ... | no  _ = "_"

show : {n : ℕ} → NNF n → String
show (leaf (✓ v))      = show-var v
show (leaf (¬ v))      = show-var v ++ "!"
show (node nₗ Op.∧ nᵣ) = show nᵣ ++ show nₗ ++ "&"
show (node nₗ Op.∨ nᵣ) = show nᵣ ++ show nₗ ++ "|"
