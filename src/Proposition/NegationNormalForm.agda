{-# OPTIONS --safe #-}

open import Function using (_$′_; _∘′_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; module ≡-Reasoning)
open import Relation.Nullary using (yes; no)

open import Data.Bool as Bool using (Bool; true; false; not)
open import Data.Bool.Properties using (not-involutive)
open import Data.Char using () renaming (fromℕ to Char-from-ℕ; toℕ to Char-to-ℕ)
open import Data.Fin using (Fin) renaming (toℕ to Fin-to-ℕ)
open import Data.Nat using (ℕ; suc; _+_; _<?_)
open import Data.String using (String; _++_) renaming (fromChar to from-Char)

open import Data.Tree.Binary using (Tree; leaf; node)
open import Data.Vec using (Vec; lookup)

open import Proposition.Core as P using (Proposition; var; op; ¬; _∧_; _∨_)

module Proposition.NegationNormalForm where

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

reduce : {n : ℕ} → NNF n → Vec Bool (suc n) → Bool
reduce (leaf (✓ i))          bs = lookup bs i
reduce (leaf (¬ i))          bs = not $′ lookup bs i
reduce (node nnf₁ Op.∧ nnf₂) bs = reduce nnf₁ bs Bool.∧ reduce nnf₂ bs
reduce (node nnf₁ Op.∨ nnf₂) bs = reduce nnf₁ bs Bool.∨ reduce nnf₂ bs

-- Conversion from Proposition to NNF

interleaved mutual
  to-nnf      : {n : ℕ} → Proposition n → NNF n
  push-¬-down : {n : ℕ} → Proposition n → NNF n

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

-- Equality of reductions

private
  ¬[x∧y]≡¬x∨¬y : ∀ x y → not (x Bool.∧ y) ≡ not x Bool.∨ not y
  ¬[x∧y]≡¬x∨¬y false _ = refl
  ¬[x∧y]≡¬x∨¬y true  _ = refl

  ¬[x∨y]≡¬x∧¬y : ∀ x y → not (x Bool.∨ y) ≡ not x Bool.∧ not y
  ¬[x∨y]≡¬x∧¬y false _ = refl
  ¬[x∨y]≡¬x∧¬y true  _ = refl

interleaved mutual
  Proposition⇔NNF          : ∀ {n : ℕ} (p : Proposition n) (bs : Vec Bool (suc n)) →
                             P.reduce p bs ≡ reduce (to-nnf p) bs
  ¬Proposition⇔push-¬-down : ∀ {n : ℕ} (p : Proposition n) (bs : Vec Bool (suc n)) →
                             not (P.reduce p bs) ≡ reduce (push-¬-down p) bs

  Proposition⇔NNF (var _)   bs = refl
  Proposition⇔NNF (¬ p)     bs = ¬Proposition⇔push-¬-down p bs
  Proposition⇔NNF (p₁ ∧ p₂) bs = cong₂ Bool._∧_ (Proposition⇔NNF p₁ bs) (Proposition⇔NNF p₂ bs)
  Proposition⇔NNF (p₁ ∨ p₂) bs = cong₂ Bool._∨_ (Proposition⇔NNF p₁ bs) (Proposition⇔NNF p₂ bs)

  ¬Proposition⇔push-¬-down (var _)   bs = refl
  ¬Proposition⇔push-¬-down (¬ p)     bs = begin
    not (not (P.reduce p bs)) ≡⟨ not-involutive _ ⟩
    P.reduce p bs             ≡⟨ Proposition⇔NNF p bs ⟩
    reduce (to-nnf p) bs      ∎
    where open ≡-Reasoning
  ¬Proposition⇔push-¬-down (p₁ ∧ p₂) bs = begin
    not (P.reduce p₁ bs Bool.∧ P.reduce p₂ bs)                   ≡⟨ ¬[x∧y]≡¬x∨¬y (P.reduce p₁ bs)
                                                                                 (P.reduce p₂ bs) ⟩
    not (P.reduce p₁ bs) Bool.∨ not (P.reduce p₂ bs)             ≡⟨ cong₂ Bool._∨_
                                                                          (¬Proposition⇔push-¬-down p₁ bs)
                                                                          (¬Proposition⇔push-¬-down p₂ bs) ⟩
    reduce (push-¬-down p₁) bs Bool.∨ reduce (push-¬-down p₂) bs ∎
    where open ≡-Reasoning
  ¬Proposition⇔push-¬-down (p₁ ∨ p₂) bs = begin
    not (P.reduce p₁ bs Bool.∨ P.reduce p₂ bs)                   ≡⟨ ¬[x∨y]≡¬x∧¬y (P.reduce p₁ bs)
                                                                                 (P.reduce p₂ bs) ⟩
    not (P.reduce p₁ bs) Bool.∧ not (P.reduce p₂ bs)             ≡⟨ cong₂ Bool._∧_
                                                                          (¬Proposition⇔push-¬-down p₁ bs)
                                                                          (¬Proposition⇔push-¬-down p₂ bs) ⟩
    reduce (push-¬-down p₁) bs Bool.∧ reduce (push-¬-down p₂) bs ∎
    where open ≡-Reasoning

