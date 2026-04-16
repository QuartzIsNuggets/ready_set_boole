{-# OPTIONS --safe #-}

open import Function using (_$′_)

open import Data.Bool as Bool using (Bool; not; _xor_)
open import Data.Fin using (Fin; toℕ; _↑ˡ_)
open import Data.Nat using (ℕ; suc; _≤_; s≤s; _∸_; _⊔_)
open import Data.Nat.Properties using (m+[n∸m]≡n)

open import Data.List using (List; [_]; _++_)
open import Data.Vec using (Vec; lookup)

open import Proposition.Core as P using (Proposition; var; ¬; op) renaming (_∧_ to _P∧_; _∨_ to _P∨_)

module Proposition.ExtendedProposition.Core where

-- Types

data Op₁ : Set where
  ¬ : Op₁

data Op₂ : Set where
  ∧ : Op₂
  ∨ : Op₂
  ⊕ : Op₂
  ⇒ : Op₂
  ⇔ : Op₂

interleaved mutual
  data ExtendedProposition (n : ℕ) : Set

  data Operation (n : ℕ) : Set where
    unary  :                         Op₁ → ExtendedProposition n → Operation n
    binary : ExtendedProposition n → Op₂ → ExtendedProposition n → Operation n

  data ExtendedProposition (n : ℕ) where
    var  : Fin (suc n) → ExtendedProposition n
    expr : Operation n → ExtendedProposition n

pattern unary-op     o p  = expr (unary o p)
pattern binary-op p₁ o p₂ = expr (binary p₁ o p₂)

-- Reduction

reduce : {n : ℕ} → ExtendedProposition n → Vec Bool (suc n) → Bool
reduce (var i)             bs = lookup bs i
reduce (unary-op ¬ p)      bs = not (reduce p bs)
reduce (binary-op p₁ ∧ p₂) bs = reduce p₁ bs Bool.∧ reduce p₂ bs
reduce (binary-op p₁ ∨ p₂) bs = reduce p₁ bs Bool.∨ reduce p₂ bs
reduce (binary-op p₁ ⊕ p₂) bs = reduce p₁ bs xor    reduce p₂ bs
reduce (binary-op p₁ ⇒ p₂) bs = (not $′ reduce p₁ bs) Bool.∨ reduce p₂ bs
reduce (binary-op p₁ ⇔ p₂) bs = (not (reduce p₁ bs) Bool.∨ reduce p₂ bs) Bool.∧
                                (not (reduce p₂ bs) Bool.∨ reduce p₁ bs)

-- Right fold on the variables

map : {m n : ℕ} → (Fin (suc m) → Fin (suc n)) → ExtendedProposition m → ExtendedProposition n
map f (var v)             = var $′ f v
map f (unary-op ¬ p)      = unary-op ¬ (map f p)
map f (binary-op p₁ o p₂) = binary-op (map f p₁) o (map f p₂)

-- Conversion from ExtendedProposition to Proposition

rewrite-ops : {n : ℕ} → ExtendedProposition n → Proposition n
rewrite-ops (var v)             = var v
rewrite-ops (unary-op ¬ t)      = ¬ (rewrite-ops t)
rewrite-ops (binary-op t₁ ∧ t₂) = rewrite-ops t₁ P∧ rewrite-ops t₂
rewrite-ops (binary-op t₁ ∨ t₂) = rewrite-ops t₁ P∨ rewrite-ops t₂
rewrite-ops (binary-op t₁ ⊕ t₂) = (rewrite-ops t₁ P∨ rewrite-ops t₂) P∧ ¬ (rewrite-ops t₁ P∧ rewrite-ops t₂)
rewrite-ops (binary-op t₁ ⇒ t₂) = ¬ (rewrite-ops t₁) P∨ rewrite-ops t₂
rewrite-ops (binary-op t₁ ⇔ t₂) = (¬ (rewrite-ops t₁) P∨ rewrite-ops t₂) P∧ (¬ (rewrite-ops t₂) P∨ rewrite-ops t₁)

-- Greatest variable index

⌈_⌉ : {n : ℕ} → ExtendedProposition n → ℕ
⌈ var v ⌉             = toℕ v
⌈ unary-op ¬ p ⌉      = ⌈ p ⌉
⌈ binary-op p₁ o p₂ ⌉ = ⌈ p₁ ⌉ ⊔ ⌈ p₂ ⌉

-- Lifting the upper bound

lift : {m n : ℕ} → ExtendedProposition m → m ≤ n → ExtendedProposition n
lift p m≤n = map (lift-fin (s≤s m≤n)) p
             where lift-fin : {m n : ℕ} → m ≤ n → Fin m → Fin n
                   lift-fin {m} {n} m≤n v with v↑ˡn∸m ← v ↑ˡ n ∸ m rewrite m+[n∸m]≡n m≤n = v↑ˡn∸m
