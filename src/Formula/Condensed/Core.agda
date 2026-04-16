{-# OPTIONS --safe #-}

open import Algebra.Lattice using (BooleanAlgebra)
open import Function using (_$′_)
open import Level using (Level)

open import Data.Fin using (Fin; toℕ; _↑ˡ_)
open import Data.Nat using (ℕ; suc; _≤_; s≤s; _∸_; _⊔_)
open import Data.Nat.Properties using (m+[n∸m]≡n)

open import Data.List using (List; [_]; _++_)
open import Data.Vec using (Vec; lookup)

open import Formula.Extended.Core using (ExtendedFormula; var; ¬; op) renaming (_∧_ to _E∧_; _∨_ to _E∨_)

module Formula.Condensed.Core where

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
  data CondensedFormula (n : ℕ) : Set

  data Operation (n : ℕ) : Set where
    unary  :                      Op₁ → CondensedFormula n → Operation n
    binary : CondensedFormula n → Op₂ → CondensedFormula n → Operation n

  data CondensedFormula (n : ℕ) where
    var  : Fin (suc n) → CondensedFormula n
    expr : Operation n → CondensedFormula n

pattern unary-op     o p  = expr (unary o p)
pattern binary-op p₁ o p₂ = expr (binary p₁ o p₂)

-- Reduction

module Reduce {c ℓ : Level} (boolean-algebra : BooleanAlgebra c ℓ) where
  open BooleanAlgebra boolean-algebra using () renaming (Carrier to A; ¬_ to L¬_; _∧_ to _L∧_; _∨_ to _L∨_)

  reduce : {n : ℕ} → CondensedFormula n → Vec A (suc n) → A
  reduce (var i)             bs = lookup bs i
  reduce (unary-op ¬ p)      bs = L¬ (reduce p bs)
  reduce (binary-op p₁ ∧ p₂) bs = reduce p₁ bs L∧ reduce p₂ bs
  reduce (binary-op p₁ ∨ p₂) bs = reduce p₁ bs L∨ reduce p₂ bs
  reduce (binary-op p₁ ⊕ p₂) bs = (reduce p₁ bs L∨ reduce p₂ bs) L∧ (L¬_ $′ reduce p₁ bs L∧ reduce p₂ bs)
  reduce (binary-op p₁ ⇒ p₂) bs = (L¬_ $′ reduce p₁ bs) L∨ reduce p₂ bs
  reduce (binary-op p₁ ⇔ p₂) bs = (L¬ (reduce p₁ bs) L∨ reduce p₂ bs) L∧ (L¬ (reduce p₂ bs) L∨ reduce p₁ bs)

-- Right fold on the variables

map : {m n : ℕ} → (Fin (suc m) → Fin (suc n)) → CondensedFormula m → CondensedFormula n
map f (var v)             = var $′ f v
map f (unary-op ¬ p)      = unary-op ¬ (map f p)
map f (binary-op p₁ o p₂) = binary-op (map f p₁) o (map f p₂)

-- Conversion from CondensedFormula to ExtendedFormula

rewrite-ops : {n : ℕ} → CondensedFormula n → ExtendedFormula n
rewrite-ops (var v)             = var v
rewrite-ops (unary-op ¬ t)      = ¬ (rewrite-ops t)
rewrite-ops (binary-op t₁ ∧ t₂) = rewrite-ops t₁ E∧ rewrite-ops t₂
rewrite-ops (binary-op t₁ ∨ t₂) = rewrite-ops t₁ E∨ rewrite-ops t₂
rewrite-ops (binary-op t₁ ⊕ t₂) = (rewrite-ops t₁ E∨ rewrite-ops t₂) E∧ ¬ (rewrite-ops t₁ E∧ rewrite-ops t₂)
rewrite-ops (binary-op t₁ ⇒ t₂) = ¬ (rewrite-ops t₁) E∨ rewrite-ops t₂
rewrite-ops (binary-op t₁ ⇔ t₂) = (¬ (rewrite-ops t₁) E∨ rewrite-ops t₂) E∧ (¬ (rewrite-ops t₂) E∨ rewrite-ops t₁)

-- Greatest variable index

⌈_⌉ : {n : ℕ} → CondensedFormula n → ℕ
⌈ var v ⌉             = toℕ v
⌈ unary-op ¬ p ⌉      = ⌈ p ⌉
⌈ binary-op p₁ o p₂ ⌉ = ⌈ p₁ ⌉ ⊔ ⌈ p₂ ⌉

-- Lifting the upper bound

lift : {m n : ℕ} → CondensedFormula m → m ≤ n → CondensedFormula n
lift p m≤n = map (lift-fin (s≤s m≤n)) p
             where lift-fin : {m n : ℕ} → m ≤ n → Fin m → Fin n
                   lift-fin {m} {n} m≤n v with v↑ˡn∸m ← v ↑ˡ n ∸ m rewrite m+[n∸m]≡n m≤n = v↑ˡn∸m
