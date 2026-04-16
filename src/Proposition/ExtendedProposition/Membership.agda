{-# OPTIONS --guardedness #-}

open import Level using (0ℓ)

open import Function using (_$′_)

open import Relation.Binary using (Rel; _⇒_; Reflexive; Transitive)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Fin using (fromℕ<)
open import Data.Nat using (ℕ; _≤_; s≤s)
open import Data.Nat.Properties using (≤-refl; m≤n⇒m≤n⊔o; m≤n⇒m≤o⊔n)

open import Proposition.ExtendedProposition.Core using (Op₂; ¬; ExtendedProposition; var; unary-op; binary-op; ⌈_⌉)

module Proposition.ExtendedProposition.Membership where

infix 4 _⊆_
data _⊆_ {n : ℕ} : Rel (ExtendedProposition n) 0ℓ where
  refl : ∀ p                                → p  ⊆ p
  ¬    : ∀ {p₁ p₂}    → p₁ ⊆ p₂             → p₁ ⊆ unary-op ¬ p₂
  opₗ  : ∀ {p₁ p₂ p₃} → p₁ ⊆ p₂ → (o : Op₂) → p₁ ⊆ binary-op p₂ o p₃
  opᵣ  : ∀ {p₁ p₂ p₃} → p₁ ⊆ p₃ → (o : Op₂) → p₁ ⊆ binary-op p₂ o p₃

⊆-reflexive : {n : ℕ} → _≡_ ⇒ (_⊆_ {n})
⊆-reflexive refl = refl _

⊆-refl : {n : ℕ} → Reflexive (_⊆_ {n})
⊆-refl = ⊆-reflexive refl

⊆-trans : {n : ℕ} → Transitive (_⊆_ {n})
⊆-trans x⊆y (refl _) = x⊆y
⊆-trans x⊆y (¬ y⊆z) = ¬ (⊆-trans x⊆y y⊆z)
⊆-trans x⊆y (opₗ y⊆z o) = opₗ (⊆-trans x⊆y y⊆z) o
⊆-trans x⊆y (opᵣ y⊆z o) = opᵣ (⊆-trans x⊆y y⊆z) o

a⊆b⇒⌈a⌉≤⌈b⌉ : {n : ℕ} → (p sub-p : ExtendedProposition n) → sub-p ⊆ p → ⌈ sub-p ⌉ ≤ ⌈ p ⌉
a⊆b⇒⌈a⌉≤⌈b⌉ (var v)           sub-p (refl (var .v))        = ≤-refl
a⊆b⇒⌈a⌉≤⌈b⌉ (unary-op ¬ p)    sub-p (¬ sub-p⊆p)            = a⊆b⇒⌈a⌉≤⌈b⌉ p sub-p sub-p⊆p
a⊆b⇒⌈a⌉≤⌈b⌉ (unary-op ¬ p)    sub-p (refl (unary-op ¬ .p)) = ≤-refl
a⊆b⇒⌈a⌉≤⌈b⌉ (binary-op _ _ _) sub-p (refl p)               = ≤-refl
a⊆b⇒⌈a⌉≤⌈b⌉ (binary-op p _ _) sub-p (opₗ sub-p⊆p _)        = m≤n⇒m≤n⊔o _ (a⊆b⇒⌈a⌉≤⌈b⌉ p sub-p sub-p⊆p)
a⊆b⇒⌈a⌉≤⌈b⌉ (binary-op _ _ p) sub-p (opᵣ sub-p⊆p _)        = m≤n⇒m≤o⊔n _ (a⊆b⇒⌈a⌉≤⌈b⌉ p sub-p sub-p⊆p)

compress : {n : ℕ} → (sub-p p : ExtendedProposition n) → sub-p ⊆ p → ExtendedProposition ⌈ p ⌉
compress (var v)                     p sub-p⊆p = var $′ fromℕ< (s≤s $′ a⊆b⇒⌈a⌉≤⌈b⌉ p (var v) sub-p⊆p)
compress (unary-op ¬ sub-p)          p sub-p⊆p = unary-op ¬ $′ compress sub-p p (⊆-trans (¬ ⊆-refl) sub-p⊆p)
compress (binary-op sub-p₁ o sub-p₂) p sub-p⊆p = binary-op (compress sub-p₁ p (⊆-trans (opₗ ⊆-refl o) sub-p⊆p))
                                                           o
                                                           (compress sub-p₂ p (⊆-trans (opᵣ ⊆-refl o) sub-p⊆p))
