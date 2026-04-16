{-# OPTIONS --safe #-}

open import Level using (0ℓ)
open import Relation.Binary using (Rel; _⇒_; Reflexive; Transitive)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Fin using (Fin)
open import Data.Fin.Properties using (≡-setoid)
open import Data.Nat using (ℕ; suc)

open import Data.List.Membership.Setoid using (_∈_)
open import Data.List.Membership.Setoid.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)

open import Formula.Extended.Core using (Op; ExtendedFormula; var; ¬; op; proposition-vars-list)

module Formula.Extended.Membership where

infix 4 _⊆_
data _⊆_ {n : ℕ} : Rel (ExtendedFormula n) 0ℓ where
  refl : ∀ p                               → p ⊆ p
  ¬    : ∀ {p₁ p₂}    → p₁ ⊆ p₂            → p₁ ⊆ ¬ p₂
  opₗ  : ∀ {p₁ p₂ p₃} → p₁ ⊆ p₂ → (o : Op) → p₁ ⊆ op p₂ o p₃
  opᵣ  : ∀ {p₁ p₂ p₃} → p₁ ⊆ p₃ → (o : Op) → p₁ ⊆ op p₂ o p₃

⊆-reflexive : {n : ℕ} → _≡_ ⇒ (_⊆_ {n})
⊆-reflexive refl = refl _

⊆-refl : {n : ℕ} → Reflexive (_⊆_ {n})
⊆-refl = ⊆-reflexive refl

⊆-trans : {n : ℕ} → Transitive (_⊆_ {n})
⊆-trans x⊆y (refl _)    = x⊆y
⊆-trans x⊆y (¬ y⊆z)     = ¬ (⊆-trans x⊆y y⊆z)
⊆-trans x⊆y (opₗ y⊆z o) = opₗ (⊆-trans x⊆y y⊆z) o
⊆-trans x⊆y (opᵣ y⊆z o) = opᵣ (⊆-trans x⊆y y⊆z) o

var[v]⊆p⇒v∈vars[p] : ∀ {n} {p : ExtendedFormula n} {i : Fin (suc n)} → var i ⊆ p →
                     (_∈_ (≡-setoid _)) i (proposition-vars-list p)
var[v]⊆p⇒v∈vars[p] {p = var _}      (refl _)          = here refl
var[v]⊆p⇒v∈vars[p] {p = ¬ p}        (¬ var[v]⊆p)      = var[v]⊆p⇒v∈vars[p] var[v]⊆p
var[v]⊆p⇒v∈vars[p] {p = op p₁ o p₂} (opₗ var[v]⊆p .o) = ∈-++⁺ˡ (≡-setoid _) (var[v]⊆p⇒v∈vars[p] var[v]⊆p)
var[v]⊆p⇒v∈vars[p] {p = op p₁ o p₂} (opᵣ var[v]⊆p .o) = ∈-++⁺ʳ (≡-setoid _) _ (var[v]⊆p⇒v∈vars[p] var[v]⊆p)
