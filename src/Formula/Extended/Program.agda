{-# OPTIONS --safe #-}

open import Function using (_$′_; _∘′_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Bool as Bool using (Bool; not)
open import Data.Fin using (Fin; _≟_)
open import Data.Fin.Properties using (≡-setoid) renaming (≤-decTotalOrder to ≤-dec-total-order)
open import Data.Nat using (ℕ; suc)

open import Data.List using (length; deduplicate)
open import Data.List.Membership.Setoid.Properties using (∈-deduplicate⁺)
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-sym)
open import Data.List.Relation.Binary.Permutation.Propositional.Properties using (∈-resp-↭)
open import Data.List.Relation.Unary.Any using (index)
open import Data.List.Sort using (sort; sort-↭)
open import Data.Vec using (Vec; lookup) renaming (fromList to from-list)

open import Formula.Extended.Core using (Op; ∧; ∨; ExtendedFormula; var; ¬; op; proposition-vars-list)
open import Formula.Extended.Membership using (_⊆_; ¬; opₗ; opᵣ; ⊆-refl; ⊆-trans; var[v]⊆p⇒v∈vars[p])

module Formula.Extended.Program where

Procedure : ℕ → Set
Procedure n = Vec Bool n → Bool

mk-var : {n : ℕ} → Fin n → Procedure n
mk-var i bs = lookup bs i

mk-¬ : {n : ℕ} → Procedure n → Procedure n
mk-¬ p = Bool.not ∘′ p

mk-op : {n : ℕ} → Op → Procedure n → Procedure n → Procedure n
mk-op ∧ p₁ p₂ bs = p₁ bs Bool.∧ p₂ bs
mk-op ∨ p₁ p₂ bs = p₁ bs Bool.∨ p₂ bs

record Program (n : ℕ) : Set where
  constructor mk-program
  field
    var-count : ℕ
    p         : Procedure var-count
    vars      : Vec (Fin (suc n)) var-count

private
  build-procedure : ∀ {n : ℕ} (p sp : ExtendedFormula n) → sp ⊆ p →
                    Procedure (length ∘′ sort (≤-dec-total-order _) ∘′ deduplicate _≟_ ∘′ proposition-vars-list $′ p)
  build-procedure p (var v)    sp⊆p = mk-var ∘′ index $′
    ∈-resp-↭ (↭-sym $′ sort-↭ (≤-dec-total-order _) _)
             (∈-deduplicate⁺ (≡-setoid _) _≟_ random-lemma (var[v]⊆p⇒v∈vars[p] sp⊆p))
    where random-lemma : ∀ {a} {A : Set a} {x y z : A} → z ≡ x → y ≡ x → y ≡ z
          random-lemma refl refl = refl
  build-procedure p (¬ _)      sp⊆p = mk-¬ (build-procedure p _ (⊆-trans (¬ ⊆-refl) sp⊆p))
  build-procedure p (op _ o _) sp⊆p = mk-op o (build-procedure p _ (⊆-trans (opₗ ⊆-refl _) sp⊆p))
                                              (build-procedure p _ (⊆-trans (opᵣ ⊆-refl _) sp⊆p))

from-proposition : {n : ℕ} → ExtendedFormula n → Program n
Program.var-count (from-proposition p) = length (sort (≤-dec-total-order _) ∘′ deduplicate _≟_ $′
                                                proposition-vars-list p)
Program.p         (from-proposition p) = build-procedure p p ⊆-refl
Program.vars      (from-proposition p) = from-list (sort (≤-dec-total-order _) ∘′ deduplicate _≟_ $′
                                                   proposition-vars-list p)
