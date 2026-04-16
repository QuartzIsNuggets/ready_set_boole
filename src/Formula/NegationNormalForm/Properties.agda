{-# OPTIONS --safe #-}

open import Algebra.Lattice using (BooleanAlgebra)
open import Level using (Level)
open import Relation.Binary.Reasoning.Setoid as ≈-Reasoning using ()

open import Data.Nat using (ℕ; suc)

open import Data.Vec using (Vec)

open import Formula.Extended.Core using (ExtendedFormula; var; op; ¬; _∧_; _∨_)
open import Formula.NegationNormalForm.Core as NNF using (to-nnf; push-¬-down)

module Formula.NegationNormalForm.Properties where

-- Equality of reductions

module _ {c ℓ : Level} (boolean-algebra : BooleanAlgebra c ℓ) where
  open BooleanAlgebra boolean-algebra renaming (Carrier to A; ¬_ to L¬_; _∧_ to _L∧_; _∨_ to _L∨_)
  open import Algebra.Lattice.Properties.BooleanAlgebra boolean-algebra using (¬-involutive; deMorgan₁; deMorgan₂)
  open NNF.Reduce boolean-algebra using (reduce)
  module EF where
    open import Formula.Extended.Core using (module Reduce)
    open Reduce boolean-algebra using (reduce) public

  interleaved mutual
    ExtendedFormula⇔NNF          : ∀ {n : ℕ} (p : ExtendedFormula n) (bs : Vec A (suc n)) →
                                   EF.reduce p bs ≈ reduce (to-nnf p) bs
    ¬ExtendedFormula⇔push-¬-down : ∀ {n : ℕ} (p : ExtendedFormula n) (bs : Vec A (suc n)) →
                                   L¬ (EF.reduce  p bs) ≈ reduce  (push-¬-down p) bs

    ExtendedFormula⇔NNF (var _)   bs = refl
    ExtendedFormula⇔NNF (¬ p)     bs = ¬ExtendedFormula⇔push-¬-down p bs
    ExtendedFormula⇔NNF (p₁ ∧ p₂) bs = ∧-cong (ExtendedFormula⇔NNF p₁ bs) (ExtendedFormula⇔NNF p₂ bs)
    ExtendedFormula⇔NNF (p₁ ∨ p₂) bs = ∨-cong (ExtendedFormula⇔NNF p₁ bs) (ExtendedFormula⇔NNF p₂ bs)

    ¬ExtendedFormula⇔push-¬-down (var _)   bs = refl
    ¬ExtendedFormula⇔push-¬-down (¬ p)     bs = begin
      L¬ (L¬ (EF.reduce p bs)) ≈⟨ ¬-involutive (EF.reduce p bs) ⟩
      EF.reduce p bs           ≈⟨ ExtendedFormula⇔NNF p bs ⟩
      reduce (to-nnf p) bs   ∎
      where open ≈-Reasoning setoid
    ¬ExtendedFormula⇔push-¬-down (p₁ ∧ p₂) bs = begin
      L¬ (EF.reduce p₁ bs L∧ EF.reduce  p₂ bs)                     ≈⟨ deMorgan₁ (EF.reduce p₁ bs) (EF.reduce p₂ bs) ⟩
      L¬ (EF.reduce p₁ bs) L∨ L¬ (EF.reduce p₂ bs)                 ≈⟨ ∨-cong (¬ExtendedFormula⇔push-¬-down p₁ bs)
                                                                         (¬ExtendedFormula⇔push-¬-down p₂ bs) ⟩
      reduce (push-¬-down p₁) bs L∨ reduce (push-¬-down p₂) bs ∎
      where open ≈-Reasoning setoid
    ¬ExtendedFormula⇔push-¬-down (p₁ ∨ p₂) bs = begin
      L¬ (EF.reduce p₁ bs L∨ EF.reduce p₂ bs)                      ≈⟨ deMorgan₂ (EF.reduce p₁ bs) (EF.reduce p₂ bs) ⟩
      L¬ (EF.reduce p₁ bs) L∧ L¬ (EF.reduce p₂ bs)                 ≈⟨ ∧-cong (¬ExtendedFormula⇔push-¬-down p₁ bs)
                                                                         (¬ExtendedFormula⇔push-¬-down p₂ bs) ⟩
      reduce (push-¬-down p₁) bs L∧ reduce (push-¬-down p₂) bs ∎
      where open ≈-Reasoning setoid
