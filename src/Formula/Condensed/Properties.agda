{-# OPTIONS --safe #-}

open import Algebra.Lattice using (BooleanAlgebra)
open import Function using (_$′_)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂)

open import Formula.Condensed.Core as CF
     using (¬; ∧; ∨; ⇒; ⇔; ⊕; var; unary-op; binary-op; CondensedFormula; rewrite-ops)

module Formula.Condensed.Properties where

-- Equality of reductions

module _ {c ℓ : Level} (boolean-algebra : BooleanAlgebra c ℓ) where
  open BooleanAlgebra boolean-algebra using () renaming (Carrier to A; ¬_ to L¬_; _∧_ to _L∧_; _∨_ to _L∨_)
  open CF.Reduce boolean-algebra using (reduce)
  module EF where
    open import Formula.Extended.Core using (module Reduce)
    open Reduce boolean-algebra using (reduce) public

  ExtendedFormula⇔CondensedFormula : ∀ {n} (ep : CondensedFormula n) bs →
                                     EF.reduce (rewrite-ops ep) bs ≡ reduce ep bs
  ExtendedFormula⇔CondensedFormula (var _)               bs = refl
  ExtendedFormula⇔CondensedFormula (unary-op ¬ ep)       bs = cong L¬_ (ExtendedFormula⇔CondensedFormula ep bs)
  ExtendedFormula⇔CondensedFormula (binary-op ep₁ ∧ ep₂) bs = cong₂ _L∧_
                                                                    (ExtendedFormula⇔CondensedFormula ep₁ bs)
                                                                    (ExtendedFormula⇔CondensedFormula ep₂ bs)
  ExtendedFormula⇔CondensedFormula (binary-op ep₁ ∨ ep₂) bs = cong₂ _L∨_
                                                                    (ExtendedFormula⇔CondensedFormula ep₁ bs)
                                                                    (ExtendedFormula⇔CondensedFormula ep₂ bs)
  ExtendedFormula⇔CondensedFormula (binary-op ep₁ ⊕ ep₂) bs =
    cong₂ _L∧_
          (cong₂ _L∨_ (ExtendedFormula⇔CondensedFormula ep₁ bs) (ExtendedFormula⇔CondensedFormula ep₂ bs))
          (cong L¬_ (cong₂ _L∧_ (ExtendedFormula⇔CondensedFormula ep₁ bs) (ExtendedFormula⇔CondensedFormula ep₂ bs)))
  ExtendedFormula⇔CondensedFormula (binary-op ep₁ ⇒ ep₂) bs = cong₂ _L∨_
                                                                    (cong L¬_ (ExtendedFormula⇔CondensedFormula ep₁ bs))
                                                                    (ExtendedFormula⇔CondensedFormula ep₂ bs)
  ExtendedFormula⇔CondensedFormula (binary-op ep₁ ⇔ ep₂) bs =
    cong₂ _L∧_
          (cong₂ _L∨_
                 (cong L¬_ $′ ExtendedFormula⇔CondensedFormula ep₁ bs)
                 (ExtendedFormula⇔CondensedFormula ep₂ bs))
          (cong₂ _L∨_
                 (cong L¬_ $′ ExtendedFormula⇔CondensedFormula ep₂ bs)
                 (ExtendedFormula⇔CondensedFormula ep₁ bs))
