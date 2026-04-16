{-# OPTIONS --safe #-}

open import Function using (_$′_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; sym; module ≡-Reasoning)

open import Data.Bool as Bool using (not; _xor_)
open import Data.Bool.Properties using (xor-is-ok)

open import Proposition.Core as P using ()

open import Proposition.ExtendedProposition.Core
     using (¬; ∧; ∨; ⇒; ⇔; ⊕; var; unary-op; binary-op; reduce; ExtendedProposition; rewrite-ops)

module Proposition.ExtendedProposition.Properties where

-- Equality of reductions

Proposition⇔ExtendedProposition : ∀ {n} (ep : ExtendedProposition n) bs → P.reduce (rewrite-ops ep) bs ≡ reduce ep bs
Proposition⇔ExtendedProposition (var _)               bs = refl
Proposition⇔ExtendedProposition (unary-op ¬ ep)       bs = cong not (Proposition⇔ExtendedProposition ep bs)
Proposition⇔ExtendedProposition (binary-op ep₁ ∧ ep₂) bs = cong₂ Bool._∧_
                                                                 (Proposition⇔ExtendedProposition ep₁ bs)
                                                                 (Proposition⇔ExtendedProposition ep₂ bs)
Proposition⇔ExtendedProposition (binary-op ep₁ ∨ ep₂) bs = cong₂ Bool._∨_
                                                                 (Proposition⇔ExtendedProposition ep₁ bs)
                                                                 (Proposition⇔ExtendedProposition ep₂ bs)
Proposition⇔ExtendedProposition (binary-op ep₁ ⊕ ep₂) bs = begin
  P.reduce (rewrite-ops $′ binary-op ep₁ ⊕ ep₂) bs                ≡⟨ sym $′
                                                                     xor-is-ok (P.reduce (rewrite-ops ep₁) bs)
                                                                               (P.reduce (rewrite-ops ep₂) bs) ⟩
  P.reduce (rewrite-ops ep₁) bs xor P.reduce (rewrite-ops ep₂) bs ≡⟨ cong₂ _xor_
                                                                           (Proposition⇔ExtendedProposition ep₁ bs)
                                                                           (Proposition⇔ExtendedProposition ep₂ bs) ⟩
  reduce ep₁ bs xor reduce ep₂ bs                                 ≡⟨⟩
  reduce (binary-op ep₁ ⊕ ep₂) bs                                 ∎
  where open ≡-Reasoning
Proposition⇔ExtendedProposition (binary-op ep₁ ⇒ ep₂) bs = cong₂ Bool._∨_
                                                                 (cong not (Proposition⇔ExtendedProposition ep₁ bs))
                                                                 (Proposition⇔ExtendedProposition ep₂ bs)
Proposition⇔ExtendedProposition (binary-op ep₁ ⇔ ep₂) bs =
  cong₂ Bool._∧_
        (cong₂ Bool._∨_
               (cong not $′ Proposition⇔ExtendedProposition ep₁ bs)
               (Proposition⇔ExtendedProposition ep₂ bs))
        (cong₂ Bool._∨_
               (cong not $′ Proposition⇔ExtendedProposition ep₂ bs)
               (Proposition⇔ExtendedProposition ep₁ bs))
