{-# OPTIONS --safe #-}

open import Effect.Monad using (RawMonad)
open import Function using (_$′_)
open import Level using (0ℓ)
open import Relation.Nullary using (True) renaming (toWitness to to-witness)

open import Data.Char using (Char)
open import Data.Fin using (Fin; fromℕ<)
open import Data.Nat using (ℕ; suc; _<?_)
open import Data.String using (String; _++_) renaming (fromChar to from-Char)

open import Data.List using (List; []; _∷_)
open import Data.List.NonEmpty using (List⁺; _∷_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
import Data.Sum.Effectful.Left as Sumₗ
open import Data.Vec using (Vec; []; _∷_) renaming (fromList to from-list)

open import Proposition.ExtendedProposition.Core using (ExtendedProposition; unary-op; binary-op; var; expr; ¬; ∧; ∨; ⊕; ⇒; ⇔)

module Proposition.ExtendedProposition.Parse where

private
  fromℕ-auto : (n : ℕ) → { True (n <? 26) } → Fin 26
  fromℕ-auto _ {p} = fromℕ< (to-witness p)

  parse-single-char : List (ExtendedProposition 25) → Char → String ⊎ List⁺ (ExtendedProposition 25)
  parse-single-char (t₁ ∷ t₂ ∷ ts) '&' = inj₂ $′ binary-op t₁ ∧ t₂ ∷ ts
  parse-single-char _              '&' = inj₁ $′ "Parsing error: operation & needs two operands."
  parse-single-char (t₁ ∷ t₂ ∷ ts) '|' = inj₂ $′ binary-op t₁ ∨ t₂ ∷ ts
  parse-single-char _              '|' = inj₁ $′ "Parsing error: operation | needs two operands."
  parse-single-char (t₁ ∷ t₂ ∷ ts) '^' = inj₂ $′ binary-op t₁ ⊕ t₂ ∷ ts
  parse-single-char _              '^' = inj₁ $′ "Parsing error: operation ^ needs two operands."
  parse-single-char (t₁ ∷ t₂ ∷ ts) '>' = inj₂ $′ binary-op t₁ ⇒ t₂ ∷ ts
  parse-single-char _              '>' = inj₁ $′ "Parsing error: operation > needs two operands."
  parse-single-char (t₁ ∷ t₂ ∷ ts) '=' = inj₂ $′ binary-op t₁ ⇔ t₂ ∷ ts
  parse-single-char _              '=' = inj₁ $′ "Parsing error: operation = needs two operands."
  parse-single-char (t ∷ ts)       '!' = inj₂ $′ unary-op ¬ t ∷ ts
  parse-single-char _              '!' = inj₁ $′ "Parsing error: operation ! needs one operand."
  parse-single-char ts             'A' = inj₂ $′ var (fromℕ-auto 0)  ∷ ts
  parse-single-char ts             'B' = inj₂ $′ var (fromℕ-auto 1)  ∷ ts
  parse-single-char ts             'C' = inj₂ $′ var (fromℕ-auto 2)  ∷ ts
  parse-single-char ts             'D' = inj₂ $′ var (fromℕ-auto 3)  ∷ ts
  parse-single-char ts             'E' = inj₂ $′ var (fromℕ-auto 4)  ∷ ts
  parse-single-char ts             'F' = inj₂ $′ var (fromℕ-auto 5)  ∷ ts
  parse-single-char ts             'G' = inj₂ $′ var (fromℕ-auto 6)  ∷ ts
  parse-single-char ts             'H' = inj₂ $′ var (fromℕ-auto 7)  ∷ ts
  parse-single-char ts             'I' = inj₂ $′ var (fromℕ-auto 8)  ∷ ts
  parse-single-char ts             'J' = inj₂ $′ var (fromℕ-auto 9)  ∷ ts
  parse-single-char ts             'K' = inj₂ $′ var (fromℕ-auto 10) ∷ ts
  parse-single-char ts             'L' = inj₂ $′ var (fromℕ-auto 11) ∷ ts
  parse-single-char ts             'M' = inj₂ $′ var (fromℕ-auto 12) ∷ ts
  parse-single-char ts             'N' = inj₂ $′ var (fromℕ-auto 13) ∷ ts
  parse-single-char ts             'O' = inj₂ $′ var (fromℕ-auto 14) ∷ ts
  parse-single-char ts             'P' = inj₂ $′ var (fromℕ-auto 15) ∷ ts
  parse-single-char ts             'Q' = inj₂ $′ var (fromℕ-auto 16) ∷ ts
  parse-single-char ts             'R' = inj₂ $′ var (fromℕ-auto 17) ∷ ts
  parse-single-char ts             'S' = inj₂ $′ var (fromℕ-auto 18) ∷ ts
  parse-single-char ts             'T' = inj₂ $′ var (fromℕ-auto 19) ∷ ts
  parse-single-char ts             'U' = inj₂ $′ var (fromℕ-auto 20) ∷ ts
  parse-single-char ts             'V' = inj₂ $′ var (fromℕ-auto 21) ∷ ts
  parse-single-char ts             'W' = inj₂ $′ var (fromℕ-auto 22) ∷ ts
  parse-single-char ts             'X' = inj₂ $′ var (fromℕ-auto 23) ∷ ts
  parse-single-char ts             'Y' = inj₂ $′ var (fromℕ-auto 24) ∷ ts
  parse-single-char ts             'Z' = inj₂ $′ var (fromℕ-auto 25) ∷ ts
  parse-single-char _              c   = inj₁ $′ "Parsing error: unrecognized character: " ++ from-Char c ++ "."

  parse-internal : {n : ℕ} → Vec Char (suc n) → List (ExtendedProposition 25) → String ⊎ (ExtendedProposition 25)
  parse-internal (c ∷ [])       ts with parse-single-char ts c
  ... | inj₁ s           = inj₁ s
  ... | inj₂ (t ∷ [])    = inj₂ t
  ... | inj₂ (_ ∷ _ ∷ _) = inj₁ "Parsing error: several terms remain after parsing."
  parse-internal (c₁ ∷ c₂ ∷ cs) ts = do (t ∷ ts) ← parse-single-char ts c₁
                                        parse-internal (c₂ ∷ cs) (t ∷ ts)
                                     where open Sumₗ String 0ℓ using (monad)
                                           open RawMonad monad using (_>>=_)

parse : List Char → String ⊎ (ExtendedProposition 25)
parse []         = inj₁ "Parsing error: empty string."
parse cs@(_ ∷ _) = parse-internal (from-list cs) []
