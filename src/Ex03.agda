{-# OPTIONS --guardedness #-}

open import Level using (0ℓ)

open import Function using (id; _$′_; _∘′_; _|>′_)
open import Effect.Monad using (RawMonad)

open import Data.Bool as Bool using (Bool; true; false)
open import Data.Bool.Show using (show)
open import Data.Char using (Char)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Unit.Polymorphic using (tt)
open import Data.String using (String; _++_) renaming (fromChar to from-char; toList to str-to-list)

open import Data.List using (List; []; _∷_; map; foldl; intersperse)
open import Data.List.NonEmpty using (List⁺; _∷_)
open import Data.Sum using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Sum.Effectful.Left String 0ℓ as Sumₗ
open import Data.Vec using (Vec; []; _∷_) renaming (fromList to from-list)

open import IO using (Main; run) renaming (putStrLn to put-str-ln)
open import System.Environment using () renaming (getArgs to get-args)

module Ex03 where

data Op₂ : Set where
  ∧ : Op₂
  ∨ : Op₂
  ⊕ : Op₂
  ⇒ : Op₂
  ⇔ : Op₂

data Op₁ : Set where
  ¬ : Op₁

interleaved mutual
  data ExtendedProposition : Set

  data Expr : Set where
    unary  :                       Op₁ → ExtendedProposition → Expr
    binary : ExtendedProposition → Op₂ → ExtendedProposition → Expr

  data ExtendedProposition where
    sub-expr : Expr → ExtendedProposition
    bool     : Bool → ExtendedProposition

parse : List Char → String ⊎ ExtendedProposition
parse []       = inj₁ $′ "Empty string"
parse (c ∷ cs) = internal-parse (c ∷ from-list cs) []
  where
    parse-single-char : Char → List ExtendedProposition → String ⊎ List⁺ ExtendedProposition
    parse-single-char '0' ps             = inj₂ $′ bool false ∷ ps
    parse-single-char '1' ps             = inj₂ $′ bool true  ∷ ps
    parse-single-char '!' (p ∷ ps)       = inj₂ $′ sub-expr (unary ¬ p) ∷ ps
    parse-single-char '&' (p₁ ∷ p₂ ∷ ps) = inj₂ $′ sub-expr (binary p₁ ∧ p₂) ∷ ps
    parse-single-char '|' (p₁ ∷ p₂ ∷ ps) = inj₂ $′ sub-expr (binary p₁ ∨ p₂) ∷ ps
    parse-single-char '^' (p₁ ∷ p₂ ∷ ps) = inj₂ $′ sub-expr (binary p₁ ⊕ p₂) ∷ ps
    parse-single-char '>' (p₁ ∷ p₂ ∷ ps) = inj₂ $′ sub-expr (binary p₁ ⇒ p₂) ∷ ps
    parse-single-char '=' (p₁ ∷ p₂ ∷ ps) = inj₂ $′ sub-expr (binary p₁ ⇔ p₂) ∷ ps
    parse-single-char c   _              = inj₁ $′ "Invalid formula: " ++ from-char c ++ " needs more operands"

    internal-parse : {n : ℕ} → Vec Char (suc n) → List ExtendedProposition → String ⊎ ExtendedProposition
    internal-parse {zero} (c ∷ [])  ps with parse-single-char c ps
    ... | inj₁ s                = inj₁ s
    ... | inj₂ (p ∷ [])         = inj₂ p
    ... | inj₂ (p ∷ ps@(_ ∷ _)) = inj₁ $′ "Invalid formula: there are still terms but no more operations to run on them"
    internal-parse {suc _} (c ∷ cs) ps = do (p ∷ ps) ← parse-single-char c ps
                                            internal-parse cs (p ∷ ps)
                                         where open RawMonad Sumₗ.monad using (_>>=_)

reduce : ExtendedProposition → Bool
reduce (bool b)                    = b
reduce (sub-expr (unary ¬ p))      = Bool.not (reduce p)
reduce (sub-expr (binary p₁ ∧ p₂)) = (reduce p₁) Bool.∧ (reduce p₂)
reduce (sub-expr (binary p₁ ∨ p₂)) = (reduce p₁) Bool.∨ (reduce p₂)
reduce (sub-expr (binary p₁ ⊕ p₂)) = (reduce p₁) Bool.xor (reduce p₂)
reduce (sub-expr (binary p₁ ⇒ p₂)) = do let b₁ = reduce p₁
                                        let b₂ = reduce p₂
                                        (Bool.not b₁) Bool.∨ b₂
reduce (sub-expr (binary p₁ ⇔ p₂)) = do let b₁ = reduce p₁
                                        let b₂ = reduce p₂
                                        (b₁ Bool.∧ b₂) Bool.∨ ((Bool.not b₁) Bool.∧ (Bool.not b₂))

main : Main
main = run do args ← get-args
              args |>′ map (put-str-ln ∘′ [ id , show ∘′ reduce ]′ ∘′ parse ∘′ str-to-list)
                   |>′ intersperse (put-str-ln "")
                   |>′ foldl _>>_ (pure tt)
       where open import IO using (_>>=_; _>>_; pure)
