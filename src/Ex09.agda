{-# OPTIONS --guardedness #-}

open import Algebra using (Op₂)
open import Effect.Monad using (RawMonad)
open import Function using (id; flip′; _$′_; _∘′_; _|>′_; _-⟪_⟫-_; _-⟪_∣; ∣_⟫-_; _-⟨_∣)
open import Level using (0ℓ)
open import Relation.Binary using (tri<; tri≈; tri>)

open import Data.Bool using (true; false)
open import Data.Char using (_≟_)
open import Data.Fin using (zero; suc)
open import Data.Nat using (ℕ; suc)
open import Data.Nat.Show as ℕ using ()
open import Data.Nat.Properties using (<-cmp; <⇒≤)
open import Data.Integer using (ℤ)
open import Data.Integer.Show as ℤ using ()
open import Data.Integer.Properties using (<-strictTotalOrder)
open import Data.String using (String; _++_; between; intersperse) renaming (toList to to-list; fromChar to from-char)

open import Data.List as List using (List; []; _∷_; length; lookup) renaming (wordsBy to words-by)
open import Data.List.Effectful using (module TraversableA)
open import Data.List.NonEmpty using (_∷_; foldr₁)
open import Data.Product using (Σ-syntax; _,_; _×_; uncurry; assocˡ)
open import Data.Sum as Sum using (inj₁; inj₂; [_,_]′)
open import Data.Sum.Effectful.Left as Sumₗ using ()
open Sumₗ String 0ℓ using (Sumₗ)
open import Data.Tree.AVL.Sets <-strictTotalOrder
     using (⟨Set⟩; empty; insert; member; foldr; union; intersection)
     renaming (fromList to from-list)

open import IO using (Main; run) renaming (putStrLn to put-str-ln)
open import System.Environment using () renaming (getArgs to get-args)

open import Numbers using (not-in-base; empty-string; digit-parse-error; ℤParseError; ℕ-parse-error; parse-ℤ)

open import Proposition.ExtendedProposition
     using (¬; ExtendedProposition; var; unary-op; binary-op; ⌈_⌉; parse; lift)
     renaming (Op₂ to O₂)
open import Proposition.ExtendedProposition.Membership using (⊆-refl; compress)

module Ex09 where

show-err : ℤParseError → String
show-err (ℕ-parse-error empty-string)                        = "Parsing error: a set is given as an empty string"
show-err (ℕ-parse-error (digit-parse-error (not-in-base c))) =
  "Parsing error: " ++ from-char c ++ " is not a base 10 digit"

show-set : ⟨Set⟩ → String
show-set = between "{" "}" ∘′ intersperse " " ∘′ foldr (ℤ.show -⟨ _∷_ ∣) []

compress-formula : {m : ℕ} → (n : ℕ) → ExtendedProposition m → Sumₗ (ExtendedProposition n)
compress-formula {m} n formula with <-cmp n ⌈ formula ⌉
... | tri< n<⌈f⌉ _ _               = inj₁ $′ "Expected " ++ ℕ.show (suc ⌈ formula ⌉) ++ " sets, got " ++ ℕ.show (suc n)
... | tri≈ _ n≈⌈f⌉ _ rewrite n≈⌈f⌉ = inj₂ $′ compress formula formula ⊆-refl
... | tri> _ _ n>⌈f⌉               = inj₂ $′ lift (compress formula formula ⊆-refl) (<⇒≤ n>⌈f⌉)

align-formula-to-sets : {n : ℕ} → Sumₗ (ExtendedProposition n) → Sumₗ ⟨Set⟩ → Sumₗ (List ⟨Set⟩) →
                        Sumₗ (⟨Set⟩ × Σ[ sets ∈ List ⟨Set⟩ ] ExtendedProposition (length sets))
align-formula-to-sets formula set sets = do formula ← formula
                                            set ← set
                                            sets ← sets
                                            formula ← compress-formula (length sets) formula
                                            pure $′ set , sets , formula
                                         where open Sumₗ String 0ℓ using (monad)
                                               open RawMonad monad using (pure; _>>=_)

infixr -2 _∪_
_∪_ : Op₂ ⟨Set⟩
_∪_ = union

infixr 0 _∩_
_∩_ : Op₂ ⟨Set⟩
_∩_ = intersection

infix 3 ¬_within_
¬_within_ : Op₂ ⟨Set⟩
¬ A within Ω = foldr selector empty Ω
               where selector : ℤ → ⟨Set⟩ → ⟨Set⟩
                     selector i rec with member i A
                     ... | true  = rec
                     ... | false = insert i rec

infixr -1 _⊕_
_⊕_ : Op₂ ⟨Set⟩
_⊕_ = _∩_ -⟪ ¬_within_ ⟫- _∪_

infixr 2 _⇒_
_⇒_ : Op₂ ⟨Set⟩
_⇒_ = (∣ ¬_within_ ⟫- _∪_) -⟪ _∪_ ∣

infixr 1 _⇔_
_⇔_ : Op₂ ⟨Set⟩
_⇔_ = _⇒_ -⟪ _∩_ ⟫- flip′ _⇒_

reduce-in : (set : ⟨Set⟩) → (sets : List ⟨Set⟩) → ExtendedProposition (length sets) → ⟨Set⟩ → ⟨Set⟩
reduce-in set sets (var zero)             Ω = set
reduce-in set sets (var (suc v))          Ω = lookup sets v
reduce-in set sets (unary-op ¬ f)         Ω = ¬ reduce-in set sets f Ω within Ω
reduce-in set sets (binary-op f₁ O₂.∧ f₂) Ω = reduce-in set sets f₁ Ω ∩ reduce-in set sets f₂ Ω
reduce-in set sets (binary-op f₁ O₂.∨ f₂) Ω = reduce-in set sets f₁ Ω ∪ reduce-in set sets f₂ Ω
reduce-in set sets (binary-op f₁ O₂.⊕ f₂) Ω = reduce-in set sets f₁ Ω ⊕ reduce-in set sets f₂ Ω
reduce-in set sets (binary-op f₁ O₂.⇒ f₂) Ω = reduce-in set sets f₁ Ω ⇒ reduce-in set sets f₂ Ω
reduce-in set sets (binary-op f₁ O₂.⇔ f₂) Ω = reduce-in set sets f₁ Ω ⇔ reduce-in set sets f₂ Ω

reduce : (set : ⟨Set⟩) → (sets : List ⟨Set⟩) → ExtendedProposition (length sets) → ⟨Set⟩
reduce set sets formula = reduce-in set sets formula (foldr₁ union (set ∷ sets))

main : Main
main = run do formula ∷ set ∷ sets ← get-args
                where formula ∷ [] → put-str-ln "Argument error: no set provided"
                      []           → put-str-ln "Argument error: no formula provided"
              let f = parse ∘′ to-list $′ formula
              let set = set |>′ mapA (parse-ℤ 10) ∘′ words-by (' ' ≟_) ∘′ to-list
                            |>′ Sum.map show-err from-list
              let sets = sets |>′ mapA (mapA (parse-ℤ 10) ∘′ words-by (' ' ≟_) ∘′ to-list)
                              |>′ Sum.map show-err (List.map from-list)
              put-str-ln $′ [ id , show-set ∘′ uncurry (uncurry reduce) ∘′ assocˡ ]′ (align-formula-to-sets f set sets)
       where open import IO using (_>>=_; _>>_)
             open Sumₗ ℤParseError 0ℓ using (applicative)
             open TraversableA applicative using (mapA)
