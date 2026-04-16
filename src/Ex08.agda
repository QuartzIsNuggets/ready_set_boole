{-# OPTIONS --guardedness #-}

open import Level using (0ℓ)

open import Effect.Applicative using (RawApplicative)
open import Function using (_∘′_; _|>′_)

open import Data.Char using (_≟_)
open import Data.Integer as ℤ using (ℤ)
open import Data.Integer.Show using (show)
open import Data.String as String
                        using (String; unwords; between)
                        renaming (toList to to-list; fromChar to from-char)
open import Data.Unit.Polymorphic using (tt)

open import Data.List as List using (List; []; _∷_; [_]; map; foldl; deduplicate) renaming (wordsBy to words-by)
open import Data.List.Effectful using (module TraversableA)
open TraversableA using (mapA)
open import Data.Sum using ([_,_]′)
open import Data.Sum.Effectful.Left as Sumₗ using ()

open import IO using (Main; run) renaming (putStrLn to put-str-ln)
open import System.Environment using () renaming (getArgs to get-args)

open import Numbers using (ℤParseError; ℕ-parse-error; empty-string; digit-parse-error; not-in-base; parse-ℤ)
open Sumₗ ℤParseError 0ℓ using (applicative)

module Ex08 where

𝒫 : List ℤ → List (List ℤ)
𝒫 []       = [ [] ]
𝒫 (i ∷ is) = 𝒫 is List.++ map (i ∷_) (𝒫 is)

show-𝒫 : List (List ℤ) → String
show-𝒫 = unwords ∘′ map (between "{" "}" ∘′ String.intersperse ", " ∘′ map show)

show-err : ℤParseError → String
show-err (ℕ-parse-error empty-string)                        = "The given string is empty; expected a list of integers"
show-err (ℕ-parse-error (digit-parse-error (not-in-base c))) = from-char c String.++ " is not a base 10 digit"

main : Main
main = run do args ← get-args
              args |>′ map (put-str-ln ∘′
                           [ show-err , show-𝒫 ∘′ 𝒫 ∘′ deduplicate ℤ._≟_ ]′ ∘′
                           mapA applicative (parse-ℤ 10) ∘′
                           words-by (' ' ≟_) ∘′
                           to-list)
                   |>′ List.intersperse (put-str-ln "")
                   |>′ foldl _>>_ (pure tt)
           where open import IO using (_>>=_; _>>_; pure)
