{-# OPTIONS --guardedness #-}

open import Function using (_∘_; _$′_; _∘′_; _|>′_; id)

open import Data.Bool using (Bool)
open import Data.Bool.Show using (show)
open import Data.Char as Char using (fromℕ)
open import Data.Fin as Fin using (Fin)
open import Data.Nat using (ℕ; suc; _+_)
open import Data.Unit.Polymorphic using (tt)
open import Data.String as String using (String; _++_; fromChar; unwords)

open import Data.List using (map; foldl; take; intersperse)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (proj₂; Σ-syntax; map₂; uncurry)
open import Data.Sum using ([_,_]′)
open import Data.Vec as Vec using (Vec; zip) renaming (allFin to all-fin)

open import IO using (Main; run) renaming (putStrLn to put-str-ln)
open import System.Environment using () renaming (getArgs to get-args)

open import DPLL using (dpll)
open import Proposition.ExtendedProposition using (ExtendedProposition; parse)
open import Tseytin using (tseytin)

module Ex07 where

dpll-pipeline : {n : ℕ} → ExtendedProposition n → Σ[ m ∈ ℕ ] Maybe (Vec Bool (suc m))
dpll-pipeline = map₂ dpll ∘ tseytin

show-var : {n : ℕ} → Bool → Fin n → String
show-var b i = (fromChar ∘′ fromℕ $′ Char.toℕ 'A' + Fin.toℕ i) ++ "=" ++ show b

show-sat : {n : ℕ} → Maybe (Vec Bool n) → String
show-sat (just bs) = "Formula is satisfiable with assignement: " ++
                     (unwords ∘′ map (uncurry show-var) ∘′ take 26 ∘′ Vec.toList $′ (zip bs (all-fin _)))
show-sat nothing   = "Formula is not satifiable."

main : Main
main = run do args ← get-args
              args |>′ map (put-str-ln ∘′ [ id , show-sat ∘ proj₂ ∘ dpll-pipeline ]′ ∘′ parse ∘′ String.toList)
                   |>′ intersperse (put-str-ln "")
                   |>′ foldl _>>_ (pure tt)
       where open import IO using (_>>=_; _>>_; pure)
