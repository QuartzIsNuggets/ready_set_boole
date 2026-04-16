{-# OPTIONS --guardedness #-}

open import Function using (_∘′_; _|>′_; id)

open import Data.Unit.Polymorphic using (tt)
open import Data.String using () renaming (toList to to-list)

open import Data.List using (map; foldl; intersperse)
open import Data.Sum using ([_,_]′)

open import IO using (Main; run) renaming (putStrLn to put-str-ln)
open import System.Environment using () renaming (getArgs to get-args)

open import Proposition.ExtendedProposition using (parse; rewrite-ops)
open import Proposition.ConjunctiveNormalForm using (to-cnf; show)
open import Proposition.NegationNormalForm using (to-nnf)

module Ex06 where

main : Main
main = run do args ← get-args
              args |>′ map (put-str-ln ∘′ [ id , show ∘′ to-cnf ∘′ to-nnf ∘′ rewrite-ops ]′ ∘′ parse ∘′ to-list)
                   |>′ intersperse (put-str-ln "")
                   |>′ foldl _>>_ (pure tt)
           where open import IO using (_>>=_; _>>_; pure)
