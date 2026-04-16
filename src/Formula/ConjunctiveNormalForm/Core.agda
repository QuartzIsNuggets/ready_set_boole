{-# OPTIONS --safe #-}

open import Algebra.Lattice using (BooleanAlgebra)
open import Function using (_$_; _$′_; _∘′_; _|>′_)
open import Level using (Level)
open import Relation.Nullary using (yes; no)

open import Data.Bool using (Bool; true; false; _≟_)
open import Data.Char using () renaming (fromℕ to Char-from-ℕ; toℕ to Char-to-ℕ)
open import Data.Fin using (Fin; zero) renaming (toℕ to Fin-to-ℕ)
open import Data.Nat using (ℕ; zero; suc; _+_; _<?_)

open import Data.Product using (proj₂; _,_; Σ-syntax; -,_)
open import Data.String as String using (String) renaming (fromChar to from-Char)
open import Data.Tree.Binary using (leaf; node)
open import Data.Vec as Vec using (Vec; []; _∷_; lookup; map; foldr₁; [_]; replicate) renaming (updateAt to update-at)

open import DPLL using (Presence; ∉; ∈; ⊕; Registry; DPLL-CNF)
open import Formula.NegationNormalForm as NNF using (NNF; ✓; ¬; ∧; ∨)

module Formula.ConjunctiveNormalForm.Core where

-- Types

data Lit (o : ℕ) : Set where
  ✓ : Fin (suc o) → Lit o
  ¬ : Fin (suc o) → Lit o

Clause : ℕ → Set
Clause o = Σ[ n ∈ ℕ ] Vec (Lit o) (suc n)

CNF : ℕ → Set
CNF o = Σ[ n ∈ ℕ ] Vec (Clause o) (suc n)

infixr 5 _++_
_++_ : ∀ {a} {A : Set a} → Σ[ n ∈ ℕ ] Vec A (suc n) → Σ[ n ∈ ℕ ] Vec A (suc n) → Σ[ n ∈ ℕ ] Vec A (suc n)
_++_ (m , xs₁) (n , xs₂) = m + suc n , xs₁ Vec.++ xs₂

-- Reduction

module Reduce {c ℓ : Level} (boolean-algebra : BooleanAlgebra c ℓ) where
  open BooleanAlgebra boolean-algebra using () renaming (Carrier to A; ¬_ to L¬_; _∧_ to _L∧_; _∨_ to _L∨_)

  lit-value : {o : ℕ} → Vec A (suc o) → Lit o → A
  lit-value bs (✓ i) =        lookup bs i
  lit-value bs (¬ i) = L¬_ $′ lookup bs i

  reduce-clause : {o : ℕ} → Vec A (suc o) → Clause o → A
  reduce-clause bs (_ , ls) = ls |>′ map (lit-value bs)
                                 |>′ foldr₁ _L∨_

  reduce : {o : ℕ} → CNF o → Vec A (suc o) → A
  reduce (_ , cnf) bs = cnf |>′ map (reduce-clause bs)
                            |>′ foldr₁ _L∧_

-- Conversion from NNF to CNF

distribute-∨-left : {n o : ℕ} → Vec (Clause o) n → (Clause o) → Vec (Clause o) n
distribute-∨-left []       nc = []
distribute-∨-left (c ∷ cs) nc = (nc ++ c) ∷ distribute-∨-left cs nc

distribute-∨ : {o : ℕ} → CNF o → CNF o → CNF o
distribute-∨ (zero  , c₁ ∷ [])  (_ , cs₂) =  -, distribute-∨-left cs₂ c₁
distribute-∨ (suc m , c₁ ∷ cs₁) (n , cs₂) = (-, distribute-∨-left cs₂ c₁) ++ distribute-∨ (m , cs₁) (n , cs₂)

convert-Lit : {o : ℕ} → NNF.Lit o → Lit o
convert-Lit (✓ v) = ✓ v
convert-Lit (¬ v) = ¬ v

to-cnf : {o : ℕ} → NNF o → CNF o
to-cnf (leaf l)           = zero , [ zero , [ convert-Lit l ] ]
to-cnf (node nnf₁ ∧ nnf₂) = to-cnf nnf₁ ++ to-cnf nnf₂
to-cnf (node nnf₁ ∨ nnf₂) = distribute-∨ (to-cnf nnf₁) (to-cnf nnf₂)

-- Conversion from CNF to DPLL-CNF

update-entry : Bool → Presence → Presence
update-entry b ∉     = ∈ b
update-entry b (∈ p) with b ≟ p
... | yes _ = ∈ p
... | no  _ = ⊕
update-entry b ⊕     = ⊕

read-clause : {o : ℕ} → Clause o → Vec (Registry (suc zero)) (suc o)
read-clause {o} (zero  , ✓ i ∷ []) = update-at (replicate (suc o) [ ∉ ]) i
                                               (λ as → update-at as zero (update-entry true))
read-clause {o} (zero  , ¬ i ∷ []) = update-at (replicate (suc o) [ ∉ ]) i
                                               (λ as → update-at as zero (update-entry false))
read-clause     (suc n , ✓ i ∷ ls) = update-at (read-clause (n , ls))    i
                                               (λ as → update-at as zero (update-entry true))
read-clause     (suc n , ¬ i ∷ ls) = update-at (read-clause (n , ls))    i
                                               (λ as → update-at as zero (update-entry false))

add-clause : {n o : ℕ} → Vec (Registry n) (suc o) → (Clause o) → Vec (Registry (suc n)) (suc o)
add-clause rs (zero  , ✓ i ∷ []) = update-at (Vec.map (∉ ∷_) rs)      i (λ as → update-at as zero (update-entry true))
add-clause rs (zero  , ¬ i ∷ []) = update-at (Vec.map (∉ ∷_) rs)      i (λ as → update-at as zero (update-entry false))
add-clause rs (suc n , ✓ i ∷ ls) = update-at (add-clause rs (n , ls)) i (λ as → update-at as zero (update-entry true))
add-clause rs (suc n , ¬ i ∷ ls) = update-at (add-clause rs (n , ls)) i (λ as → update-at as zero (update-entry false))

to-dpll-cnf : {o : ℕ} → CNF o → DPLL-CNF o
to-dpll-cnf (zero  , c ∷ []) = -, read-clause c
to-dpll-cnf (suc n , c ∷ cs) = -, add-clause (proj₂ $ to-dpll-cnf (n , cs)) c

-- Showing

private
  show-var : {o : ℕ} → Fin (suc o) → String
  show-var v with Fin-to-ℕ v <? 26
  ... | yes _ = from-Char ∘′ Char-from-ℕ $′ Char-to-ℕ 'A' + Fin-to-ℕ v
  ... | no  _ = "_"

  show-Lit : {o : ℕ} → Lit o → String
  show-Lit (✓ v) = show-var v
  show-Lit (¬ v) = show-var v String.++ "!"

  show-clause : {o : ℕ} → Clause o → String
  show-clause (zero  , l ∷ []) = show-Lit l
  show-clause (suc n , l ∷ ls) = show-clause (n , ls) String.++ show-Lit l String.++ "|"

show : {o : ℕ} → CNF o → String
show (zero  , c ∷ []) = show-clause c
show (suc n , c ∷ cs) = show (n , cs) String.++ show-clause c String.++ "&"
