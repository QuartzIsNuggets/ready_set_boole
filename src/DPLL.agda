{-# OPTIONS --safe #-}

open import Function using (_∘_; _$′_; _∘′_; _-⟨_∣)
open import Relation.Nullary using (yes; no; ⌊_⌋)

open import Data.Bool using (Bool; true; false; _∨_; _∧_; _≟_)
open import Data.Nat using (ℕ; zero; suc)

open import Data.Maybe as Maybe using (Maybe; just; nothing; _<∣>_; when)
open import Data.Product as Product using (_,_; Σ-syntax; -,_; uncurry)
open import Data.Vec as Vec using (Vec; []; _∷_; [_]; head; tail; zip; foldr₁; replicate; countᵇ)

module DPLL where

-- Types ; another version of CNF on which running DPLL is much more natural

-- The presence of a variable in a clause : either not there, positive or negative, or both.
data Presence : Set where
  ∉ :        Presence
  ∈ : Bool → Presence
  ⊕ :        Presence

apply : Bool → Presence → Bool
apply _ ∉     = false
apply b (∈ p) = ⌊ b ≟ p ⌋
apply _ ⊕     = true

sat : Presence → Bool
sat ∉     = false
sat (∈ _) = true
sat ⊕     = true

-- The presence of a variable in all clauses
Registry : ℕ → Set
Registry = Vec Presence

-- A CNF representation that's inductive on variables at the outermost level, where (suc n) is the number of clauses
DPLL-CNF : ℕ → Set
DPLL-CNF m = Σ[ n ∈ ℕ ] Vec (Registry (suc n)) (suc m)

-- The algorithm

update-clause : {m n : ℕ} → Vec (Registry (suc n)) (suc m) → Registry (suc n) → Bool →
                Maybe (Σ[ n ∈ ℕ ] Vec (Registry n) (suc m))
update-clause rs (∉   ∷ [])         _ = just $′ -, rs
update-clause rs (∈ p ∷ [])         b with p ≟ b
... | yes _ = just $′ -, Vec.map tail rs
... | no  _ with countᵇ (sat ∘′ head) rs
... | zero  = nothing
... | suc _ = just $′ -, rs
update-clause rs (⊕   ∷ [])         _ = just $′ -, Vec.map tail rs
update-clause rs (∉   ∷ ps@(_ ∷ _)) b = Maybe.map (Product.map suc (Vec.map (uncurry $′ head -⟨ _∷_ ∣) ∘ zip rs))
                                                  (update-clause (Vec.map tail rs) ps b)
update-clause rs (∈ p ∷ ps@(_ ∷ _)) b with p ≟ b
... | yes _ = update-clause (Vec.map tail rs) ps b
... | no  _ with countᵇ (sat ∘′ head) rs
... | zero  = nothing
... | suc _ = Maybe.map (Product.map suc (Vec.map (uncurry $′ head -⟨ _∷_ ∣) ∘ zip rs))
                        (update-clause (Vec.map tail rs) ps b)
update-clause rs (⊕   ∷ ps@(_ ∷ _)) b = update-clause (Vec.map tail rs) ps b

process-variables : {m n : ℕ} → Vec (Registry (suc n)) (suc m) → Maybe (Vec Bool (suc m))
process-variables (v ∷ [])         = when (foldr₁ _∧_ ∘′ Vec.map (apply true)  $′ v) [ true ]  <∣>
                                     when (foldr₁ _∧_ ∘′ Vec.map (apply false) $′ v) [ false ]
process-variables (v ∷ vs@(_ ∷ _)) with update-clause vs v true | update-clause vs v false
... | just (0     , _)   | just (0     , _)   = just (true  ∷ replicate _ true)
... | just (0     , _)   | just (suc _ , rsf) = just (true  ∷ replicate _ true)
... | just (0     , _)   | nothing            = just (true  ∷ replicate _ true)
... | just (suc _ , rst) | just (0     , _)   = just (false ∷ replicate _ true)
... | just (suc _ , rst) | just (suc _ , rsf) = Maybe.map (true ∷_)  (process-variables rst) <∣>
                                                Maybe.map (false ∷_) (process-variables rsf)
... | just (suc _ , rst) | nothing            = Maybe.map (true ∷_) (process-variables rst)
... | nothing            | just (0     , _)   = just (false ∷ replicate _ true)
... | nothing            | just (suc _ , rsf) = Maybe.map (false ∷_) (process-variables rsf)
... | nothing            | nothing            = nothing

dpll : {m : ℕ} → DPLL-CNF m → Maybe (Vec Bool (suc m))
dpll (_ , rs) = process-variables rs
