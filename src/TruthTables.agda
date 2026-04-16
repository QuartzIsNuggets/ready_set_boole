{-# OPTIONS --safe #-}

open import Function using (_$′_; _∘′_; const)
open import Relation.Nullary.Decidable using (yes; no; ⌊_⌋)

open import Data.Bool using (Bool; true; false)
open import Data.Char as Char using () renaming (fromℕ to Char-from-ℕ; toℕ to Char-to-ℕ)
open import Data.Fin as Fin using (Fin) renaming (toℕ to Fin-to-ℕ)
open import Data.Nat using (ℕ; zero; suc; NonZero; _+_; _∸_; _^_; _%_; _≤?_; _<?_)
open import Data.Nat.Properties using (m^n≢0)
open import Data.String using (String; _++_; intersperse) renaming (fromChar to from-Char)

open import Data.Vec using (Vec; map; reverse; tabulate) renaming (toList to to-list)

open import Proposition using (Procedure; Program; mk-program)

module TruthTables where

header : {n o : ℕ} → Vec (Fin (suc o)) n → String
header vs = "| " ++ intersperse " | " (to-list $′ map show-var vs) ++ " | = |\n" ++
            "|" ++ intersperse "|" (to-list ∘′ map (const "---") $′ vs) ++ "|---|"
  where show-var : {o : ℕ} → Fin (suc o) → String
        show-var v with Fin-to-ℕ v <? 26
        ... | yes _ = from-Char ∘′ Char-from-ℕ $′ Char-to-ℕ 'A' + Fin-to-ℕ v
        ... | no  _ = "_"

combination : {var-count : ℕ} → ℕ → Vec Bool var-count
combination {var-count} n = reverse $′ tabulate ith-bit
  where ith-bit : Fin var-count → Bool
        ith-bit i = ⌊ 2 ^ (Fin-to-ℕ i) ≤? n % 2 ^ (Fin-to-ℕ i + 1) ⌋
          where instance
            _ : NonZero (2 ^ (Fin-to-ℕ i + 1))
            _ = m^n≢0 2 (Fin-to-ℕ i + 1)

row : {var-count : ℕ} → Procedure var-count → Vec Bool var-count → String
row p bs = "| " ++ intersperse " | " (to-list $′ map show bs) ++ " | " ++ show (p bs) ++ " |"
  where show : Bool → String
        show false = "0"
        show true  = "1"

rows : {var-count : ℕ} → Procedure var-count → ℕ → String
rows {var-count} p zero    = row p (combination $′ 2 ^ var-count ∸ suc zero)
rows {var-count} p (suc n) = row p (combination $′ 2 ^ var-count ∸ suc (suc n)) ++ "\n" ++ rows p n

truth-table : {o : ℕ} → Program o → String
truth-table (mk-program var-count p vars) = header vars ++ "\n" ++ rows p (2 ^ var-count ∸ 1)
