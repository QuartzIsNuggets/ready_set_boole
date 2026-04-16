{-# OPTIONS --safe #-}

open import Function using (_$′_; _∘′_; _|>′_; ∣_⟩-_)
open import Relation.Binary.PropositionalEquality using (refl; _≢_; sym)
open import Relation.Nullary using (yes; no)

open import Data.Bool using (true)
open import Data.Fin using (suc; toℕ; fromℕ; _↑ʳ_; inject≤)
open import Data.Nat using (ℕ; suc; _≤_; s≤s; _<_; _+_; _∸_; _<?_)
open import Data.Nat.Properties
     using (≤-refl; <⇒≤; <-trans; module ≤-Reasoning; +-∸-comm; +-∸-assoc; m≤m+n; m≤n+m; m<n⇒m<1+n; m≤n⇒m≤o+n; m∸n+n≡m)

open import Data.List.NonEmpty using (List⁺; _∷⁺_; [_]; map; foldr₁; _⁺++⁺_)
open import Data.Product using (_,_; Σ-syntax; -,_; zip; _×_)
open import Data.Vec using ([]; _∷_; _++_; replicate) renaming (zipWith to zip-with; updateAt to update-at)

open import DPLL using (∉; ∈; DPLL-CNF)
open import Proposition.ExtendedProposition
     using (¬; ⇔; var; expr; unary-op; binary-op; ExtendedProposition; rewrite-ops)
open import Proposition.ConjunctiveNormalForm using (to-cnf; to-dpll-cnf)
open import Proposition.NegationNormalForm using (to-nnf)

module Tseytin where

-- Conversion from ExtendedProposition to DPLL-CNF via Tseytin

-- Lift an ExtendedProposition to o, leaving the value of vars ≤m unchanged and increasing the vars >m by o ∸ n.
--
-- Say in ExProp 10 we have 10, 9, 5 and 2 (in Fin 11). With m=5 and o=12, we would have 12, 11, 5 and 2.
-- This leaves room for vars to be inserted.
--
-- Calling the function with m ≥ n lifts without increasing vars.
lift-upper-vars : (m {n} {o} : ℕ) → n ≤ o → ExtendedProposition n → ExtendedProposition o
lift-upper-vars m {n} {o} n≤o (var v)              with m <? toℕ v
... | yes _ with o∸n↑v ← (suc o ∸ suc n) ↑ʳ v rewrite m∸n+n≡m (s≤s n≤o) = var o∸n↑v
... | no  _ = var $′ inject≤ v (s≤s n≤o)
lift-upper-vars m         n≤o (unary-op ¬ p)       = unary-op ¬ (lift-upper-vars m n≤o p)
lift-upper-vars m         n≤o (binary-op p₁ op p₂) = binary-op (lift-upper-vars m n≤o p₁) op (lift-upper-vars m n≤o p₂)

-- Litfing by a value (instead of targetting a value) without changing any var.
infixr 5 _↑_
_↑_ : {n : ℕ} → (m : ℕ) → ExtendedProposition n → ExtendedProposition (m + n)
_↑_ {n} m p = lift-upper-vars n (m≤n+m n m) p

-- Make an equivalence clause, wrapping a deeper expression in the tree in an equivalence with a fresh variable
wrap-⇔ : {n : ℕ} → ExtendedProposition (suc n) → ExtendedProposition (suc n)
wrap-⇔ {n} p = binary-op (var $′ suc (fromℕ n)) ⇔ p

-- Make the equivalence expressions of each sub-expression
make-clauses : {m : ℕ} → (p : ExtendedProposition m) → (∀ v → p ≢ var v) →
               Σ[ n ∈ ℕ ] List⁺ (ExtendedProposition n) × m < n
make-clauses     (var v)                               p≢var[v] with () ← p≢var[v] v refl
make-clauses {m} (unary-op ¬ v@(var _))                _        = suc m , [ wrap-⇔ (unary-op ¬ (1 ↑ v)) ] , ≤-refl
make-clauses     (unary-op ¬ e@(expr _))               _        = do
  let (n , ps , m<n) = make-clauses e (λ v ())
  let ↑ps = map (1 ↑_) ps
  suc n , wrap-⇔ (unary-op ¬ (1 ↑ (var $′ fromℕ n))) ∷⁺ ↑ps , <-trans m<n ≤-refl
make-clauses     (binary-op v₁@(var _)  o v₂@(var _))  _        = -, [ wrap-⇔ (binary-op (1 ↑ v₁) o (1 ↑ v₂)) ] , ≤-refl
make-clauses {m} (binary-op (var v₁)    o e₂@(expr _)) _        = do
  let (n , ps , m<n) = make-clauses e₂ (λ v ())
  let ↑ps = map (1 ↑_) ps
  suc n , wrap-⇔ (binary-op (var $′ inject≤ v₁ (m≤n⇒m≤o+n 2 m<n)) o (1 ↑ (var $′ fromℕ n))) ∷⁺ ↑ps , m<n⇒m<1+n m<n
make-clauses {m} (binary-op e₁@(expr _) o (var v₂))    _        = do
  let (n , ps , m<n) = make-clauses e₁ (λ v ())
  let ↑ps = map (1 ↑_) ps
  suc n , wrap-⇔ (binary-op (1 ↑ (var $′ fromℕ n)) o (var $′ inject≤ v₂ (m≤n⇒m≤o+n 2 m<n))) ∷⁺ ↑ps , m<n⇒m<1+n m<n
make-clauses {m} (binary-op e₁@(expr _) o e₂@(expr _)) _        = do
  let (n₁ , ps₁ , m<n₁) = make-clauses e₁ (λ v ())
  let (n₂ , ps₂ , m<n₂) = make-clauses e₂ (λ v ())
  let ⊓ps₁ = map (lift-upper-vars (n₁ ∸ m + n₂) (n₁≤n₁∸m+n₂ m<n₁ m<n₂)) ps₁
  let ⊓ps₂ = map (n₁ ∸ m ↑_) ps₂
  let ↑ps₁ = map (1 ↑_) ⊓ps₁
  let ↑ps₂ = map (1 ↑_) ⊓ps₂
  suc (n₁ ∸ m + n₂) ,
    wrap-⇔ (binary-op (1 ↑ (var $′ fromℕ (n₁ ∸ m + n₂))) o (1 ↑ n₁ ∸ m ↑ (var $′ fromℕ n₂))) ∷⁺ (↑ps₁ ⁺++⁺ ↑ps₂) ,
    (m≤suc[n₁∸m+n₂] m<n₁ m<n₂)
  where open ≤-Reasoning
        n₁≤n₁∸m+n₂ : ∀ {n₁} {n₂} → m < n₁ → m < n₂ → n₁ ≤ n₁ ∸ m + n₂
        n₁≤n₁∸m+n₂ {n₁} {n₂} m<n₁ m<n₂ = begin
          n₁            ≤⟨ m≤m+n n₁ (n₂ ∸ m) ⟩
          n₁ + (n₂ ∸ m) ≡⟨ sym $′ +-∸-assoc n₁ (<⇒≤ m<n₂) ⟩
          n₁ + n₂ ∸ m   ≡⟨ +-∸-comm n₂ (<⇒≤ m<n₁) ⟩
          n₁ ∸ m + n₂   ∎
        m≤suc[n₁∸m+n₂] : ∀ {n₁} {n₂} → m < n₁ → m < n₂ → m < suc (n₁ ∸ m + n₂)
        m≤suc[n₁∸m+n₂] {n₁} {n₂} m<n₁ m<n₂ = begin
          suc m             ≤⟨ m<n₁ ⟩
          n₁                ≤⟨ n₁≤n₁∸m+n₂ m<n₁ m<n₂ ⟩
          n₁ ∸ m + n₂       ≤⟨ m≤n+m (n₁ ∸ m + n₂) 1 ⟩
          suc (n₁ ∸ m + n₂) ∎

tseytin : {n : ℕ} → ExtendedProposition n → Σ[ n ∈ ℕ ] DPLL-CNF n
tseytin {n} (var v)    = -, -, update-at (replicate (suc n) (∉ ∷ [])) v (λ _ → ∈ true ∷ [])
tseytin     p@(expr e) with (n , ps , _) ← make-clauses p (λ v ()) =
  n , ((var (fromℕ n) ∷⁺ ps) |>′ map (to-dpll-cnf ∘′ to-cnf ∘′ to-nnf ∘′ rewrite-ops)
                             |>′ foldr₁ (zip (∣ _+_ ⟩- suc) (zip-with _++_)))
