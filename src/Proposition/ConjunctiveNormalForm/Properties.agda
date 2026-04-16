{-# OPTIONS --safe #-}

open import Function using (_$′_)

open import Algebra using (Op₂; Associative)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; module ≡-Reasoning)

open import Data.Bool as Bool using ()
open import Data.Bool.Properties using (∨-assoc; ∧-assoc; ∨-distribʳ-∧; ∨-distribˡ-∧)
open import Data.Nat using (zero; suc)

open import Data.Product using (_,_; proj₂; -,_)
open import Data.Tree.Binary using (leaf; node)
open import Data.Vec as Vec using (Vec; []; _∷_; map; foldr₁)
open import Data.Vec.Properties using (map-++)

open import Proposition.ConjunctiveNormalForm.Core
     using (Clause; _++_; lit-value; reduce-clause; reduce; distribute-∨-left; distribute-∨; to-cnf; CNF)
open import Proposition.NegationNormalForm as NNF using (✓; ¬; ∧; ∨; NNF)

module Proposition.ConjunctiveNormalForm.Properties where

-- Generic

private
  foldr₁-assoc-++ : ∀ {a} {A : Set a} {m n} (xs : Vec A (suc m)) (ys : Vec A (suc n)) (f : Op₂ A) → Associative _≡_ f →
                    f (foldr₁ f xs) (foldr₁ f ys) ≡ foldr₁ f (xs Vec.++ ys)
  foldr₁-assoc-++ (x ∷ [])         (y ∷ [])         _⊕_ _ = refl
  foldr₁-assoc-++ (x ∷ [])         (y ∷ ys@(_ ∷ _)) _⊕_ _ = refl
  foldr₁-assoc-++ (x ∷ xs@(_ ∷ _)) ys               _⊕_ p = begin
    (foldr₁ _⊕_ (x ∷ xs)) ⊕ foldr₁ _⊕_ ys ≡⟨⟩
    (x ⊕ foldr₁ _⊕_ xs) ⊕ foldr₁ _⊕_ ys   ≡⟨ p x (foldr₁ _⊕_ xs) (foldr₁ _⊕_ ys) ⟩
    x ⊕ (foldr₁ _⊕_ xs ⊕ foldr₁ _⊕_ ys)   ≡⟨ cong (x ⊕_) (foldr₁-assoc-++ xs ys _⊕_ p) ⟩
    x ⊕ foldr₁ _⊕_ (xs Vec.++ ys)         ≡⟨⟩
    foldr₁ _⊕_ ((x ∷ xs) Vec.++ ys)       ∎
    where open ≡-Reasoning

-- Reduction

[a]∧[b]≡[a++b] : ∀ {o} (cnf₁ cnf₂ : CNF o) bs → reduce cnf₁ bs Bool.∧ reduce cnf₂ bs ≡ reduce (cnf₁ ++ cnf₂) bs
[a]∧[b]≡[a++b]      (zero  , -  ∷ [])               (_ , (_ ∷ _))    bs = refl
[a]∧[b]≡[a++b] nnf₁@(suc n , c₁ ∷ cs₁@(_ ∷ _)) nnf₂@(_ , (c₂ ∷ cs₂)) bs = begin
  reduce nnf₁ bs Bool.∧ reduce nnf₂ bs
    ≡⟨⟩
  (reduce-clause bs c₁ Bool.∧ reduce (n , cs₁) bs) Bool.∧ reduce nnf₂ bs
    ≡⟨ ∧-assoc (reduce-clause bs c₁) (reduce (n , cs₁) bs) (reduce nnf₂ bs) ⟩
  reduce-clause bs c₁ Bool.∧ (reduce (n , cs₁) bs Bool.∧ reduce nnf₂ bs)
    ≡⟨ cong (reduce-clause bs c₁ Bool.∧_) ([a]∧[b]≡[a++b] (n , cs₁) nnf₂ bs) ⟩
  reduce-clause bs c₁ Bool.∧ reduce ((n , cs₁) ++ nnf₂) bs
    ≡⟨⟩
  reduce (nnf₁ ++ nnf₂) bs
    ∎
  where open ≡-Reasoning

-- Conversion from NNF to CNF

[c]∨[cnf]≡[distribute-∨-left] : ∀ {o} (c : Clause o) {n} (cs : Vec (Clause o) (suc n)) bs →
                                reduce-clause bs c Bool.∨ reduce (n , cs) bs ≡ reduce (n , distribute-∨-left cs c) bs
[c]∨[cnf]≡[distribute-∨-left]   (zero  , _ ∷ [])                 (   (_ , _ ∷ _) ∷ [])         bs = refl
[c]∨[cnf]≡[distribute-∨-left] c@(zero  , l ∷ [])         {suc n} (c₁@(_ , _ ∷ _) ∷ cs@(_ ∷ _)) bs = begin
  reduce-clause bs c Bool.∨ reduce (suc n , (c₁ ∷ cs)) bs
    ≡⟨⟩
  reduce-clause bs c Bool.∨ (reduce-clause bs c₁ Bool.∧ reduce (n , cs) bs)
    ≡⟨ ∨-distribˡ-∧ (reduce-clause bs c) (reduce-clause bs c₁) (reduce (n , cs) bs) ⟩
  (reduce-clause bs c Bool.∨ reduce-clause bs c₁) Bool.∧ (reduce-clause bs c Bool.∨ reduce (n , cs) bs)
    ≡⟨⟩
  reduce-clause bs (c ++ c₁) Bool.∧ (reduce-clause bs c Bool.∨ reduce (n , cs) bs)
    ≡⟨ cong (reduce-clause bs (c ++ c₁) Bool.∧_ ) ([c]∨[cnf]≡[distribute-∨-left] c cs bs) ⟩
  reduce-clause bs (c ++ c₁) Bool.∧ reduce (n , distribute-∨-left cs c) bs
    ≡⟨⟩
  reduce (suc n , (c ++ c₁) ∷ distribute-∨-left cs c) bs
    ≡⟨⟩
  reduce (suc n , distribute-∨-left (c₁ ∷ cs) c) bs
    ∎
  where open ≡-Reasoning
[c]∨[cnf]≡[distribute-∨-left] c@(suc m , l ∷ ls@(_ ∷ _))         cs@(_ ∷ [])                   bs = begin
  reduce-clause bs c Bool.∨ reduce (zero , cs) bs
    ≡⟨⟩
  (lit-value bs l Bool.∨ reduce-clause bs (m , ls)) Bool.∨ reduce (zero , cs) bs
    ≡⟨ ∨-assoc (lit-value bs l) (reduce-clause bs (m , ls)) (reduce (zero , cs) bs) ⟩
  lit-value bs l Bool.∨ reduce-clause bs (m , ls) Bool.∨ reduce (zero , cs) bs
    ≡⟨ cong (lit-value bs l Bool.∨_) ([c]∨[cnf]≡[distribute-∨-left] (m , ls) cs bs) ⟩
  lit-value bs l Bool.∨ reduce (zero , distribute-∨-left cs (m , ls)) bs
    ∎
  where open ≡-Reasoning
[c]∨[cnf]≡[distribute-∨-left] c@(suc m , l ∷ ls@(_ ∷ _)) {suc n} (c₁@(_ , _ ∷ _) ∷ cs@(_ ∷ _)) bs = begin
  reduce-clause bs c Bool.∨ reduce (suc n , (c₁ ∷ cs)) bs
    ≡⟨⟩
  reduce-clause bs c Bool.∨ (reduce-clause bs c₁ Bool.∧ reduce (n , cs) bs)
    ≡⟨ ∨-distribˡ-∧ (reduce-clause bs c) (reduce-clause bs c₁) (reduce (n , cs) bs) ⟩
  (reduce-clause bs c Bool.∨ reduce-clause bs c₁) Bool.∧ (reduce-clause bs c Bool.∨ reduce (n , cs) bs)
    ≡⟨ cong (Bool._∧ (reduce-clause bs c Bool.∨ reduce (n , cs) bs))
            (trans (foldr₁-assoc-++ (map (lit-value bs) (l ∷ ls)) (map (lit-value bs) (proj₂ c₁)) Bool._∨_ ∨-assoc)
                   (cong (foldr₁ Bool._∨_) (sym $′ map-++ (lit-value bs) (l ∷ ls) (proj₂ c₁)))) ⟩
  reduce-clause bs (c ++ c₁) Bool.∧ (reduce-clause bs c Bool.∨ reduce (n , cs) bs)
    ≡⟨ cong (reduce-clause bs (c ++ c₁) Bool.∧_ ) ([c]∨[cnf]≡[distribute-∨-left] c cs bs) ⟩
  reduce-clause bs (c ++ c₁) Bool.∧ reduce (n , distribute-∨-left cs c) bs
    ≡⟨⟩
  reduce (suc n , (c ++ c₁) ∷ distribute-∨-left cs c) bs
    ≡⟨⟩
  reduce (suc n , distribute-∨-left (c₁ ∷ cs) c) bs
    ∎
  where open ≡-Reasoning

[a]∨[b]≡[distribute-∨] : ∀ {o} (cnf₁ cnf₂ : CNF o) bs →
                         reduce cnf₁ bs Bool.∨ reduce cnf₂ bs ≡ reduce (distribute-∨ cnf₁ cnf₂) bs
[a]∨[b]≡[distribute-∨] cnf₁@(zero  , c₁ ∷ [])         cnf₂@(_ , cs₂) bs = begin
  reduce cnf₁ bs Bool.∨ reduce cnf₂ bs        ≡⟨⟩
  reduce-clause bs c₁ Bool.∨ reduce cnf₂ bs   ≡⟨ [c]∨[cnf]≡[distribute-∨-left] c₁ cs₂ bs ⟩
  reduce (-, distribute-∨-left cs₂ c₁) bs     ≡⟨⟩
  reduce (distribute-∨ cnf₁ cnf₂) bs          ∎
  where open ≡-Reasoning
[a]∨[b]≡[distribute-∨] cnf₁@(suc m , c₁ ∷ cs@(_ ∷ _)) cnf₂@(n , cs₂) bs = begin
  reduce cnf₁ bs Bool.∨ reduce cnf₂ bs
    ≡⟨⟩
  (reduce-clause bs c₁ Bool.∧ reduce (m , cs) bs) Bool.∨ reduce cnf₂ bs
    ≡⟨ ∨-distribʳ-∧ (reduce cnf₂ bs) (reduce-clause bs c₁) (reduce (m , cs) bs) ⟩
  (reduce-clause bs c₁ Bool.∨ reduce cnf₂ bs) Bool.∧ (reduce (m , cs) bs Bool.∨ reduce cnf₂ bs)
    ≡⟨ cong₂ Bool._∧_ ([c]∨[cnf]≡[distribute-∨-left] c₁ cs₂ bs) ([a]∨[b]≡[distribute-∨] (m , cs) cnf₂ bs) ⟩
  reduce (n , distribute-∨-left cs₂ c₁) bs Bool.∧ reduce (distribute-∨ (m , cs) cnf₂) bs
    ≡⟨ [a]∧[b]≡[a++b] (n , distribute-∨-left cs₂ c₁) (distribute-∨ (m , cs) cnf₂) bs ⟩
  reduce ((n , distribute-∨-left cs₂ c₁) ++ distribute-∨ (m , cs) cnf₂) bs
    ≡⟨⟩
  reduce (distribute-∨ cnf₁ cnf₂) bs
    ∎
  where open ≡-Reasoning

-- Equality of reductions

NNF⇔CNF : ∀ {o} (nnf : NNF o) bs → NNF.reduce nnf bs ≡ reduce (to-cnf nnf) bs
NNF⇔CNF (leaf (✓ v)) bs       = refl
NNF⇔CNF (leaf (¬ v)) bs       = refl
NNF⇔CNF (node nnf₁ ∧ nnf₂) bs = begin
  NNF.reduce (node nnf₁ ∧ nnf₂) bs                       ≡⟨⟩
  NNF.reduce nnf₁ bs Bool.∧ NNF.reduce nnf₂ bs           ≡⟨ cong₂ Bool._∧_ (NNF⇔CNF nnf₁ bs) (NNF⇔CNF nnf₂ bs) ⟩
  reduce (to-cnf nnf₁) bs Bool.∧ reduce (to-cnf nnf₂) bs ≡⟨ [a]∧[b]≡[a++b] (to-cnf nnf₁) (to-cnf nnf₂) bs ⟩
  reduce (to-cnf nnf₁ ++ to-cnf nnf₂) bs                 ≡⟨⟩
  reduce (to-cnf $′ node nnf₁ ∧ nnf₂) bs                 ∎
  where open ≡-Reasoning
NNF⇔CNF (node nnf₁ ∨ nnf₂) bs = begin
  NNF.reduce (node nnf₁ ∨ nnf₂) bs                       ≡⟨⟩
  NNF.reduce nnf₁ bs Bool.∨ NNF.reduce nnf₂ bs           ≡⟨ cong₂ Bool._∨_ (NNF⇔CNF nnf₁ bs) (NNF⇔CNF nnf₂ bs) ⟩
  reduce (to-cnf nnf₁) bs Bool.∨ reduce (to-cnf nnf₂) bs ≡⟨ [a]∨[b]≡[distribute-∨] (to-cnf nnf₁) (to-cnf nnf₂) bs ⟩
  reduce (distribute-∨ (to-cnf nnf₁) (to-cnf nnf₂)) bs   ≡⟨⟩
  reduce (to-cnf $′ node nnf₁ ∨ nnf₂) bs                 ∎
  where open ≡-Reasoning
