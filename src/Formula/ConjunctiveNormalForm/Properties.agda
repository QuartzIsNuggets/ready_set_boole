{-# OPTIONS --safe #-}

open import Algebra using (Op₂; LeftCongruent; Associative)
open import Algebra.Lattice using (BooleanAlgebra)
open import Function using (_$′_)
open import Level using (Level)
open import Relation.Binary using (Setoid)
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; cong; module ≡-Reasoning)
open import Relation.Binary.Reasoning.Setoid as ≈-Reasoning using ()

open import Data.Nat using (zero; suc)

open import Data.Product using (_,_; proj₂; -,_)
open import Data.Tree.Binary using (leaf; node)
open import Data.Vec as Vec using (Vec; []; _∷_; map; foldr₁)
open import Data.Vec.Properties using (map-++)

open import Formula.ConjunctiveNormalForm.Core as CNF
     using (Clause; _++_; distribute-∨-left; distribute-∨; to-cnf; CNF)
open import Formula.NegationNormalForm.Core using (NNF; ✓; ¬; ∧; ∨)

module Formula.ConjunctiveNormalForm.Properties where

-- Generic

module _ {a ℓ} (setoid : Setoid a ℓ) {_⊕_ : Op₂ (Setoid.Carrier setoid)}
       (⊕-assoc-≈ : Associative (Setoid._≈_ setoid) _⊕_) (⊕-congˡ : LeftCongruent (Setoid._≈_ setoid) _⊕_) where
  open Setoid setoid renaming (Carrier to A)

  foldr₁-assoc-++ : ∀ {m n} (xs : Vec A (suc m)) (ys : Vec A (suc n)) →
                    (foldr₁ _⊕_ xs) ⊕ (foldr₁ _⊕_ ys) ≈ foldr₁ _⊕_ (xs Vec.++ ys)
  foldr₁-assoc-++ (x ∷ [])         (y ∷ [])         = refl
  foldr₁-assoc-++ (x ∷ [])         (y ∷ ys@(_ ∷ _)) = refl
  foldr₁-assoc-++ (x ∷ xs@(_ ∷ _)) ys               = begin
    (foldr₁ _⊕_ (x ∷ xs)) ⊕ foldr₁ _⊕_ ys ≡⟨⟩
    (x ⊕ foldr₁ _⊕_ xs) ⊕ foldr₁ _⊕_ ys   ≈⟨ ⊕-assoc-≈ x (foldr₁ _⊕_ xs) (foldr₁ _⊕_ ys) ⟩
    x ⊕ (foldr₁ _⊕_ xs ⊕ foldr₁ _⊕_ ys)   ≈⟨ ⊕-congˡ (foldr₁-assoc-++ xs ys) ⟩
    x ⊕ foldr₁ _⊕_ (xs Vec.++ ys)         ≡⟨⟩
    foldr₁ _⊕_ ((x ∷ xs) Vec.++ ys)       ∎
    where open ≈-Reasoning setoid

-- Equality of reductions

module _ {c ℓ : Level} (boolean-algebra : BooleanAlgebra c ℓ) where
  open BooleanAlgebra boolean-algebra renaming (Carrier to A; ¬_ to L¬_; _∧_ to _L∧_; _∨_ to _L∨_)
  open CNF.Reduce boolean-algebra using (reduce; reduce-clause; lit-value)
  module NNF where
    open import Formula.NegationNormalForm.Core using (module Reduce)
    open Reduce boolean-algebra using (reduce) public

  [a]∧[b]≈[a++b] : ∀ {o} (cnf₁ cnf₂ : CNF o) bs → reduce cnf₁ bs L∧ reduce cnf₂ bs ≈ reduce (cnf₁ ++ cnf₂) bs
  [a]∧[b]≈[a++b]      (zero  , _  ∷ [])               (_ , (_ ∷ _))    bs = refl
  [a]∧[b]≈[a++b] nnf₁@(suc n , c₁ ∷ cs₁@(_ ∷ _)) nnf₂@(_ , (c₂ ∷ cs₂)) bs = begin
    reduce nnf₁ bs L∧ reduce nnf₂ bs
      ≡⟨⟩
    (reduce-clause bs c₁ L∧ reduce (n , cs₁) bs) L∧ reduce nnf₂ bs
      ≈⟨ ∧-assoc (reduce-clause bs c₁) (reduce (n , cs₁) bs) (reduce nnf₂ bs) ⟩
    reduce-clause bs c₁ L∧ (reduce (n , cs₁) bs L∧ reduce nnf₂ bs)
      ≈⟨ ∧-congˡ ([a]∧[b]≈[a++b] (n , cs₁) nnf₂ bs) ⟩
    reduce-clause bs c₁ L∧ reduce ((n , cs₁) ++ nnf₂) bs
      ≡⟨⟩
    reduce (nnf₁ ++ nnf₂) bs
      ∎
    where open ≈-Reasoning setoid

  [c]∨[cnf]≈[distribute-∨-left] : ∀ {o} (c : Clause o) {n} (cs : Vec (Clause o) (suc n)) bs →
                                  reduce-clause bs c L∨ reduce (n , cs) bs ≈ reduce (n , distribute-∨-left cs c) bs
  [c]∨[cnf]≈[distribute-∨-left]   (zero  , _ ∷ [])                 (   (_ , _ ∷ _) ∷ [])         bs = refl
  [c]∨[cnf]≈[distribute-∨-left] c@(zero  , l ∷ [])         {suc n} (c₁@(_ , _ ∷ _) ∷ cs@(_ ∷ _)) bs = begin
    reduce-clause bs c L∨ reduce (suc n , (c₁ ∷ cs)) bs
      ≡⟨⟩
    reduce-clause bs c L∨ (reduce-clause bs c₁ L∧ reduce (n , cs) bs)
      ≈⟨ ∨-distribˡ-∧ (reduce-clause bs c) (reduce-clause bs c₁) (reduce (n , cs) bs) ⟩
    (reduce-clause bs c L∨ reduce-clause bs c₁) L∧ (reduce-clause bs c L∨ reduce (n , cs) bs)
      ≡⟨⟩
    reduce-clause bs (c ++ c₁) L∧ (reduce-clause bs c L∨ reduce (n , cs) bs)
      ≈⟨ ∧-congˡ ([c]∨[cnf]≈[distribute-∨-left] c cs bs) ⟩
    reduce-clause bs (c ++ c₁) L∧ reduce (n , distribute-∨-left cs c) bs
      ≡⟨⟩
    reduce (suc n , (c ++ c₁) ∷ distribute-∨-left cs c) bs
      ≡⟨⟩
    reduce (suc n , distribute-∨-left (c₁ ∷ cs) c) bs
      ∎
    where open ≈-Reasoning setoid
  [c]∨[cnf]≈[distribute-∨-left] c@(suc m , l ∷ ls@(_ ∷ _))         cs@(_ ∷ [])                   bs = begin
    reduce-clause bs c L∨ reduce (zero , cs) bs
      ≡⟨⟩
    (lit-value bs l L∨ reduce-clause bs (m , ls)) L∨ reduce (zero , cs) bs
      ≈⟨ ∨-assoc (lit-value bs l) (reduce-clause bs (m , ls)) (reduce (zero , cs) bs) ⟩
    lit-value bs l L∨ reduce-clause bs (m , ls) L∨ reduce (zero , cs) bs
      ≈⟨ ∨-congˡ ([c]∨[cnf]≈[distribute-∨-left] (m , ls) cs bs) ⟩
    lit-value bs l L∨ reduce (zero , distribute-∨-left cs (m , ls)) bs
      ∎
    where open ≈-Reasoning setoid
  [c]∨[cnf]≈[distribute-∨-left] c@(suc m , l ∷ ls@(_ ∷ _)) {suc n} (c₁@(_ , _ ∷ _) ∷ cs@(_ ∷ _)) bs = begin
    reduce-clause bs c L∨ reduce (suc n , (c₁ ∷ cs)) bs
      ≡⟨⟩
    reduce-clause bs c L∨ (reduce-clause bs c₁ L∧ reduce (n , cs) bs)
      ≈⟨ ∨-distribˡ-∧ (reduce-clause bs c) (reduce-clause bs c₁) (reduce (n , cs) bs) ⟩
    (reduce-clause bs c L∨ reduce-clause bs c₁) L∧ (reduce-clause bs c L∨ reduce (n , cs) bs)
      ≈⟨ ∧-congʳ $′ trans (foldr₁-assoc-++ setoid
                                           ∨-assoc
                                           ∨-congˡ
                                           (map (lit-value bs) (l ∷ ls))
                                           (map (lit-value bs) (proj₂ c₁)))
                          (reflexive $′ ≡.cong (foldr₁ _L∨_) (≡.sym $′ map-++ (lit-value bs) (l ∷ ls) (proj₂ c₁))) ⟩
    reduce-clause bs (c ++ c₁) L∧ (reduce-clause bs c L∨ reduce (n , cs) bs)
      ≈⟨ ∧-congˡ ([c]∨[cnf]≈[distribute-∨-left] c cs bs) ⟩
    reduce-clause bs (c ++ c₁) L∧ reduce (n , distribute-∨-left cs c) bs
      ≡⟨⟩
    reduce (suc n , (c ++ c₁) ∷ distribute-∨-left cs c) bs
      ≡⟨⟩
    reduce (suc n , distribute-∨-left (c₁ ∷ cs) c) bs
      ∎
    where open ≈-Reasoning setoid

  [a]∨[b]≈[distribute-∨] : ∀ {o} (cnf₁ cnf₂ : CNF o) bs →
                           reduce cnf₁ bs L∨ reduce cnf₂ bs ≈ reduce (distribute-∨ cnf₁ cnf₂) bs
  [a]∨[b]≈[distribute-∨] cnf₁@(zero  , c₁ ∷ [])         cnf₂@(_ , cs₂) bs = begin
    reduce cnf₁ bs L∨ reduce cnf₂ bs        ≡⟨⟩
    reduce-clause bs c₁ L∨ reduce cnf₂ bs   ≈⟨ [c]∨[cnf]≈[distribute-∨-left] c₁ cs₂ bs ⟩
    reduce (-, distribute-∨-left cs₂ c₁) bs ≡⟨⟩
    reduce (distribute-∨ cnf₁ cnf₂) bs      ∎
    where open ≈-Reasoning setoid
  [a]∨[b]≈[distribute-∨] cnf₁@(suc m , c₁ ∷ cs@(_ ∷ _)) cnf₂@(n , cs₂) bs = begin
    reduce cnf₁ bs L∨ reduce cnf₂ bs
      ≡⟨⟩
    (reduce-clause bs c₁ L∧ reduce (m , cs) bs) L∨ reduce cnf₂ bs
      ≈⟨ ∨-distribʳ-∧ (reduce cnf₂ bs) (reduce-clause bs c₁) (reduce (m , cs) bs) ⟩
    (reduce-clause bs c₁ L∨ reduce cnf₂ bs) L∧ (reduce (m , cs) bs L∨ reduce cnf₂ bs)
      ≈⟨ ∧-cong ([c]∨[cnf]≈[distribute-∨-left] c₁ cs₂ bs) ([a]∨[b]≈[distribute-∨] (m , cs) cnf₂ bs) ⟩
    reduce (n , distribute-∨-left cs₂ c₁) bs L∧ reduce (distribute-∨ (m , cs) cnf₂) bs
      ≈⟨ [a]∧[b]≈[a++b] (n , distribute-∨-left cs₂ c₁) (distribute-∨ (m , cs) cnf₂) bs ⟩
    reduce ((n , distribute-∨-left cs₂ c₁) ++ distribute-∨ (m , cs) cnf₂) bs
      ≡⟨⟩
    reduce (distribute-∨ cnf₁ cnf₂) bs
      ∎
    where open ≈-Reasoning setoid

  NNF⇔CNF : ∀ {o} (nnf : NNF o) bs → NNF.reduce nnf bs ≈ reduce (to-cnf nnf) bs
  NNF⇔CNF (leaf (✓ v)) bs       = refl
  NNF⇔CNF (leaf (¬ v)) bs       = refl
  NNF⇔CNF (node nnf₁ ∧ nnf₂) bs = begin
    NNF.reduce (node nnf₁ ∧ nnf₂) bs                   ≡⟨⟩
    NNF.reduce nnf₁ bs L∧ NNF.reduce nnf₂ bs           ≈⟨ ∧-cong (NNF⇔CNF nnf₁ bs) (NNF⇔CNF nnf₂ bs) ⟩
    reduce (to-cnf nnf₁) bs L∧ reduce (to-cnf nnf₂) bs ≈⟨ [a]∧[b]≈[a++b] (to-cnf nnf₁) (to-cnf nnf₂) bs ⟩
    reduce (to-cnf nnf₁ ++ to-cnf nnf₂) bs             ≡⟨⟩
    reduce (to-cnf $′ node nnf₁ ∧ nnf₂) bs             ∎
    where open ≈-Reasoning setoid
  NNF⇔CNF (node nnf₁ ∨ nnf₂) bs = begin
    NNF.reduce (node nnf₁ ∨ nnf₂) bs                     ≡⟨⟩
    NNF.reduce nnf₁ bs L∨ NNF.reduce nnf₂ bs             ≈⟨ ∨-cong (NNF⇔CNF nnf₁ bs) (NNF⇔CNF nnf₂ bs) ⟩
    reduce (to-cnf nnf₁) bs L∨ reduce (to-cnf nnf₂) bs   ≈⟨ [a]∨[b]≈[distribute-∨] (to-cnf nnf₁) (to-cnf nnf₂) bs ⟩
    reduce (distribute-∨ (to-cnf nnf₁) (to-cnf nnf₂)) bs ≡⟨⟩
    reduce (to-cnf $′ node nnf₁ ∨ nnf₂) bs               ∎
    where open ≈-Reasoning setoid
