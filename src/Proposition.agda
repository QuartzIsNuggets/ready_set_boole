{-# OPTIONS --safe #-}

module Proposition where

open import Proposition.Core public
open import Proposition.Membership using (_⊆_; refl; ¬; opₗ; opᵣ) public
open import Proposition.Program using (Procedure; Program; mk-program; from-proposition) public
