{-# OPTIONS --guardedness #-}

open import Function using (_$′_)

open import Data.Nat using (ℕ; zero; suc)
open import Data.Nat.Show using (show)
open import Data.String using (_++_)

open import Nat using (_xor_; _&_; _<<_)

open import IO using (Main; run) renaming (putStrLn to put-str-ln)

module Ex00 where

infixl 4 _̂+_
{-# TERMINATING #-}
_̂+_ : ℕ → ℕ → ℕ
m ̂+ zero      = m
m ̂+ n@(suc _) = m xor n ̂+ (m & n) << 1

main : Main
main = let m = 43
           n = 26
       in run $′ put-str-ln (show m ++ " + " ++ show n ++ " = " ++ show (m ̂+ n))
