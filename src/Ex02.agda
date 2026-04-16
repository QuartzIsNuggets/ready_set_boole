{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Nat.Show using (show)
open import Data.String using (_++_)

open import IO using (Main; run) renaming (putStrLn to put-str-ln)

module Ex02 where

gray-code : ℕ → ℕ
gray-code n = n xor n >> 1
              where open import Nat using (_xor_; _>>_)

main : Main
main = run do put-str-ln ("0 : " ++ show (gray-code 0))
              put-str-ln ("1 : " ++ show (gray-code 1))
              put-str-ln ("2 : " ++ show (gray-code 2))
              put-str-ln ("3 : " ++ show (gray-code 3))
              put-str-ln ("4 : " ++ show (gray-code 4))
              put-str-ln ("5 : " ++ show (gray-code 5))
              put-str-ln ("6 : " ++ show (gray-code 6))
              put-str-ln ("7 : " ++ show (gray-code 7))
              put-str-ln ("8 : " ++ show (gray-code 8))
       where open import IO using (_>>_)
