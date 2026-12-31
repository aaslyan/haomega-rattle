-- Answers test cases with the Haskell that HAomega's own printer makes (lean/Oracle.lean), for differential.py.
module Main where

import Pilots

showQ :: Q -> String
showQ (Q n d) = show n ++ " " ++ show (d - 1)

showState :: ((Q, Q), (Q, Q)) -> String
showState ((a, b), (c, d)) = unwords (map showQ [a, b, c, d])

answer :: String -> String
answer line = case name of
    "riemann" -> showQ (riemann (q 0) (w !! 2))
    "step" -> showState (step (p 0) (p 4) (q 8) (q 10))
    "orbit" -> showState (orbit (p 0) (p 4) (q 8) (q 10) (w !! 12))
    "sqrt" -> show (root (q 0) (w !! 2) (w !! 3))
    "momentum" -> showQ (qSub (qMul (q 0) (q 6)) (qMul (q 2) (q 4)))
    "add" -> showQ (qAdd (q 0) (q 2))
    "sub" -> showQ (qSub (q 0) (q 2))
    "mul" -> showQ (qMul (q 0) (q 2))
    "div" -> showQ (qDiv (q 0) (q 2))
    "less" -> show (qLtN (q 0) (q 2))
    _ -> "bad name"
  where
    name : rest = words line
    w = map read rest :: [Integer]
    q i = Q (w !! i) (w !! (i + 1) + 1)
    p i = (q i, q (i + 2))

main :: IO ()
main = interact (unlines . map answer . lines)
