-- Answers test cases with the Haskell that HAomega's own printer makes (lean/Oracle.lean), for differential.py.
module Main where

import Pilots

showQ :: Q -> String
showQ (Q n d) = show n ++ " " ++ show (d - 1)

showPoint :: (Q, Q) -> String
showPoint (a, b) = showQ a ++ " " ++ showQ b

showCounted :: (Integer, Q) -> String
showCounted (n, a) = show n ++ " " ++ showQ a

showState :: ((Q, Q), (Q, Q)) -> String
showState ((a, b), (c, d)) = unwords (map showQ [a, b, c, d])

answer :: String -> String
answer line = case name of
    "riemann" -> showQ (riemann (q 0) (w !! 2))
    "step" -> showState (step (p 0) (p 4) (q 8) (q 10))
    "orbit" -> showState (orbit (p 0) (p 4) (q 8) (q 10) (w !! 12))
    "sqrt" -> show (root (q 0) (w !! 2) (w !! 3))
    "uni_cont" -> show (uniCont (w !! 0) (w !! 1))
    "banach" -> showCounted (banach (q 0) (w !! 2) (w !! 3))
    "weierstrass" -> showCounted (weierstrass (w !! 0) (w !! 1) (q 2))
    "km" -> showQ (km (q 0) (w !! 2))
    "taylor" -> showQ (taylor (w !! 0) (q 1))
    "picard" -> showQ (picard (q 0) (w !! 2))
    "newton" -> showQ (newton (q 0) (q 2) (w !! 4))
    "ck" -> showQ (ck (w !! 0) (w !! 1))
    "harmonic" -> showPoint (harmonic (p 0) (q 4) (w !! 6))
    "heat" -> showQ (heat (q 0) (q 2) (q 4) (q 6))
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
