{-# LANGUAGE BangPatterns #-}
-- The work of crate/bench/src/main.rt with the Haskell that HAomega's own printer makes (lean/Oracle.lean).
--   bench print WORK FILE | bench time WORK FILE SAMPLES NANOSECONDS WARMUP | bench count WORK FILE PASSES +RTS -T
module Main (main) where

import Control.Exception (evaluate)
import Data.Word (Word64)
import GHC.Clock (getMonotonicTimeNSec)
import GHC.Stats (allocated_bytes, getRTSStats)
import Pilots
import System.Environment (getArgs)
import System.Mem (performGC)

mix :: Word64 -> Word64 -> Word64
mix !h !x = h * 6364136223846793005 + x

-- An answer's part of the checksum needs all of it, so nothing is left unevaluated.
class Answer a where
    mixed :: Word64 -> a -> Word64
    text :: a -> String

instance Answer Integer where
    mixed h n = mix h (fromInteger n)
    text = show

instance Answer Q where
    mixed h (Q n d) = mix (mix h (fromInteger n)) (fromInteger d)
    text (Q n d) = show n ++ " " ++ show (d - 1)

instance (Answer a, Answer b) => Answer (a, b) where
    mixed h (a, b) = mixed (mixed h a) b
    text (a, b) = text a ++ " " ++ text b

data Task = Print | Time Int Word64 Word64 | Count Int

-- One pass over the cases. The sum so far is an argument, so GHC can't share one pass with the next.
pass :: Answer r => (a -> r) -> [a] -> Word64 -> Word64
pass run = go
  where
    go [] !h = h
    go (x : xs) !h = go xs (mixed h (run x))
{-# INLINE pass #-}

work :: (Answer a, Answer r) => Task -> [a] -> (a -> r) -> IO ()
work task cases run = do
    _ <- evaluate (pass id cases 0)  -- the inputs are numbers now, not work to do
    case task of
        Print -> mapM_ (putStrLn . text . run) cases
        Time samples enough warmup -> do
            begin <- getMonotonicTimeNSec
            let calibrate !count !total !h = do
                    (spent, h') <- timed count h
                    now <- getMonotonicTimeNSec
                    let next = calibrate (if spent < enough then 2 * count else count) (total + count) h'
                    if spent < enough || now - begin < warmup then next else pure (count, total + count, h')
            (count, total, h) <- calibrate 1 0 0
            (h', spent) <- samplesOf samples count h
            putStrLn ("passes " ++ show count ++ " " ++ show (total + samples * count))
            putStrLn ("sum " ++ show h')
            mapM_ print spent
        Count count -> do
            before <- allocated
            h <- passes count 0
            after <- allocated
            putStrLn (show (after - before) ++ " " ++ show h)
  where
    passes :: Int -> Word64 -> IO Word64
    passes 0 !h = pure h
    passes k !h = evaluate (pass run cases h) >>= passes (k - 1)
    timed count h = do
        start <- getMonotonicTimeNSec
        h' <- passes count h
        end <- getMonotonicTimeNSec
        pure (end - start, h')
    samplesOf samples count = go samples []
      where
        go :: Int -> [Word64] -> Word64 -> IO (Word64, [Word64])
        go 0 spent !h = pure (h, reverse spent)
        go k spent !h = timed count h >>= \(t, h') -> go (k - 1) (t : spent) h'
    allocated = performGC >> allocated_bytes <$> getRTSStats
{-# INLINE work #-}

main :: IO ()
main = do
    mode : name : file : rest <- getArgs
    input <- readFile file
    let ws = map (map read . words) (lines input) :: [[Integer]]
        task = case (mode, rest) of
            ("print", _) -> Print
            ("time", [samples, enough, warmup]) -> Time (read samples) (read enough) (read warmup)
            ("count", [count]) -> Count (read count)
            _ -> error "bad arguments"
        q w i = Q (w !! i) (w !! (i + 1) + 1)
        p w i = (q w i, q w (i + 2))
        on make run = work task (map make ws) run
    case name of
        "nothing" -> on (\w -> q w 0) id
        "riemann" -> on (\w -> (q w 0, w !! 2)) (\(h, n) -> riemann h n)
        "step" -> on (\w -> ((p w 0, p w 4), (q w 8, q w 10))) (\((r, v), (dt, kappa)) -> step r v dt kappa)
        "orbit" -> on (\w -> ((p w 0, p w 4), ((q w 8, q w 10), w !! 12)))
            (\((r, v), ((dt, kappa), n)) -> orbit r v dt kappa n)
        "sqrt" -> on (\w -> (q w 0, (w !! 2, w !! 3))) (\(a, (n, bound)) -> root a n bound)
        "uni_cont" -> on (\w -> (w !! 0, w !! 1)) (\(j, n) -> uniCont j n)
        "banach" -> on (\w -> (q w 0, (w !! 2, w !! 3))) (\(x, (k0, n)) -> banach x k0 n)
        "weierstrass" -> on (\w -> (w !! 0, (w !! 1, q w 2))) (\(k0, (n, x)) -> weierstrass k0 n x)
        "km" -> on (\w -> (q w 0, w !! 2)) (\(x, n) -> km x n)
        "taylor" -> on (\w -> (w !! 0, q w 1)) (\(n, x) -> taylor n x)
        "picard" -> on (\w -> (q w 0, w !! 2)) (\(x, n) -> picard x n)
        "newton" -> on (\w -> (q w 0, (q w 2, w !! 4))) (\(y, (x, n)) -> newton y x n)
        "ck" -> on (\w -> (w !! 0, w !! 1)) (\(j, k) -> ck j k)
        "harmonic" -> on (\w -> (p w 0, (q w 4, w !! 6))) (\(s, (dt, n)) -> harmonic s dt n)
        "heat" -> on (\w -> (p w 0, p w 4)) (\((left, here), (right, r)) -> heat left here right r)
        _ -> error "bad name"
