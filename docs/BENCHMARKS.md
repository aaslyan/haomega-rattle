# Benchmarks

Measured on 2026-12-30 with `scripts/bench.sh`, 15 rounds. These are times of programs. What is proved about the programs is in
`docs/TRUST.md`, and nothing here adds to it.

## 1. Results

Times are nanoseconds for one call: the median over all samples, and in parentheses the 95th percentile. A ratio is the median
over the rounds of the other program's time over Rattle's in the same round, with the least and the greatest.

| Engine | Work | Rattle ns | GHC ns | Lean ns | GHC / Rattle | Lean / Rattle |
|---|---|---:|---:|---:|---:|---:|
| `nothing` | the harness without an engine | 1.6 (1.6) | 2.8 (5.5) | 83.4 (84.4) |  |  |
| `riemann_sqr` | 100 steps, h = a/16 | 9,268 (9,699) | 16,223 (16,794) | 64,130 (66,084) | 1.75 [1.72–1.88] | 6.92 [6.81–7.13] |
| `symplectic_step` | 1 step | 204 (253) | 659 (668) | 2,035 (2,062) | 3.22 [2.59–3.27] | 9.96 [8.02–10] |
| `symplectic_orbit` | 8 steps, dt = 1/8 | 4,037 (4,061) | 7,136 (11,999) | 32,105 (59,641) | 1.77 [1.75–2.97] | 7.95 [7.86–15] |
| `sqrt_index` | 6 bits, scan of 128 | 5,091 (5,112) | 23,425 (24,012) | 1,849,085 (1,863,959) | 4.60 [4.54–4.69] | 363 [358–366] |
| `uni_cont` | one addition | 0.8 (0.8) | 3.3 (3.5) | 318 (323) | 4.17 [4.11–4.30] | 408 [398–414] |
| `banach_fixed_point` | 50 steps | 2,009 (2,022) | 3,472 (3,602) | 58,801 (60,692) | 1.73 [1.70–1.79] | 29 [29–30] |
| `weierstrass_approx` | degree 4 | 699 (711) | 3,252 (3,330) | 323,584 (329,107) | 4.65 [4.49–4.74] | 462 [452–471] |
| `weierstrass_approx` | degree 12 | 3,413 (3,461) | 676,684 (700,928) | – | 199 [194–204] | – |
| `km_iter` | 100 steps | 4,141 (4,211) | 7,916 (8,660) | 35,486 (45,872) | 1.90 [1.85–2.10] | 8.57 [8.35–11] |
| `exp_taylor` | 12 terms | 634 (637) | 1,988 (2,040) | 7,727 (7,823) | 3.14 [3.03–3.22] | 12 [12–12] |
| `picard_iter` | 50 steps | 2,036 (2,057) | 3,366 (3,452) | 27,607 (28,093) | 1.65 [1.60–1.69] | 14 [13–14] |
| `newton_iter` | 4 steps | 386 (387) | 851 (868) | 3,204 (3,268) | 2.21 [2.17–2.25] | 8.31 [8.16–8.46] |
| `ck_advection` | one coefficient | 13.4 (13.5) | 25.0 (26.0) | 366 (370) | 1.87 [1.79–1.93] | 27 [27–28] |
| `harmonic_trajectory` | 20 steps, dt = 1/4 | 3,543 (3,695) | 4,724 (4,862) | 21,744 (22,288) | 1.33 [1.31–1.37] | 6.13 [6.09–6.29] |
| `heat_diffusion` | 1 step | 101 (122) | 186 (316) | 726 (1,275) | 1.83 [1.77–2.58] | 7.18 [6.83–11] |

- **GHC / Rattle** is between 1.3 and 4.7 for every work here except Weierstrass at degree 12.
- **`nothing`** is the loop, the checksum and the conversion of the answer, with no engine. It isn't subtracted. The row for
  `uni_cont`, whose program is one addition, is mostly this overhead, so its ratios say nothing about the engine.
- **"–"** is not measured. See section 3.

## 2. Why the ratios differ

Most of the work is reducing fractions to lowest terms. These are the reductions in one call:

| Engine | Work | Rattle | GHC |
|---|---|---:|---:|
| `riemann_sqr` | 100 steps, h = a/16 | 400 | 400 |
| `symplectic_step` | 1 step | 10 | 16 |
| `symplectic_orbit` | 8 steps, dt = 1/8 | 80 | 128 |
| `sqrt_index` | 6 bits, scan of 128 | 257 | 471 |
| `uni_cont` | one addition | 0 | 0 |
| `banach_fixed_point` | 50 steps | 100 | 100 |
| `weierstrass_approx` | degree 4 | 51 | 51 |
| `weierstrass_approx` | degree 12 | 235 | 235 |
| `km_iter` | 100 steps | 300 | 300 |
| `exp_taylor` | 12 terms | 36 | 58 |
| `picard_iter` | 50 steps | 100 | 100 |
| `newton_iter` | 4 steps | 20 | 20 |
| `ck_advection` | one coefficient | 1 | 1 |
| `harmonic_trajectory` | 20 steps, dt = 1/4 | 80 | 80 |
| `heat_diffusion` | 1 step | 5 | 5 |

1. **The same arithmetic.** For Riemann, Banach, Krasnoselskii–Mann, Picard, Newton, the advection coefficient, the harmonic
   steps and heat, both programs reduce the same number of fractions. The ratios are 1.3 to 2.2. This is Rattle's checked
   128-bit arithmetic against GHC's `Integer`, with GHC's allocation and laziness.
2. **Less arithmetic.** For the symplectic step and orbit, the square root and the Taylor polynomial, the System T term repeats
   subterms. The Rattle emitter shares them, and AnTT checks that the value is the same. GHC's program makes 1.6 to 1.8 times
   as many reductions. The ratios are 1.8 to 4.6, and part of that is this difference.
3. **Another algorithm.** HAomega's term for Weierstrass has binomial coefficients by Pascal's rule with no table, which takes
   exponential time. The Rattle engine calls a loop that takes linear time, with a proof that its value is the term's. The ratio
   of 199 at degree 12 is the difference between these algorithms, and it grows with the degree. It doesn't compare compilers.

The Haskell is what HAomega's own printer makes from the terms, with the definition of `predN` that
it leaves out. A Haskell program written by hand would be
expected to do better on groups 2 and 3. None was measured.

**The programs don't do the same job for large numbers.** GHC and Lean have unbounded integers, and always give an answer. The
Rattle engines have 128-bit ones and answer `None` when a number on the way doesn't fit. All inputs here were chosen to fit.
`docs/SPEC.md`, section 4, lists how many steps fit; exact Newton stops after 6.

## 3. Weierstrass by degree

One input, x = 1/2, in nanoseconds, with one process for each cell:

| Degree | Rattle ns | GHC ns | Lean ns |
|---:|---:|---:|---:|
| 1 | 161 | 427 | 4,724 |
| 2 | 274 | 878 | 16,292 |
| 3 | 420 | 1,580 | 64,048 |
| 4 | 587 | 2,853 | 313,301 |
| 5 | 820 | 5,221 | 1,950,383 |
| 6 | 1,063 | 9,382 | 12,242,082 |
| 8 | 1,651 | 37,276 | – |
| 10 | 2,397 | 163,631 | – |
| 12 | 3,274 | 671,300 | – |
| 14 | 4,266 | 2,983,303 | – |

Lean's `Tm.eval` takes 3 to 6 times as long for each further degree, and 12 ms at degree 6. In a trial, 32 inputs of
degree 12 hadn't finished after 9 minutes. So Lean isn't timed above degree 6, nor in the row for degree 12 above.

These times say nothing about approximation. HAomega's theorem for this engine assumes what it concludes, and for `x²` the
assumption is false (`docs/TRUST.md`, section 2).

## 4. Memory

Allocation for one call, and the largest resident size of the whole process:

| Engine | Work | Rattle allocations | GHC bytes | Lean objects | Rattle MiB | GHC MiB | Lean MiB |
|---|---|---:|---:|---:|---:|---:|---:|
| `nothing` | the harness without an engine | 0 | 3 | 6 | 0.2 | 8.7 | 91.0 |
| `riemann_sqr` | 100 steps, h = a/16 | 0 | 88,802 | 1,287 | 0.2 | 8.9 | 91.3 |
| `symplectic_step` | 1 step | 0 | 3,411 | 48 | 0.2 | 8.9 | 91.1 |
| `symplectic_orbit` | 8 steps, dt = 1/8 | 0 | 31,965 | 619 | 0.2 | 8.9 | 91.1 |
| `sqrt_index` | 6 bits, scan of 128 | 0 | 164,382 | 91,359 | 0.2 | 8.9 | 91.3 |
| `uni_cont` | one addition | 0 | 19 | 18 | 0.2 | 8.8 | 91.3 |
| `banach_fixed_point` | 50 steps | 0 | 22,023 | 1,528 | 0.2 | 8.9 | 91.3 |
| `weierstrass_approx` | degree 4 | 0 | 19,296 | 13,604 | 0.2 | 8.9 | 91.2 |
| `weierstrass_approx` | degree 12 | 0 | 5,559,529 | – | 0.2 | 8.9 | – |
| `km_iter` | 100 steps | 0 | 55,251 | 1,210 | 0.2 | 8.9 | 91.2 |
| `exp_taylor` | 12 terms | 0 | 12,548 | 204 | 0.2 | 9.1 | 91.2 |
| `picard_iter` | 50 steps | 0 | 22,025 | 757 | 0.2 | 8.9 | 91.3 |
| `newton_iter` | 4 steps | 0 | 4,408 | 75 | 0.2 | 8.9 | 91.3 |
| `ck_advection` | one coefficient | 0 | 162 | 17 | 0.2 | 8.8 | 91.2 |
| `harmonic_trajectory` | 20 steps, dt = 1/4 | 0 | 23,436 | 511 | 0.2 | 9.1 | 91.3 |
| `heat_diffusion` | 1 step | 0 | 1,057 | 18 | 0.2 | 8.9 | 91.2 |

- **Rattle:** calls of the allocator, counted by gdb in a short and in a long run of each program. More calls of an engine made
  no more calls of the allocator.
- **GHC:** bytes allocated, from its runtime's statistics. It is not memory held at one time; the resident size is that.
- **Lean:** small objects allocated, from its runtime's counter. It isn't a number of bytes, so the two columns can't be compared.
- Lean's 91 MiB is there without an engine too (the first row). Its program contains 1,498 modules, most of them Mathlib's.

## 5. How it was measured

| | |
|---|---|
| CPU | AMD Ryzen AI 9 HX 370, pinned to CPU 2, a core with a maximum of 5,157 MHz |
| Clock | `amd-pstate-epp`, governor `powersave`, preference `balance_performance`, boost on. Not fixed: that needs root |
| System | 91 GiB of memory, Ubuntu 24.04.5, Linux 7.0.0-44 |
| Rattle | `gate-rattle` at 1817d4f, `-O3`, Bazel 9.4.0. The engines' code is that of the tag `m2` |
| Haskell | GHC 9.10.3, `-O2`, default garbage collector and nursery |
| Lean | 4.26.0. HAomega's own sources, and `Tm.eval` compiled to machine code through C at `-O3`, not interpreted |

- **Work.** 32 inputs for each row, from a fixed seed (`bench/bench.py`). All programs read the same files.
- **Answers first.** Every program has to print the answers of a separate Python model for every input before anything is timed.
- **Checksums.** Each timed process keeps a checksum over the answers of all its calls. The driver computes what it has to be
  from the model's answers, and stops if one differs. It also keeps the compilers from leaving out work.
- **Rounds.** In a round, each row runs in each program in a process of its own, and the order of the programs changes from
  round to round. A process warms up for 100 ms, because the clock starts slow, and then takes 20 samples (Lean 5) of at least 1 ms.
- **The 95th percentile is over samples,** and each sample is the mean of many calls. So it shows how steady the machine was. It
  isn't the latency of single calls.
- **Other load.** The machine wasn't exclusive: it ran its usual services, with a load near 1. Some 95th percentiles show that.
  An earlier run of 15 rounds gave GHC / Rattle ratios within 2 % of these.
- **What is timed** is the engines' source compiled at `-O3`. The step from MIR to machine code and the timing program itself
  are covered by no theorem (`docs/TRUST.md`, section 5).

## 6. How to repeat it

    scripts/bench.sh [ROUNDS] [CPU]      # 15 rounds on CPU 2, about 3 minutes

`scripts/differential.sh` has to have run once, since it leaves HAomega's Haskell on the server. The raw numbers go to
`build/bench/out/results.json` there. `README.md` lists what the server needs.
