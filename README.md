# HAomega in Rattle

Fourteen programs of HAomega, a System T with rational numbers and program extraction in Lean, as Rattle code. Each is proved in
AnTT to compute the exact value of its System T term, or to answer `None` when a number doesn't fit in 128 bits. HAomega's
soundness theorem is translated into AnTT too, and joined to the code.

**Read `docs/TRUST.md` for what is proved and what it rests on.** In short:

- **Three engines** have a theorem of HAomega's about their answer: `sqrt_index` brackets a root, `uni_cont` is a modulus of uniform
  continuity, and `banach_fixed_point` has settled, if the caller's premise about the first step holds.
- **Two** conserve angular momentum: `symplectic_step` and `symplectic_orbit`. That is proved here, not by HAomega.
- **Nine** have only "it computes this term": `weierstrass_approx`, `riemann_sqr`, `km_iter`, `exp_taylor`, `picard_iter`,
  `newton_iter`, `ck_advection`, `harmonic_trajectory`, `heat_diffusion`. No theorem says that they approximate or converge to
  anything.
- **Not covered:** the step from MIR to machine code. The contracts about HAomega's own evaluator use excluded middle and choice.

## Times

Median nanoseconds for one call (95th percentile over samples), and how many times as long the others take as Rattle. AMD Ryzen AI 9 HX 370, GHC
9.10.3 `-O2`, Lean 4.26 with `Tm.eval` compiled.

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

GHC takes 1.3 to 2.2 times as long where both programs do the same arithmetic. The larger ratios are partly or, for Weierstrass,
almost wholly because the Rattle program does less work for the same value. GHC and Lean have unbounded integers; the Rattle
engines give up at 128 bits. The first row is the overhead of measuring. `docs/BENCHMARKS.md` has the reasons, the memory use and
the method.

## Running it

The scripts run on the Mac and do the work on `ssh server` (x86-64 Linux), in `~/work/haomega-rattle/build`.

    scripts/check_all.sh     # every proof, both AnTT kernels, the tests and the wrong versions: about 9 minutes
    scripts/bench.sh         # the times: about 3 minutes, on an idle machine

What the server needs:

- `~/work/gate-rattle`, with Rattle and AnTT built, and `~/work/lean-math`, with HAomega's Lean sources. Both are only read.
- Bazel in `~/bin`, GHC 9.10.3 by `ghcup`, and Lean 4.26.0 and 4.35.0 by `elan`, all in the home folder; gdb and GNU time.
- Mathlib with its cached files: in `build/haomega/src` for 4.26, and a clone at v4.35.0 in `build/m435/mathlib`. Run
  `lake exe cache get` in each.
- Once, before the first check: `scripts/build_haomega.py` on the server.

## Where things are

| Folder | Contents |
|---|---|
| `crate/` | The engines, their specifications and proofs, with no axioms |
| `crate/sound/` | The same engines with contracts about HAomega's own evaluator and theorems |
| `crate/cli/`, `crate/bench/` | Unproved programs, for tests and timing |
| `lean/` | The engines' terms, the emitter, their theorems, and HAomega's port to Lean 4.35 |
| `tests/`, `bench/`, `scripts/` | Differential tests, wrong versions, the benchmark, and how to run them |
| `docs/` | `TRUST.md`, `BENCHMARKS.md`, `SPEC.md`, `PLAN.md` |
