import BenchTerms

/-!
The work of crate/bench/src/main.rt by HAomega's evaluator `Tm.eval`, compiled. BenchTerms is lean/Printed.lean without its
theorems, so that the program doesn't have to contain all of Mathlib.

    bench print WORK FILE | bench time WORK FILE SAMPLES NANOSECONDS WARMUP | bench count WORK FILE PASSES
-/

open HAomega

def mix (h x : UInt64) : UInt64 := h * 6364136223846793005 + x

/-- An answer's part of the checksum, and its text. -/
class Answer (α : Type) where
  mixed : UInt64 → α → UInt64
  text : α → String

instance : Answer Nat := ⟨fun h n => mix h n.toUInt64, toString⟩

def low : Int → UInt64
  | .ofNat n => n.toUInt64
  | .negSucc n => ~~~ n.toUInt64

instance : Answer Q := ⟨fun h a => mix (mix h (low a.num)) (a.denPred.toUInt64 + 1), fun a => s!"{a.num} {a.denPred}"⟩

instance {α β : Type} [Answer α] [Answer β] : Answer (α × β) :=
  ⟨fun h a => Answer.mixed (Answer.mixed h a.1) a.2, fun a => s!"{Answer.text a.1} {Answer.text a.2}"⟩

/-- In `IO`, so that the calls stay between the two readings of the clock. -/
@[noinline] def passes {α ρ : Type} [Answer ρ] (run : α → ρ) (cases : Array α) (count : Nat) (start : UInt64) : IO UInt64 := do
  let mut h := start
  for _ in [0:count] do
    for x in cases do
      h := Answer.mixed h (run x)
  return h

partial def calibrate {α ρ : Type} [Answer ρ] (run : α → ρ) (cases : Array α) (enough warm count total : Nat) (h : UInt64) :
    IO (Nat × Nat × UInt64) := do
  let start ← IO.monoNanosNow
  let h ← passes run cases count h
  let now ← IO.monoNanosNow
  if now - start < enough then calibrate run cases enough warm (2 * count) (total + count) h
  else if now < warm then calibrate run cases enough warm count (total + count) h
  else return (count, total + count, h)

def work {α ρ : Type} [Answer ρ] (mode : String) (rest : List Nat) (cases : Array α) (run : α → ρ) : IO Unit := do
  match mode, rest with
  | "print", _ => for x in cases do IO.println (Answer.text (run x))
  | "time", [samples, enough, warmup] =>
    let (count, total, h) ← calibrate run cases enough ((← IO.monoNanosNow) + warmup) 1 0 0
    let mut h := h
    let mut spent := #[]
    for _ in [0:samples] do
      let start ← IO.monoNanosNow
      h ← passes run cases count h
      spent := spent.push ((← IO.monoNanosNow) - start)
    IO.println s!"passes {count} {total + samples * count}"
    IO.println s!"sum {h}"
    for t in spent do IO.println (toString t)
  | "count", [count] =>
    -- Lean's runtime counts the small objects that it allocates.
    let before ← IO.getNumHeartbeats
    let h ← passes run cases count 0
    IO.println s!"{(← IO.getNumHeartbeats) - before} {h}"
  | _, _ => throw (IO.userError "bad arguments")

def main (args : List String) : IO Unit := do
  let mode :: name :: file :: rest := args | throw (IO.userError "bad arguments")
  let lines := ((← IO.FS.lines file).map fun l => ((l.splitOn " ").map String.toInt!).toArray)
  let n (w : Array Int) (i : Nat) : Nat := w[i]!.toNat
  let q (w : Array Int) (i : Nat) : Q := ⟨w[i]!, n w (i + 1)⟩
  let p (w : Array Int) (i : Nat) : Q × Q := (q w i, q w (i + 2))
  let on {α ρ : Type} [Answer ρ] (make : Array Int → α) (run : α → ρ) := work mode (rest.map String.toNat!) (lines.map make) run
  match name with
  | "nothing" => on (q · 0) id
  | "riemann" => let f := Printed.riemannSqr.eval Env.nil; on (fun w => (q w 0, n w 2)) fun a => f a.1 a.2
  | "step" =>
    let f := Printed.symplecticStep.eval Env.nil
    on (fun w => (p w 0, p w 4, q w 8, q w 10)) fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2
  | "orbit" =>
    let f := Printed.symplecticOrbit.eval Env.nil
    on (fun w => (p w 0, p w 4, q w 8, q w 10, n w 12)) fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  | "sqrt" => let f := Printed.sqrtIndex.eval Env.nil; on (fun w => (q w 0, n w 2, n w 3)) fun a => f a.1 a.2.1 a.2.2
  | "uni_cont" => let f := Printed.uniCont.eval Env.nil; on (fun w => (n w 0, n w 1)) fun a => f a.1 a.2
  | "banach" => let f := Printed.banachFixedPoint.eval Env.nil; on (fun w => (q w 0, n w 2, n w 3)) fun a => f a.1 a.2.1 a.2.2
  | "weierstrass" =>
    let f := Printed.weierstrassApprox.eval Env.nil
    on (fun w => (n w 0, n w 1, q w 2)) fun a => f a.1 a.2.1 a.2.2
  | "km" => let f := Printed.kmIter.eval Env.nil; on (fun w => (q w 0, n w 2)) fun a => f a.1 a.2
  | "taylor" => let f := Printed.expTaylor.eval Env.nil; on (fun w => (n w 0, q w 1)) fun a => f a.1 a.2
  | "picard" => let f := Printed.picardIter.eval Env.nil; on (fun w => (q w 0, n w 2)) fun a => f a.1 a.2
  | "newton" => let f := Printed.newtonIter.eval Env.nil; on (fun w => (q w 0, q w 2, n w 4)) fun a => f a.1 a.2.1 a.2.2
  | "ck" => let f := Printed.ckAdvection.eval Env.nil; on (fun w => (n w 0, n w 1)) fun a => f a.1 a.2
  | "harmonic" =>
    let f := Printed.harmonicTrajectory.eval Env.nil
    on (fun w => (p w 0, q w 4, n w 6)) fun a => f a.1 a.2.1 a.2.2
  | "heat" =>
    let f := Printed.heatDiffusion.eval Env.nil
    on (fun w => (q w 0, q w 2, q w 4, q w 6)) fun a => f a.1 a.2.1 a.2.2.1 a.2.2.2
  | _ => throw (IO.userError "bad name")
