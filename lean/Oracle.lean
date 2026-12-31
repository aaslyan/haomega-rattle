import Terms
import HAomega.EmitHaskell

/-!
`lean --run Oracle.lean haskell FILE` writes the Haskell module that HAomega's own printer makes for the pilots.
`lean --run Oracle.lean eval < CASES` answers the test cases by `Tm.eval`, for tests/differential.py.
-/

open HAomega

def riemann := Pilots.riemannSqr.eval Env.nil
def step := Pilots.symplecticStep.eval Env.nil
def orbit := Pilots.symplecticOrbit.eval Env.nil
def root := Pilots.sqrtIndex.eval Env.nil

def showQ (a : Q) : String := s!"{a.num} {a.denPred}"
def showState (s : (Q × Q) × (Q × Q)) : String := s!"{showQ s.1.1} {showQ s.1.2} {showQ s.2.1} {showQ s.2.2}"

def answer (name : String) (w : Array Int) : String :=
  let n (i : Nat) : Nat := w[i]!.toNat
  let q (i : Nat) : Q := ⟨w[i]!, n (i + 1)⟩
  let p (i : Nat) : Q × Q := (q i, q (i + 2))
  match name with
  | "riemann" => showQ (riemann (q 0) (n 2))
  | "step" => showState (step (p 0) (p 4) (q 8) (q 10))
  | "orbit" => showState (orbit (p 0) (p 4) (q 8) (q 10) (n 12))
  | "sqrt" => toString (root (q 0) (n 2) (n 3))
  | "momentum" => showQ (Q.sub (Q.mul (q 0) (q 6)) (Q.mul (q 2) (q 4)))
  | "add" => showQ (Q.add (q 0) (q 2))
  | "sub" => showQ (Q.sub (q 0) (q 2))
  | "mul" => showQ (Q.mul (q 0) (q 2))
  | "div" => showQ (Q.div (q 0) (q 2))
  | "less" => toString (Q.ltN (q 0) (q 2))
  | _ => "bad name"

partial def answerAll (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  match line.trim.splitOn " " with
  | name :: rest => output.putStrLn (answer name (rest.map String.toInt!).toArray)
  | [] => pure ()
  answerAll input output

def haskell : String :=
  let term {τ : Ty} (name : String) (t : Tm [] τ) : String :=
    s!"\n{name} :: {EmitHaskell.hsTy τ}\n{name} = {EmitHaskell.hsTm t 0}\n"
  EmitHaskell.moduleFor "Pilots" "riemann" Pilots.riemannSqr ++ term "step" Pilots.symplecticStep
    ++ term "orbit" Pilots.symplecticOrbit ++ term "root" Pilots.sqrtIndex

def main (args : List String) : IO UInt32 := do
  match args with
  | ["haskell", file] => IO.FS.writeFile file haskell; return 0
  | ["eval"] => answerAll (← IO.getStdin) (← IO.getStdout); return 0
  | _ => return 2
