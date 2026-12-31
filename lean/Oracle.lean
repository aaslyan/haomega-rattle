import Terms
import HAomega.EmitHaskell

/-!
`lean --run Oracle.lean haskell FILE` writes the Haskell module that HAomega's own printer makes for the pilots.
`lean --run Oracle.lean eval < CASES` answers the test cases by `Tm.eval`, for tests/differential.py.
-/

open HAomega

def riemannV := Pilots.riemannSqr.eval Env.nil
def stepV := Pilots.symplecticStep.eval Env.nil
def orbitV := Pilots.symplecticOrbit.eval Env.nil
def rootV := Pilots.sqrtIndex.eval Env.nil
def uniContV := Pilots.uniCont.eval Env.nil
def banachV := Pilots.banachFixedPoint.eval Env.nil
def weierstrassV := Pilots.weierstrassApprox.eval Env.nil
def kmV := Pilots.kmIter.eval Env.nil
def taylorV := Pilots.expTaylor.eval Env.nil
def picardV := Pilots.picardIter.eval Env.nil
def newtonV := Pilots.newtonIter.eval Env.nil
def ckV := Pilots.ckAdvection.eval Env.nil
def harmonicV := Pilots.harmonicTrajectory.eval Env.nil
def heatV := Pilots.heatDiffusion.eval Env.nil

def showQ (a : Q) : String := s!"{a.num} {a.denPred}"
def showPoint (a : Q × Q) : String := s!"{showQ a.1} {showQ a.2}"
def showCounted (a : Nat × Q) : String := s!"{a.1} {showQ a.2}"
def showState (s : (Q × Q) × (Q × Q)) : String := s!"{showQ s.1.1} {showQ s.1.2} {showQ s.2.1} {showQ s.2.2}"

def answer (name : String) (w : Array Int) : String :=
  let n (i : Nat) : Nat := w[i]!.toNat
  let q (i : Nat) : Q := ⟨w[i]!, n (i + 1)⟩
  let p (i : Nat) : Q × Q := (q i, q (i + 2))
  match name with
  | "riemann" => showQ (riemannV (q 0) (n 2))
  | "step" => showState (stepV (p 0) (p 4) (q 8) (q 10))
  | "orbit" => showState (orbitV (p 0) (p 4) (q 8) (q 10) (n 12))
  | "sqrt" => toString (rootV (q 0) (n 2) (n 3))
  | "uni_cont" => toString (uniContV (n 0) (n 1))
  | "banach" => showCounted (banachV (q 0) (n 2) (n 3))
  | "weierstrass" => showCounted (weierstrassV (n 0) (n 1) (q 2))
  | "km" => showQ (kmV (q 0) (n 2))
  | "taylor" => showQ (taylorV (n 0) (q 1))
  | "picard" => showQ (picardV (q 0) (n 2))
  | "newton" => showQ (newtonV (q 0) (q 2) (n 4))
  | "ck" => showQ (ckV (n 0) (n 1))
  | "harmonic" => showPoint (harmonicV (p 0) (q 4) (n 6))
  | "heat" => showQ (heatV (q 0) (q 2) (q 4) (q 6))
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
    ++ term "uniCont" Pilots.uniCont
    ++ term "banach" Pilots.banachFixedPoint
    ++ term "weierstrass" Pilots.weierstrassApprox
    ++ term "km" Pilots.kmIter
    ++ term "taylor" Pilots.expTaylor
    ++ term "picard" Pilots.picardIter
    ++ term "newton" Pilots.newtonIter
    ++ term "ck" Pilots.ckAdvection
    ++ term "harmonic" Pilots.harmonicTrajectory
    ++ term "heat" Pilots.heatDiffusion
    -- HAomega's printer writes `Tm.pred` as `predN` and its module doesn't define it.
    ++ "\npredN :: Integer -> Integer\npredN n = max 0 (n - 1)\n"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["haskell", file] => IO.FS.writeFile file haskell; return 0
  | ["eval"] => answerAll (← IO.getStdin) (← IO.getStdout); return 0
  | _ => return 2
