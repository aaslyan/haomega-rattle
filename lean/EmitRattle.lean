import HAomega.Realizability
import HAomega.Weierstrass

/-!
# From System T terms to Rattle

`emit` turns a closed HAomega term into four files of `crate/`:

- `src/NAME.rt`: first-order code without closures,
- `specs/NAME.antt`: the term itself, as a value of `Tm` in `specs/SystemT.antt`, and what the code computes,
- `proofs/NAME.antt`: that the code's answers are the term's,
- its part of `proofs/Invariants.antt`.

Nothing here is trusted for what the code computes, since AnTT checks it against the printed term. The printer of terms,
`printTm`, is trusted: it has to print the term that HAomega defines.

The term is evaluated symbolically into a graph whose equal nodes are shared. Arguments and loop variables stay unknown,
and functions are applied as they are met, so none is left. A value whose type carries no data (`unit`, and functions to
such a type) is dropped at once. What nothing uses is never printed, and what doesn't depend on a loop moves out of it.
-/

namespace EmitRattle
open HAomega

abbrev Id := Nat

/-- The types of data in the code. -/
inductive BTy | nat | rat | dyad
  deriving BEq, Hashable, Inhabited, Repr

inductive Op | succ | add | pred | sub | qnat | qadd | qsub | qmul | qdiv | qlt | dnat | dhalf | dtoq | binomial
  deriving BEq, Hashable, Inhabited, Repr

inductive Node
  /-- A part of an argument. -/
  | arg (i : Nat) (path : List Nat)
  /-- The index and the parts of the state of the open loop at a depth. -/
  | idx (depth : Nat)
  | acc (depth part : Nat) (ty : BTy)
  | lit (n : Nat)
  | op (f : Op) (xs : List Id)
  /-- `a` if `c` is 0, else `b`. -/
  | ite (c a b : Id)
  | loop (depth : Nat) (init step : List Id) (count : Id)
  | out (loop part : Id)
  deriving BEq, Hashable, Inhabited, Repr

structure Info where
  node : Node
  ty : BTy
  /-- The depths of the loops whose variables it uses, as bits. -/
  free : Nat
  deriving Inhabited

inductive Val
  | none
  | base (x : Id)
  | pair (a b : Val)
  | clo {Γ : List Ty} {a b : Ty} (body : Tm (a :: Γ) b) (env : List Val)
  deriving Inhabited

structure Graph where
  nodes : Array Info := #[]
  ids : Std.HashMap Node Id := {}
  depth : Nat := 0

abbrev M := StateT Graph (Except String)

/-! ## The graph -/

def info (x : Id) : M Info := return (← get).nodes[x]!

def intern (node : Node) (ty : BTy) (free : Nat) : M Id := do
  let g ← get
  if let some x := g.ids[node]? then return x
  set { g with nodes := g.nodes.push ⟨node, ty, free⟩, ids := g.ids.insert node g.nodes.size }
  return g.nodes.size

def freeOf (xs : List Id) : M Nat := do
  let mut f := 0
  for x in xs do f := f ||| (← info x).free
  return f

def lit (n : Nat) : M Id := intern (.lit n) .nat 0

def Op.ty : Op → BTy
  | .succ | .add | .pred | .sub | .qlt | .binomial => .nat
  | .qnat | .qadd | .qsub | .qmul | .qdiv | .dtoq => .rat
  | .dnat | .dhalf => .dyad

def mkOp (f : Op) (xs : List Id) : M Id := do
  let nodes ← xs.mapM fun x => return (← info x).node
  match f, xs, nodes with
  | .succ, _, [.lit n] => lit (n + 1)
  | .pred, _, [.lit n] => lit (n - 1)
  | .add, [_, y], [.lit 0, _] => return y
  | .add, [x, _], [_, .lit 0] => return x
  | .sub, [x, _], [_, .lit 0] => return x
  | .sub, _, [.lit 0, _] => lit 0
  | _, _, _ => intern (.op f xs) f.ty (← freeOf xs)

def isTest (x : Id) : M Bool := return match (← info x).node with | .op .qlt _ => true | _ => false

partial def mkIte (c a b : Id) : M Id := do
  if a == b then return a
  match (← info c).node with
  | .lit 0 => return a
  | .lit _ => return b
  | .ite c' x y =>
      match (← info x).node, (← info y).node with
      | .lit 0, .lit (_ + 1) => return ← mkIte c' a b
      | .lit (_ + 1), .lit 0 => return ← mkIte c' b a
      | _, _ => pure ()
  | _ => pure ()
  match (← info a).node, (← info b).node with
  | .lit 0, .lit 1 => if ← isTest c then return c
  | .lit 0, .op .pred [n] => if n == c then return b
  | _, _ => pure ()
  intern (.ite c a b) (← info a).ty (← freeOf [c, a, b])

/-! ## Evaluation -/

def erased : Ty → Bool
  | .unit => true
  | .arrow _ b => erased b
  | .prod a b => erased a && erased b
  | _ => false

partial def leaves : Val → Except String (List Id)
  | .none => return []
  | .base x => return [x]
  | .pair a b => return (← leaves a) ++ (← leaves b)
  | .clo .. => throw "a function is left where data is needed: a recursion at a function type isn't supported"

/-- The value of a type of data whose parts are given in order. -/
def rebuild : Ty → List Id → Except String (Val × List Id)
  | τ, xs => do
    if erased τ then return (.none, xs)
    match τ, xs with
    | .prod a b, xs =>
        let (u, xs) ← rebuild a xs
        let (v, xs) ← rebuild b xs
        return (.pair u v, xs)
    | .arrow .., _ => throw "a recursion at a function type isn't supported"
    | _, x :: xs => return (.base x, xs)
    | _, [] => throw "parts are missing"

def varIndex : {Γ : List Ty} → {τ : Ty} → Var Γ τ → Nat
  | _, _, .here => 0
  | _, _, .there v => varIndex v + 1

def printTy : Ty → Except String String
  | .unit => return "unit"
  | .nat => return "nat"
  | .rat => return "rat"
  | .dyad => return "dyad"
  | .arrow a b => return s!"(arrow {← printTy a} {← printTy b})"
  | .prod a b => return s!"(prod {← printTy a} {← printTy b})"
  | _ => throw "the term's type has ordinals or hydras"

/-- The term, in the syntax of `specs/SystemT.antt`. This is trusted. -/
def printTm : {Γ : List Ty} → {τ : Ty} → Tm Γ τ → Except String String
  | _, _, .var v => return s!"(varT {printVar v})"
  | _, _, .lam (a := a) t => return s!"(lamT {← printTy a} {← printTm t})"
  | _, _, .app f a => return s!"(appT {← printTm f} {← printTm a})"
  | _, _, .star => return "starT"
  | _, _, .pair a b => return s!"(pairT {← printTm a} {← printTm b})"
  | _, _, .fst t => return s!"(fstT {← printTm t})"
  | _, _, .snd t => return s!"(sndT {← printTm t})"
  | _, _, .zero => return "zeroT"
  | _, _, .succ t => return s!"(succT {← printTm t})"
  | _, _, .pred t => return s!"(predT {← printTm t})"
  | _, _, .add a b => return s!"(addT {← printTm a} {← printTm b})"
  | _, _, .recNat z s n => return s!"(recNatT {← printTm z} {← printTm s} {← printTm n})"
  | _, _, .qnat a => return s!"(qnatT {← printTm a})"
  | _, _, .qadd a b => return s!"(qaddT {← printTm a} {← printTm b})"
  | _, _, .qsub a b => return s!"(qsubT {← printTm a} {← printTm b})"
  | _, _, .qmul a b => return s!"(qmulT {← printTm a} {← printTm b})"
  | _, _, .qdiv a b => return s!"(qdivT {← printTm a} {← printTm b})"
  | _, _, .qlt a b => return s!"(qltT {← printTm a} {← printTm b})"
  | _, _, .dnat a => return s!"(dnatT {← printTm a})"
  | _, _, .dhalf a => return s!"(dhalfT {← printTm a})"
  | _, _, .dtoq a => return s!"(dtoqT {← printTm a})"
  | _, _, _ => throw "the term uses an operation that EmitRattle doesn't support"
where
  printVar : {Γ : List Ty} → {τ : Ty} → Var Γ τ → String
    | _, _, .here => "here"
    | _, _, .there v => s!"(there {printVar v})"

/-- A term in Lean's own notation, for `lean/Printed.lean`. -/
def leanTm : {Γ : List Ty} → {τ : Ty} → Tm Γ τ → Except String String
  | _, _, .var v => return s!"(.var {leanVar v})"
  | _, _, .lam (a := a) t => return s!"(.lam (a := {leanTy a}) {← leanTm t})"
  | _, _, .app (a := a) f x => return s!"(.app (a := {leanTy a}) {← leanTm f} {← leanTm x})"
  | _, _, .star => return ".star"
  | _, _, .pair a b => return s!"(.pair {← leanTm a} {← leanTm b})"
  | _, _, .fst (b := b) t => return s!"(.fst (b := {leanTy b}) {← leanTm t})"
  | _, _, .snd (a := a) t => return s!"(.snd (a := {leanTy a}) {← leanTm t})"
  | _, _, .zero => return ".zero"
  | _, _, .succ t => return s!"(.succ {← leanTm t})"
  | _, _, .pred t => return s!"(.pred {← leanTm t})"
  | _, _, .add a b => return s!"(.add {← leanTm a} {← leanTm b})"
  | _, _, .recNat z s n => return s!"(.recNat {← leanTm z} {← leanTm s} {← leanTm n})"
  | _, _, .qnat a => return s!"(.qnat {← leanTm a})"
  | _, _, .qadd a b => return s!"(.qadd {← leanTm a} {← leanTm b})"
  | _, _, .qsub a b => return s!"(.qsub {← leanTm a} {← leanTm b})"
  | _, _, .qmul a b => return s!"(.qmul {← leanTm a} {← leanTm b})"
  | _, _, .qdiv a b => return s!"(.qdiv {← leanTm a} {← leanTm b})"
  | _, _, .qlt a b => return s!"(.qlt {← leanTm a} {← leanTm b})"
  | _, _, .dnat a => return s!"(.dnat {← leanTm a})"
  | _, _, .dhalf a => return s!"(.dhalf {← leanTm a})"
  | _, _, .dtoq a => return s!"(.dtoq {← leanTm a})"
  | _, _, _ => throw "the term uses an operation that EmitRattle doesn't support"
where
  leanVar : {Γ : List Ty} → {τ : Ty} → Var Γ τ → String
    | _, _, .here => ".here"
    | _, _, .there v => s!"(.there {leanVar v})"
  leanTy : Ty → String
    | .arrow a b => s!"(.arrow {leanTy a} {leanTy b})"
    | .prod a b => s!"(.prod {leanTy a} {leanTy b})"
    | .unit => ".unit" | .nat => ".nat" | .rat => ".rat" | .dyad => ".dyad" | .ord => ".ord" | .hyd => ".hyd"

/-- Whether a term is HAomega's `tmBinom`. Nothing rests on this: the proof is about the printed term. -/
def isBinom {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) : Bool :=
  match printTm t, printTm (tmBinom (Γ := [])) with
  | .ok s, .ok s' => s == s'
  | _, _ => false

mutual
partial def eval {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (env : List Val) : M Val := do
  if erased τ then return .none
  match t with
  | .var v => return env[varIndex v]!
  | .lam body => return .clo body env
  -- A recursion at the type `nat → nat`, which has its own code.
  | .app (.app f a) b => do
      if isBinom f then return ← binary .binomial a b env
      apply (← apply (← eval f env) (← eval a env)) (← eval b env)
  | .app f a => apply (← eval f env) (← eval a env)
  | .pair a b => return .pair (← eval a env) (← eval b env)
  | .fst t => match ← eval t env with | .pair a _ => return a | _ => throw "fst of no pair"
  | .snd t => match ← eval t env with | .pair _ b => return b | _ => throw "snd of no pair"
  | .zero => return .base (← lit 0)
  | .succ a => unary .succ a env
  | .pred a => unary .pred a env
  | .add a b => binary .add a b env
  | .qnat a => unary .qnat a env
  | .qadd a b => binary .qadd a b env
  | .qsub a b => binary .qsub a b env
  | .qmul a b => binary .qmul a b env
  | .qdiv a b => binary .qdiv a b env
  | .qlt a b => binary .qlt a b env
  | .dnat a => unary .dnat a env
  | .dhalf a => unary .dhalf a env
  | .dtoq a => unary .dtoq a env
  | .recNat (τ := σ) z s n => recursion σ (← eval z env) (← eval s env) (← base n env)
  | _ => throw "the term uses an operation that EmitRattle doesn't support"

partial def base {Γ : List Ty} {τ : Ty} (t : Tm Γ τ) (env : List Val) : M Id := do
  match ← eval t env with | .base x => return x | _ => throw "a number was expected"

partial def unary {Γ : List Ty} {τ : Ty} (f : Op) (a : Tm Γ τ) (env : List Val) : M Val := do
  return .base (← mkOp f [← base a env])

partial def binary {Γ : List Ty} {σ τ : Ty} (f : Op) (a : Tm Γ σ) (b : Tm Γ τ) (env : List Val) : M Val := do
  return .base (← mkOp f [← base a env, ← base b env])

partial def apply (f a : Val) : M Val := do
  match f with
  | .clo body env => eval body (a :: env)
  | .none => return .none
  | _ => throw "an application of data"

partial def recursion (τ : Ty) (z s : Val) (n : Id) : M Val := do
  let step (k : Id) (v : Val) : M Val := do apply (← apply s (.base k)) v
  if let .lit m := (← info n).node then
    if m ≤ 16 then
      let mut v := z
      for k in [0:m] do v ← step (← lit k) v
      return v
  let init ← leaves z
  let d := (← get).depth
  modify ({ · with depth := d + 1 })
  let k ← intern (.idx d) .nat (1 <<< d)
  let parts ← init.zipIdx.mapM fun (x, j) => do intern (.acc d j (← info x).ty) (← info x).ty (1 <<< d)
  let next ← leaves (← step k (← rebuild τ parts).1)
  modify ({ · with depth := d })
  let shape xs : M Val := return (← rebuild τ xs).1
  -- A step that ignores the state is a test for 0.
  if !(← uses d next) then
    let last ← leaves (← step (← mkOp .pred [n]) z)
    return ← shape (← (init.zip last).mapM fun (a, b) => mkIte n a b)
  match init, next with
  | [x], [y] =>
      let same (z : Id) : Bool := parts == [z]
      match (← info y).node with
      | .op .pred [z] => if same z then return .base (← mkOp .sub [x, n])
      | .op .succ [z] => if same z then return .base (← mkOp .add [x, n])
      | _ => pure ()
  | _, _ => pure ()
  let free := (← freeOf (n :: init)) ||| (((← freeOf next) ||| (1 <<< d)) ^^^ (1 <<< d))
  let l ← intern (.loop d init next n) .nat free
  shape (← init.zipIdx.mapM fun (x, j) => do intern (.out l j) (← info x).ty free)
where
  /-- Whether the nodes use the state of the loop at depth `d`. -/
  uses (d : Nat) (roots : List Id) : M Bool := do
    let g ← get
    let mut todo := roots
    let mut seen : Std.HashSet Id := {}
    while !todo.isEmpty do
      let x := todo.head!
      todo := todo.tail!
      if seen.contains x || g.nodes[x]!.free &&& (1 <<< d) == 0 then continue
      seen := seen.insert x
      match g.nodes[x]!.node with
      | .acc e _ _ => if e == d then return true
      | .op _ xs => todo := xs ++ todo
      | .ite c a b => todo := c :: a :: b :: todo
      | .loop _ i s n => todo := n :: i ++ s ++ todo
      | .out l _ => todo := l :: todo
      | _ => pure ()
    return false
end

/-! ## What is used -/

abbrev Live := Std.HashMap Id (List Nat)

/-- The parts of each loop's state that the roots need. -/
partial def liveness (g : Graph) (roots : List Id) : Live := Id.run do
  let mut live : Live := {}
  let mut changed := true
  while changed do
    changed := false
    let mut todo := roots
    let mut seen : Std.HashSet Id := {}
    let mut owner : Std.HashMap Nat Id := {}
    for (l, parts) in live.toList do
      if let .loop d i s n := g.nodes[l]!.node then
        for x in reach g live [n] ++ reach g live (parts.map (i[·]!)) do todo := x :: todo
        for x in reach g live (parts.map (s[·]!)) do
          todo := x :: todo
          if let .acc e j _ := g.nodes[x]!.node then
            if e == d && !(live.getD l []).contains j then
              live := live.insert l ((j :: live.getD l []).mergeSort); changed := true
    for x in reach g live todo do
      if let .out l j := g.nodes[x]!.node then
        if !(live.getD l []).contains j then
          live := live.insert l ((j :: live.getD l []).mergeSort); changed := true
  return live
where
  reach (g : Graph) (live : Live) (roots : List Id) : List Id := Id.run do
    let mut todo := roots
    let mut seen : Std.HashSet Id := {}
    while !todo.isEmpty do
      let x := todo.head!
      todo := todo.tail!
      if seen.contains x then continue
      seen := seen.insert x
      match g.nodes[x]!.node with
      | .op _ xs => todo := xs ++ todo
      | .ite c a b => todo := c :: a :: b :: todo
      | .out l _ =>
          if let .loop _ i s n := g.nodes[l]!.node then
            let parts := live.getD l []
            todo := n :: parts.map (i[·]!) ++ parts.map (s[·]!) ++ todo
      | _ => pure ()
    return seen.toList

/-! ## Printing -/

/-- An expression in the code, and in the specs. -/
structure Text where
  rs : String
  spec : String
  deriving Inhabited

inductive Stmt
  /-- `name` is what a checked operation gives. -/
  | op (name : String) (f : Op) (xs : List Text)
  | call (name : String) (loop : Nat) (xs : List Text) (start : Text) (count : Text)
  deriving Inhabited

structure Fn where
  /-- The loop's depth, for a loop's step. -/
  scope : Option Nat
  names : Std.HashMap Id Text := {}
  params : Array (Id × String) := #[]
  stmts : Array Stmt := #[]
  temps : Nat := 0
  /-- The parts of the loop's state that are kept. -/
  kept : List Nat := []

structure LoopOut where
  number : Nat
  params : Array (Id × String)
  types : List BTy
  body : Array Stmt
  result : Text
  deriving Inhabited

structure Out where
  g : Graph
  live : Live
  loops : Array LoopOut := #[]
  numbers : Std.HashMap Id Nat := {}

abbrev P := StateT Out (Except String)

def BTy.rs : BTy → String | .nat => "u64" | .rat => "Q" | .dyad => "D"
def BTy.spec : BTy → String | .nat => "ℕ" | .rat => "Q" | .dyad => "D"

def tuple (xs : List String) : String := match xs with | [x] => x | _ => "(" ++ ", ".intercalate xs ++ ")"
def tupleRs (ts : List BTy) : String := tuple (ts.map BTy.rs)
def tupleSpec (ts : List BTy) : String :=
  match ts with | [t] => t.spec | _ => "(" ++ " × ".intercalate (ts.map BTy.spec) ++ ")"

/-- The function in the code, the checked one, the exact one, and the proof that joins them. The operations with no
checked version can't fail. -/
def Op.names : Op → String × String × String × String
  | .succ => ("natural::succ", "natural.checked_succ", "suc", "succ_gives")
  | .add => ("natural::add", "natural.checked_add", "natural.add", "add_nat_gives")
  | .pred => ("natural::pred", "", "natural.pred", "")
  | .sub => ("natural::sub", "", "natural.sub", "")
  | .qnat => ("rational::from_nat", "", "rational.from_nat", "")
  | .dnat => ("dyadic::from_nat", "", "dyadic.from_nat", "")
  | .qadd => ("rational::add", "rational.checked_add", "rational.add", "add_gives")
  | .qsub => ("rational::sub", "rational.checked_sub", "rational.sub", "sub_gives")
  | .qmul => ("rational::mul", "rational.checked_mul", "rational.mul", "mul_gives")
  | .qdiv => ("rational::div", "rational.checked_div", "rational.div", "div_gives")
  | .binomial => ("natural::binomial", "natural.checked_binomial", "natural.binomial", "binomial_gives")
  | .qlt => ("rational::less", "rational.checked_less", "rational.less", "less_gives")
  | .dhalf => ("dyadic::half", "dyadic.checked_half", "dyadic.half", "half_gives")
  | .dtoq => ("dyadic::to_q", "dyadic.checked_to_q", "dyadic.to_q", "to_q_gives")

def Op.fails (f : Op) : Bool := f.names.2.1 != ""

def join (f : String) (xs : List String) : String := " ".intercalate (f :: xs)

mutual
partial def text (x : Id) : StateT Fn P Text := do
  if let some t := (← get).names[x]? then return t
  let t ← make x
  modify fun s => { s with names := s.names.insert x t }
  return t

partial def make (x : Id) : StateT Fn P Text := do
  let out : Out ← getThe Out
  let i := out.g.nodes[x]!
  let fn ← getThe Fn
  if let .lit n := i.node then return ⟨toString n, toString n⟩
  if let some d := fn.scope then
    if i.free &&& (1 <<< d) == 0 then
      let name := s!"p{fn.params.size}"
      set { fn with params := fn.params.push (x, name) }
      return ⟨name, name⟩
  match i.node with
  | .arg i path => let n := path.foldl (fun s p => s!"{s}.{p}") s!"a{i}"; return ⟨n, n⟩
  | .idx _ => return ⟨"k", "k"⟩
  | .acc _ j _ =>
      let n := match fn.kept with | [_] => "s" | parts => s!"s.{parts.idxOf j}"
      return ⟨n, n⟩
  | .lit n => return ⟨toString n, toString n⟩
  | .op f xs => do
      let ts ← xs.mapM text
      if f.fails then
        let n ← fresh
        modify fun s => { s with stmts := s.stmts.push (.op n f ts) }
        return ⟨n, n⟩
      return ⟨s!"{f.names.1}({", ".intercalate (ts.map (·.rs))})", s!"({join f.names.2.2.1 (ts.map (·.spec))})"⟩
  | .ite c a b => do
      let c ← text c; let a ← text a; let b ← text b
      return ⟨s!"(if {c.rs} == 0 \{ {a.rs} } else \{ {b.rs} })", s!"(cond (eqb {c.spec} 0) {a.spec} {b.spec})"⟩
  | .out l j => do
      let parts := out.live.getD l []
      let t ← text l
      match parts with
      | [_] => return t
      | _ => return ⟨s!"{t.rs}.{parts.idxOf j}", s!"{t.spec}.{parts.idxOf j}"⟩
  | .loop d init step count => do
      let parts := out.live.getD x []
      let number ← match (← getThe Out).numbers[x]? with
        | some n => pure n
        | none => do
            let ((result : List Text), (body : Fn)) ← StateT.run (m := P)
              (do parts.mapM fun j => text step[j]!) { scope := some d, kept := parts }
            let o ← getThe Out
            let n := o.loops.size
            let made : LoopOut :=
              { number := n, params := body.params, types := parts.map fun j => o.g.nodes[init[j]!]!.ty,
                body := body.stmts, result := ⟨tuple (result.map (·.rs)), tuple (result.map (·.spec))⟩ }
            modifyThe Out fun o => { o with loops := o.loops.push made, numbers := o.numbers.insert x n }
            pure n
      let loop := (← getThe Out).loops[number]!
      let xs ← loop.params.toList.mapM fun (x, _) => text x
      let start ← parts.mapM fun j => text init[j]!
      let count ← text count
      let n ← fresh
      modify fun s =>
        { s with stmts := s.stmts.push (.call n number xs ⟨tuple (start.map (·.rs)), tuple (start.map (·.spec))⟩ count) }
      return ⟨n, n⟩

partial def fresh : StateT Fn P String := do
  let s ← getThe Fn
  set { s with temps := s.temps + 1 }
  return s!"t{s.temps}"
end

def Stmt.name : Stmt → String | .op n .. | .call n .. => n

def Stmt.rs : Stmt → String
  | .op _ f xs => s!"{f.names.1}({", ".intercalate (xs.map (·.rs))})"
  | .call _ l xs start count => s!"loop{l}({", ".intercalate (xs.map (·.rs) ++ [start.rs, count.rs])})"

def Stmt.args : Stmt → List String
  | .op _ _ xs => xs.map (·.spec)
  | .call _ _ xs start count => xs.map (·.spec) ++ [start.spec, count.spec]

def Stmt.checked (s : Stmt) : String :=
  join (match s with | .op _ f _ => f.names.2.1 | .call _ l .. => s!"loop{l}") s.args

def Stmt.exact (s : Stmt) : String :=
  join (match s with | .op _ f _ => f.names.2.2.1 | .call _ l .. => s!"loop{l}_exact") s.args

def Stmt.gives (s : Stmt) : String :=
  join (match s with | .op _ f _ => f.names.2.2.2 | .call _ l .. => s!"loop{l}_gives") s.args

def bodyRs (stmts : List Stmt) (result : Text) : String :=
  String.join (stmts.map fun s => s!"    let Some({s.name}) = {s.rs} else \{ return None; };\n") ++ s!"    Some({result.rs})\n"

def bodyChecked (indent sep : String) (stmts : List Stmt) (result : Text) : String :=
  String.join (stmts.map fun s => s!"{indent}bind ({s.checked}) λ {s.name}.{sep}") ++ s!"{indent}Some {result.spec}"

def bodyExact (stmts : List Stmt) (result : Text) : String :=
  String.join (stmts.map fun s => s!"    let {s.name} = {s.exact} in\n") ++ s!"    {result.spec}"

def bodyGives (stmts : List Stmt) (result : Text) : String :=
  let lets := String.join (stmts.map fun s => s!"    let {s.name} = {s.exact} in\n")
  let rec go : List Stmt → String
    | [] => s!"    gives_some {result.spec}"
    | s :: rest =>
        s!"    gives_bind \{next = λ {s.name}. {bodyChecked "" " " rest result}}\n      ({s.gives}) (\n{go rest})"
  lets ++ go stmts

/-- Breaks a long line at its spaces. -/
def wrap (indent text : String) : String := Id.run do
  let mut out := ""
  let mut line := indent
  for w in text.splitOn " " do
    if line.length + w.length > 110 then
      out := out ++ line ++ "\n"; line := indent
    line := if line == indent then line ++ w else line ++ " " ++ w
  return out ++ line

/-- A type of data, in the code and in the specs. -/
def dataTy : Ty → Except String Text
  | .nat => return ⟨"u64", "ℕ"⟩
  | .rat => return ⟨"Q", "Q"⟩
  | .dyad => return ⟨"D", "D"⟩
  | .prod a b => do
      let s ← dataTy a; let t ← dataTy b
      return ⟨s!"({s.rs}, {t.rs})", s!"({s.spec} × {t.spec})"⟩
  | _ => throw "an argument or the result isn't data: apply the term to its operators first"

def splitArrows : Ty → List Ty × Ty
  | .arrow a b => let (xs, r) := splitArrows b; (a :: xs, r)
  | τ => ([], τ)

partial def argument (i : Nat) (path : List Nat) : Ty → M Val
  | .prod a b => return .pair (← argument i (path ++ [0]) a) (← argument i (path ++ [1]) b)
  | .nat => return .base (← intern (.arg i path) .nat 0)
  | .rat => return .base (← intern (.arg i path) .rat 0)
  | .dyad => return .base (← intern (.arg i path) .dyad 0)
  | _ => throw "an argument isn't data: apply the term to its operators first"

/-- The result, in the nesting of its type. -/
partial def shapeText : Val → StateT Fn P Text
  | .base x => text x
  | .pair a b => do
      let s ← shapeText a; let t ← shapeText b
      return ⟨s!"({s.rs}, {t.rs})", s!"({s.spec}, {t.spec})"⟩
  | _ => throw "the result isn't data"

structure Files where
  code : String
  spec : String
  proof : String
  invariants : String

/-- `name` is that of the module in the code, and `file` that of the files in `specs/` and `proofs/`. With `byHand`,
`proofs/FILETerm.antt` has the proof that what the code computes is the term's value, and otherwise `refl` is it. -/
def emit {τ : Ty} (name file about : String) (t : Tm [] τ) (byHand : Bool := false) : Except String Files := do
  let (args, result) := splitArrows τ
  let run : M Val := do
    let mut v ← eval t []
    for (a, i) in args.zipIdx do v ← apply v (← argument i [] a)
    return v
  let (value, g) ← run.run {}
  let out : Out := { g, live := liveness g (← leaves value) }
  let ((res, fn), out) ← ((shapeText value).run { scope := none }).run out
  let loops := out.loops.toList
  let stmts := fn.stmts.toList
  let argTys ← args.mapM dataTy
  let resTy ← dataTy result
  let names := (List.range args.length).map (s!"a{·}")
  let sigRs := ", ".intercalate ((names.zip argTys).map fun (n, t) => s!"{n}: {t.rs}")
  let sigSpec := String.join ((names.zip argTys).map fun (n, t) => s!"({n} : {t.spec}) ")
  let arrows := String.join (argTys.map fun t => t.spec ++ " → ")
  let lhs := " ".intercalate names
  let paramsOf (l : LoopOut) := l.params.toList.map fun (x, n) => (n, g.nodes[x]!.ty)
  let warn (c : String) := s!"{c} Generated by lean/EmitRattle.lean from {about}. Don't edit.\n"
  let mut code := warn "//" ++ "\nuse crate::rational;\nuse crate::rational::Q;\n"
  if (reprStr (g.nodes.toList.map (·.ty))).splitOn "dyad" |>.length |> (· > 1) then
    code := code ++ "use crate::dyadic;\nuse crate::dyadic::D;\n"
  let all := String.join (loops.map fun l => bodyRs l.body.toList l.result) ++ bodyRs stmts res
  if (all.splitOn "natural::").length > 1 then code := code ++ "use crate::natural;\n"
  let mut spec := warn "--" ++ s!"from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use Option, Some, [], cond, eqb, ℕ
from Rattle.engines.specs.Looping use iterate
from Rattle.engines.specs.Rational use bind
from Rattle.engines.specs.SystemT use
    Tm, addT, appT, arrow, dhalfT, dnatT, dtoqT, dyad, fstT, here, lamT, nat, nat_rec, pairT, predT, prod, qaddT,
    qdivT, qltT, qmulT, qnatT, qsubT, rat, recNatT, run, sndT, starT, succT, there, unit, varT, zeroT
from Rattle.engines.types use dyadic-D as D, rational-Q as Q
use Rattle.engines.specs.Dyadic as dyadic
use Rattle.engines.specs.Natural as natural
use Rattle.engines.specs.Rational as rational

-- The System T term.
abbrev pub term : Tm [] {← printTy τ}
term =
{wrap "    " (← printTm t)}

-- Its value.
abbrev pub exact : {arrows}{resTy.spec}
exact {lhs} = {join "run term" names}

-- ---- What the code computes: `None` if a number on the way doesn't fit
"
  let mut proof := warn "--" ++ s!"from RattleGenerated.Prelude use ThisTarget
mod {file} ⦃this_target : ThisTarget⦄ where

from Prim.Native.Nat use suc, zero
from RattleGenerated.Prelude use Option, Some, cond, eqb, refl, ℕ, ◌≡◌
from Rattle.engines.crate.needs use {name}-run-returns-clause-exact-goal
from Rattle.engines.crate.proofs.Giving use
    add_gives, add_nat_gives, binomial_gives, div_gives, half_gives, less_gives, mul_gives, sub_gives, succ_gives, to_q_gives
from Rattle.engines.crate.proofs.Rounds use Gives, gives_bind, gives_iterate, gives_some
from Rattle.engines.specs.{file} use *
from Rattle.engines.specs.Rational use bind
from Rattle.engines.types use dyadic-D as D, rational-Q as Q
from std.Path use sym, ◌∙◌
use Rattle.engines.specs.Dyadic as dyadic
use Rattle.engines.specs.Natural as natural
use Rattle.engines.specs.Rational as rational
HAND
"
  let mut invariants := ""
  let mut exacts := "\n-- ---- The same on numbers without bounds\n"
  let mut used := ["checked", "exact", "normal"]
  for l in loops do
    let ps := paramsOf l
    let s := s!"loop{l.number}"
    used := used ++ [s, s ++ "_exact", s ++ "_step", s ++ "_step_exact"]
    let stateRs := tupleRs l.types
    let stateSpec := tupleSpec l.types
    let psRs := String.join (ps.map fun (n, t) => s!"{n}: {t.rs}, ")
    let psSpec := String.join (ps.map fun (n, t) => s!"({n} : {t.spec}) ")
    let psArrows := String.join (ps.map fun (_, t) => s!"{t.spec} → ")
    let pn := ps.map (·.1)
    let given := String.join (pn.map (s!"{·} "))
    let step := join (s ++ "_step") pn
    let stepExact := join (s ++ "_step_exact") pn
    code := code ++ s!"
fn {s}_step({psRs}k: u64, s: {stateRs}) -> Option<{stateRs}>
    ensures \{ result ≡ {join s!"specs.{name}.{s}_step" (pn ++ ["k", "s"])} }
\{
{bodyRs l.body.toList l.result}}

fn {s}({psRs}start: {stateRs}, n: u64) -> Option<{stateRs}>
    ensures \{ result ≡ {join s!"specs.{name}.{s}" (pn ++ ["start", "n"])} }
\{
    let mut s = start;
    let mut k = 0;
    while k < n \{
        let Some(next) = {s}_step({String.join (pn.map (s!"{·}, "))}k, s) else \{ return None; };
        s = next;
        k += 1;
    }
    Some(s)
}
"
    spec := spec ++ s!"
abbrev pub {s}_step : {psArrows}ℕ → {stateSpec} → Option {stateSpec}
{s}_step {given}k s =
{bodyChecked "    " "\n" l.body.toList l.result}

abbrev pub {s} : {psArrows}{stateSpec} → ℕ → Option {stateSpec}
{s} {given}start n = iterate ({step}) start n
"
    exacts := exacts ++ s!"
abbrev pub {s}_step_exact : {psArrows}ℕ → {stateSpec} → {stateSpec}
{s}_step_exact {given}k s =
{bodyExact l.body.toList l.result}

abbrev pub {s}_exact : {psArrows}{stateSpec} → ℕ → {stateSpec}
{s}_exact {given}start n = nat_rec start ({stepExact}) n
"
    proof := proof ++ s!"
{s}_step_gives : {psSpec}(k : ℕ) (s : {stateSpec}) → Gives ({step} k s) ({stepExact} k s)
{s}_step_gives {given}k s =
{bodyGives l.body.toList l.result}

{s}_gives : {psSpec}(start : {stateSpec}) (n : ℕ) → Gives ({join s (pn ++ ["start", "n"])}) ({join (s ++ "_exact") (pn ++ ["start", "n"])})
{s}_gives {given}start n =
    gives_iterate \{try = {step}} \{step = {stepExact}} ({join (s ++ "_step_gives") pn}) n
"
    let now := join s!"{name}.{s}_step" (pn.map (s!"now.{·}"))
    let field := if ps.isEmpty then s!"{name}.{s}_step" else s!"({now})"
    invariants := invariants ++ s!"
abbrev pub {name}-{s} \{𝓁} : given.{name}-{s}-given \{𝓁, _}
{name}-{s} = record \{
  loop-k = λ now. (iterate {field} now.start now.k ≡ Some now.s) × (now.k ≤ now.n);
  loop-k-measure = λ now. now.n - now.k;
}
"
  code := code ++ s!"
fn checked({sigRs}) -> Option<{resTy.rs}>
    ensures \{ result ≡ {join s!"specs.{name}.checked" names} }
\{
{bodyRs stmts res}}

/// `exact` says that the answer is the value of `specs.{name}.term`, and `checked` when there is one.
pub fn run({sigRs}) -> Option<{resTy.rs}>
    ensures checked \{ result ≡ {join s!"specs.{name}.checked" names} }
    ensures exact \{ (v : _) → result ≡ Some v → v ≡ {join s!"specs.{name}.exact" names} }
\{
    checked({", ".intercalate names})
}
"
  spec := spec ++ s!"
abbrev pub checked : {arrows}Option {resTy.spec}
checked {lhs} =
{bodyChecked "    " "\n" stmts res}
{exacts}
abbrev pub normal : {arrows}{resTy.spec}
normal {lhs} =
{bodyExact stmts res}
"
  let same := if byHand then join "normal_is_term" names else "refl"
  proof := proof ++ s!"
normal_gives : {sigSpec}→ Gives ({join "checked" names}) ({join "normal" names})
normal_gives {lhs} =
{bodyGives stmts res}

same_value : {sigSpec}→ {join "normal" names} ≡ {join "exact" names}
same_value {lhs} = {same}

pub sound : {sigSpec}→ Gives ({join "checked" names}) ({join "exact" names})
sound {lhs} v found = normal_gives {lhs} v found ∙ same_value {lhs}

pub {name}-run-returns-clause-exact \{𝓁} : {name}-run-returns-clause-exact-goal \{𝓁}
{name}-run-returns-clause-exact known v found =
    {join "sound" (names.map (s!"known.args.{·}"))} v (sym known.checked.ensures.value ∙ found)
"
  proof := proof.replace s!"specs.{file} use *" s!"specs.{file} use {", ".intercalate used}"
  proof := proof.replace "\nHAND\n" (if byHand then s!"\nfrom Rattle.engines.crate.proofs.{file}Term use normal_is_term\n" else "\n")
  return ⟨code, spec, proof, invariants⟩

end EmitRattle
