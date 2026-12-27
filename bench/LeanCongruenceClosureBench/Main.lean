import LeanCongruenceClosureBench.Workloads

/-! `lake exe bench [n] [rounds]` (defaults 10⁵ and 5). Prints the minimum times, and checks that all
implementations give the same answers, also compared with a brute-force closure on small inputs. -/

open LeanUnionFind LeanCongruenceClosure

/-- Applies `f` to `x` when the action runs. `x` is passed, so that it stays unshared. -/
@[noinline] def runNow {α β} (f : α → β) (x : α) : IO β := pure (f x)

@[specialize] def build {σ} [ops : Ops σ] (w : Work) : σ × Array Nat :=
  let s := w.consts.fold (init := (ops.empty, Array.emptyWithCapacity (w.consts + w.calls.size)))
    fun _ _ (s, ids) => let (s, n) := ops.const s; (s, ids.push n)
  w.calls.foldl (init := s) fun (s, ids) (f, args) =>
    let (s, n) := ops.call s ids[f]! (args.map (ids[·]!))
    (s, ids.push n)

@[specialize] def solve {σ} [ops : Ops σ] (w : Work) : σ × Array Nat → σ × List Bool
  | (s, ids) =>
    let s := w.merges.foldl (init := (s, [])) fun (s, l) (i, j) =>
      let (s, r) := ops.merge s ids[i]! ids[j]!; (s, r :: l)
    w.queries.foldl (init := s) fun (s, l) (i, j) =>
      let (s, r) := ops.same s ids[i]! ids[j]!; (s, r :: l)

/-- Times in ns of `build` and `solve`, and the answers. -/
@[specialize] def time {σ} [ops : Ops σ] (w : Work) : IO (Nat × Nat × List Bool) := do
  let t₀ ← IO.monoNanosNow
  let s ← runNow (build (ops := ops)) w
  let t₁ ← IO.monoNanosNow
  let (_, l) ← runNow (solve (ops := ops) w) s
  return (t₁ - t₀, (← IO.monoNanosNow) - t₁, l)

/-- The answers by brute force. -/
partial def brute (w : Work) : List Bool := Id.run do
  let calls := w.calls.mapIdx fun i (f, args) => (f, args.head!, w.consts + i)
  let mut uf := UF.init (w.consts + w.calls.size)
  let mut l := []
  for (i, j) in w.merges do
    uf := close calls uf
    l := (!(uf.same! i j).2) :: l
    uf := close calls (uf.union! i j).1
  for (i, j) in w.queries do l := (uf.same! i j).2 :: l
  return l
where
  close (calls : Array (Nat × Nat × Nat)) (uf : UF) : UF := Id.run do
    let mut uf := uf
    let mut changed := false
    for (f, a, n) in calls do
      for (g, b, m) in calls do
        if (uf.same! f g).2 && (uf.same! a b).2 && !(uf.same! n m).2 then
          uf := (uf.union! n m).1
          changed := true
    return if changed then close calls uf else uf

def impls : Array (String × (Work → IO (Nat × Nat × List Bool))) := #[
  ("cc", time (ops := ccOps)),
  ("reference", time (ops := Ref.ops)),
  ("rope", time (ops := ropeOps)),
  ("array", time (ops := arrayOps)),
  ("list mv", time (ops := listMoveOps)),
  ("array mv", time (ops := arrayMoveOps)),
  ("arr find", time (ops := arrayFindOps)),
  ("arr flat", time (ops := arrayFlatOps)),
  ("linked", time (ops := Linked.ops)),
  ("n-ary", time (ops := Nary.ops))]

def cell (s : String) : String := "".pushn ' ' (12 - s.length) ++ s

def main (args : List String) : IO UInt32 := do
  let n := (args[0]? >>= String.toNat?).getD 100000
  let rounds := (args[1]? >>= String.toNat?).getD 5
  let mut ok := true
  for seed in [0:200] do
    let w := small seed
    let l := brute w
    for (_, run) in impls do ok := ok && (← run w).2.2 == l
  IO.println s!"n = {n}, rounds = {rounds}, min ms to add + to merge and query"
  IO.println <| cell "" ++ String.join (impls.toList.map (cell ·.1))
  for w in works n do
    let mut best := impls.map fun _ => (0, 0)
    let mut answers := []
    for r in [0:rounds] do
      for i in [0:impls.size] do
        let (t₁, t₂, l) ← impls[i]!.2 w
        if r = 0 && i = 0 then answers := l
        ok := ok && l == answers
        best := best.modify i fun (a, b) => if r = 0 then (t₁, t₂) else (min a t₁, min b t₂)
    let show' (t : Nat) := s!"{t / 1000000}.{t / 100000 % 10}"
    IO.println <| cell w.name ++
      String.join (best.toList.map fun (a, b) => cell s!"{show' a}+{show' b}")
  IO.println (if ok then "answers: all agree" else "answers: MISMATCH")
  return if ok then 0 else 1
