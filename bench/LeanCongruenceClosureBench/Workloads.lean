import LeanCongruenceClosureBench.Reference

/-! The inputs. Nodes are named by their position: the constants first, then the calls. -/

structure Work where
  name : String
  consts : Nat
  calls : Array (Nat × List Nat)
  merges : Array (Nat × Nat)
  queries : Array (Nat × Nat)

abbrev Rand := StateM StdGen

/-- A number below `n`. -/
def rand (n : Nat) : Rand Nat := modifyGet fun g => randNat g 0 (n - 1)

def randPairs (m lo hi : Nat) : Rand (Array (Nat × Nat)) :=
  (Array.range m).mapM fun _ => return (lo + (← rand (hi - lo)), lo + (← rand (hi - lo)))

/-- Applications of earlier nodes, then random merges. -/
def random (n : Nat) : Rand Work := do
  let k := n / 4
  let calls ← (Array.range (n - k)).mapM fun i => return (← rand 64, [← rand (k + i)])
  return ⟨"random", k, calls, ← randPairs (n / 8) 0 n, ← randPairs 1000 0 n⟩

/-- The chains `f (… (f a))` and `f (… (f b))`, then `a = b`. -/
def chain (n : Nat) : Rand Work := do
  let h := n / 2
  let from' (a first : Nat) : Array (Nat × List Nat) :=
    (Array.range h).map fun i => (0, [if i = 0 then a else first + i - 1])
  return ⟨"chain", 3, from' 1 3 ++ from' 2 (3 + h), #[(1, 2)], ← randPairs 1000 0 (3 + 2 * h)⟩

/-- `f x` for all `f` and `x`, then merges of the `x`, then of the `f`. -/
def grid (n : Nat) : Rand Work := do
  let s := n.sqrt
  let calls := (Array.range s).flatMap fun f => (Array.range s).map fun x => (f, [s + x])
  let xs ← randPairs (4 * s) s (2 * s)
  let fs ← randPairs (4 * s) 0 s
  return ⟨"grid", 2 * s, calls, xs ++ fs, ← randPairs 1000 0 (2 * s + s * s)⟩

/-- `f x` for one `f` and many `x`, then merges of the `x`, two classes of the same size at a time. -/
def pairs (n : Nat) : Rand Work := do
  let h := n / 2
  let merges := (List.range (h.log2 + 1)).toArray.flatMap fun e =>
    let d := 2 ^ e
    (Array.range (h / (2 * d))).map fun i => (1 + 2 * d * i, 1 + 2 * d * i + d)
  return ⟨"pairs", h + 1, (Array.range h).map fun x => (0, [x + 1]), merges, ← randPairs 1000 0 n⟩

/-- `random`, then mostly queries. -/
def queries (n : Nat) : Rand Work := do
  return { ← random n with name := "queries", queries := ← randPairs (4 * n) 0 n }

/-- Calls with `k` arguments each, then merges of these arguments. -/
def calls (k n : Nat) : Rand Work := do
  let m := n / k
  let c := 2 * m.sqrt + 64
  let calls ← (Array.range m).mapM fun _ =>
    return (← rand 64, ← (List.range k).mapM fun _ => return 64 + (← rand (c - 64)))
  return ⟨s!"{k} args", c, calls, ← randPairs c 64 c, ← randPairs 1000 0 (c + m)⟩

def works (n : Nat) : Array Work :=
  #[random n, chain n, grid n, pairs n, queries n, calls 1 n, calls 2 n, calls 4 n, calls 8 n].map
    fun w => (w.run (mkStdGen 7)).1

/-- A small input, with many merges by congruence. -/
def small (seed : Nat) : Work := Prod.fst <| Id.run <| StateT.run (s := mkStdGen seed) do
  let k := 2 + (← rand 6)
  let calls ← (Array.range 30).mapM fun i => return (← rand (k + i), [← rand (k + i)])
  return ⟨"small", k, calls, ← randPairs 8 0 (k + 30), ← randPairs 200 0 (k + 30)⟩
