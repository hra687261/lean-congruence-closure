import LeanCongruenceClosure

/-! The operations timed, for this library and for the original algorithm (unchecked reads). -/

open LeanUnionFind LeanCongruenceClosure Std

/-- The operations timed. -/
class Ops (σ : Type) where
  empty : σ
  const : σ → σ × Nat
  app : σ → Nat → Nat → σ × Nat
  merge : σ → Nat → Nat → σ × Bool
  same : σ → Nat → Nat → σ × Bool

@[reducible] def ccOps : Ops CC :=
  ⟨CC.empty, CC.addConst, CC.addApp!, CC.merge!, CC.same!⟩

@[reducible] def explainOps : Ops (ExplainCC Unit) :=
  ⟨ExplainCC.empty, ExplainCC.addConst, ExplainCC.addApp!, (·.merge! · ·), ExplainCC.same!⟩

/-! ## The original algorithm: an array of representatives, and the nodes of each class -/

structure Ref where
  rep : Array Nat
  nodes : Array (List Nat)
  size : Array Nat
  uses : Array (List (Nat × Nat × Nat))
  table : HashMap (Nat × Nat) (Nat × Nat × Nat)

namespace Ref

def const (s : Ref) : Ref × Nat :=
  let n := s.rep.size
  ({ s with rep := s.rep.push n, nodes := s.nodes.push [n], size := s.size.push 1,
            uses := s.uses.push [] }, n)

def app (s : Ref) (f a : Nat) : Ref × Nat :=
  let k := (s.rep[f]!, s.rep[a]!)
  match s.table[k]? with
  | some (_, _, n) => (s, n)
  | none =>
    let (s, n) := s.const
    let e := (f, a, n)
    ({ s with uses := (s.uses.modify k.1 (e :: ·)).modify k.2 (e :: ·),
              table := s.table.insert k e }, n)

partial def propagate (s : Ref) : List (Nat × Nat) → Ref
  | [] => s
  | (i, j) :: pending =>
    let a := s.rep[i]!
    let b := s.rep[j]!
    if a == b then propagate s pending else
    let (old, new) := if s.size[a]! ≤ s.size[b]! then (a, b) else (b, a)
    let moved := s.nodes[old]!
    let todo := s.uses[old]!
    let s := { s with
      rep := moved.foldl (·.set! · new) s.rep
      nodes := (s.nodes.set! old []).modify new (moved.foldl (fun l n => n :: l))
      size := s.size.set! new (s.size[a]! + s.size[b]!)
      uses := s.uses.set! old [] }
    let (s, pending) := todo.foldl (init := (s, pending)) fun (s, pending) (f, a, n) =>
      let k := (s.rep[f]!, s.rep[a]!)
      match s.table[k]? with
      | some (_, _, m) => (s, (n, m) :: pending)
      | none => ({ s with table := s.table.insert k (f, a, n),
                          uses := s.uses.modify new ((f, a, n) :: ·) }, pending)
    propagate s pending

@[reducible] def ops : Ops Ref where
  empty := ⟨#[], #[], #[], #[], ∅⟩
  const := const
  app := app
  merge s i j := let r := s.rep[i]! != s.rep[j]!; (s.propagate [(i, j)], r)
  same s i j := let r := s.rep[i]! == s.rep[j]!; (s, r)

end Ref
