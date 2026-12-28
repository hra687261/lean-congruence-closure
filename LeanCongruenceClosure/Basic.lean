import LeanCongruenceClosure.WF

namespace LeanCongruenceClosure

open LeanUnionFind

/-- A congruence closure over the nodes `0`, ..., `cc.size - 1`. A node is a constant, or the
application of a node to a node. Applications are curried, so `f a b` is `(f a) b`.

After an operation, use only the structure it returns. If the old one is still used later, the
result is correct, but the arrays are copied instead of being updated in place, which is slow. -/
structure CC where
  /-- The union-find classes. -/
  uf : UF
  /-- The function of each application. For a constant, the node itself. -/
  fn : Array Nat
  /-- The argument of each (curried) application. For a constant, the node itself. -/
  arg : Array Nat
  /-- What is needed to find congruent applications. -/
  index : Index

namespace CC

/-- Number of nodes. The nodes are `0`, ..., `cc.size - 1`. -/
abbrev size (cc : CC) : Nat := cc.uf.size

/-- The structure with no nodes. Use `addConst` and `addApp!` to add some. -/
def empty : CC where
  uf := .empty
  fn := #[]
  arg := #[]
  index := ⟨#[], #[], ∅⟩

/-- Adds a constant, alone in its class. Returns the new node, which is `cc.size`. -/
def addConst (cc : CC) : CC × Nat :=
  let (uf, node) := cc.uf.push
  ({ cc with
     uf
     fn := cc.fn.push node
     arg := cc.arg.push node
     index := { cc.index with
       redundant := cc.index.redundant.push false
       uses := cc.index.uses.push [] } }, node)

/-- Returns a node equal to the application of `f` to `a`, which must be nodes already. It's an
existing application if one is congruent to it, and otherwise a new node, alone in its class. -/
def addApp! (cc : CC) (f a : Nat) : CC × Nat :=
  let (uf, fnRep) := cc.uf.find! f
  let (uf, argRep) := uf.find! a
  let k := key fnRep argRep
  match cc.index.table[k]? with
  | some app => ({ cc with uf }, app)
  | none =>
    let (uf, app) := uf.push
    ({ uf
       fn := cc.fn.push f
       arg := cc.arg.push a
       index :=
         { redundant := cc.index.redundant.push false
           uses := ((cc.index.uses.modify fnRep (app :: ·)).modify argRep (app :: ·)).push []
           table := cc.index.table.insert k app } }, app)

/-- Returns the representative of the class of `i`. -/
def find! (cc : CC) (i : Nat) : CC × Nat :=
  let (uf, rep) := cc.uf.find! i
  ({ cc with uf }, rep)

/-- Rechecks the applications `todo`, whose keys may have changed because their class now has the
    representative `new`. Adds to `pending` the pairs of applications deduced to be congruent. -/
def recheck (uf : UF) (fn arg : Array Nat) (new : Nat) (todo : List Nat) (index : Index)
    (pending : List (Nat × Nat)) : Index × List (Nat × Nat) :=
  match todo with
  | [] => (index, pending)
  | app :: todo =>
    if index.redundant[app]! then recheck uf fn arg new todo index pending
    else
      let k := key (uf.rep fn[app]!) (uf.rep arg[app]!)
      -- the application with this key, or `app` itself if there is none
      let other := index.table.getD k app
      if other = app then
        -- `app` is added twice if its function and argument are in the same class, as in `f f`.
        -- It's harmless, and it can't really happen since such terms aren't well typed.
        let table := index.table.insert k app
        let uses := index.uses.modify new (app :: ·)
        recheck uf fn arg new todo { index with table, uses } pending
      else
        let redundant := index.redundant.set! app true
        recheck uf fn arg new todo { index with redundant } ((app, other) :: pending)

/-- Merges the classes of each pair in `pending`, and of the applications that become congruent. -/
partial def propagate (uf : UF) (fn arg : Array Nat) (index : Index)
    (pending : List (Nat × Nat)) : UF × Index :=
  match pending with
  | [] => (uf, index)
  | (i, j) :: pending =>
    let rep₁ := uf.rep i
    let rep₂ := uf.rep j
    if rep₁ = rep₂ then propagate uf fn arg index pending
    else
      let (uf, _) := uf.union! rep₁ rep₂
      -- union-find chooses which of the two stays the representative
      let new := uf.rep rep₁
      let old := if new = rep₁ then rep₂ else rep₁
      let todo := index.uses[old]!
      let uses := index.uses.set! old []
      let (index, pending) := recheck uf fn arg new todo { index with uses } pending
      propagate uf fn arg index pending

/-- Merges the classes of `i` and `j`, and of the applications that become congruent.
    Returns `true` iff `i` and `j` were in different classes. -/
def merge! (cc : CC) (i j : Nat) : CC × Bool :=
  let numClasses := cc.uf.numClasses
  let (uf, index) := propagate cc.uf cc.fn cc.arg cc.index [(i, j)]
  ({ cc with uf, index }, uf.numClasses != numClasses)

/-- Whether `i` and `j` are in the same class. -/
def same! (cc : CC) (i j : Nat) : CC × Bool :=
  let (uf, eq) := cc.uf.same! i j
  ({ cc with uf }, eq)

/-- The classes, as lists of nodes, for display. -/
def classes (cc : CC) : List (List Nat) :=
  cc.uf.classes

end CC

end LeanCongruenceClosure
