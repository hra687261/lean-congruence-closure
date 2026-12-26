import LeanUnionFind
import Std.Data.HashMap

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
  /-- Whether to skip the application, because another one has the same key.
  Example: once `a = b`, one of `f a` and `f b` is redundant (the one not containing the
  representative) . -/
  redundant : Array Bool
  /-- For each representative, the applications that use its class, as function or argument.
  Example: `f a` is in `uses[f]` and `uses[a]`. Their keys change when the class is merged. -/
  uses : Array (List Nat)
  /-- Maps `key f a` to the application of `f` to `a`, where `f` and `a` are representatives.
  Example: once `a = b`, with `a` the representative, looking up `f b` finds `f a`. -/
  table : Std.HashMap Nat Nat

/-- Encodes two numbers as one. Different pairs have different keys. -/
@[inline] def key (a b : Nat) : Nat :=
  if a < b then b * b + a else a * a + a + b

namespace CC

/-- Number of nodes. The nodes are `0`, ..., `cc.size - 1`. -/
abbrev size (cc : CC) : Nat := cc.uf.size

/-- The structure with no nodes. Use `addConst` and `addApp` to add some. -/
def empty : CC where
  uf := .empty
  fn := #[]
  arg := #[]
  redundant := #[]
  uses := #[]
  table := ∅

/-- Adds a constant, alone in its class. Returns the new node, which is `cc.size`. -/
def addConst (cc : CC) : CC × Nat :=
  let (uf, node) := cc.uf.push
  ({ cc with
     uf
     fn := cc.fn.push node
     arg := cc.arg.push node
     redundant := cc.redundant.push false
     uses := cc.uses.push [] }, node)

/-- Returns a node equal to the application of `f` to `a`, which must be nodes already. It's an
existing application if one is congruent to it, and otherwise a new node, alone in its class. -/
def addApp (cc : CC) (f a : Nat) : CC × Nat :=
  let (uf, rep₁) := cc.uf.find! f
    let (uf, rep₂) := uf.find! a
    let k := key rep₁ rep₂
  match cc.table[k]? with
  | some node => ({ cc with uf }, node)
    | none =>
      let (uf, node) := uf.push
      ({ uf
       fn := cc.fn.push f
       arg := cc.arg.push a
       redundant := cc.redundant.push false
       uses := ((cc.uses.modify rep₁ (node :: ·)).modify rep₂ (node :: ·)).push []
       table := cc.table.insert k node }, node)

/-- Returns the representative of the class of `i`. -/
def find (cc : CC) (i : Nat) : CC × Nat :=
  let (uf, rep) := cc.uf.find! i
  ({ cc with uf }, rep)

/-- Whether `i` and `j` are in the same class. -/
def same (cc : CC) (i j : Nat) : CC × Bool :=
  let (uf, eq) := cc.uf.same! i j
  ({ cc with uf }, eq)

end CC

end LeanCongruenceClosure
