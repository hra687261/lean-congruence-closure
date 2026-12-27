import LeanUnionFind
import Std.Data.HashMap

/-! # The congruence closure invariant

`WF` ("well-formed") is stated on plain data. -/

namespace LeanCongruenceClosure

open LeanUnionFind

/-- Node `n` is the application of `f` to `a`. A constant is its own function. -/
def App (fn arg : Array Nat) (f a n : Nat) : Prop :=
  fn[n]? = some f ∧ arg[n]? = some a ∧ f ≠ n

/-- What follows from `R` by equivalence and by congruence, where `App f a n` means that `n` is the
application of `f` to `a`. -/
inductive Closure (App : Nat → Nat → Nat → Prop) (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | rel {x y} : R x y → Closure App R x y
  | refl {x} : Closure App R x x
  | symm {x y} : Closure App R x y → Closure App R y x
  | trans {x y z} : Closure App R x y → Closure App R y z → Closure App R x z
  | congr {f a n g b m} : App f a n → App g b m →
      Closure App R f g → Closure App R a b → Closure App R n m

/-- Encodes two numbers as one. Different pairs have different keys. -/
@[inline] def key (f a : Nat) : Nat :=
  if f < a then a * a + f else f * f + f + a

/-- What is needed to find congruent applications. -/
structure Index where
  /-- Whether to skip the application, because another one has the same key.
  Example: once `a = b`, one of `f a` and `f b` is redundant (the one not containing the
  representative). -/
  redundant : Array Bool
  /-- For each representative, the applications that use its class, as function or argument.
  Example: `f a` is in `uses[f]` and `uses[a]`. Their keys change when the class is merged. -/
  uses : Array (List Nat)
  /-- Maps `key f a` to the application of `f` to `a`, where `f` and `a` are representatives.
  Example: once `a = b`, with `a` the representative, looking up `f b` finds `f a`. -/
  table : Std.HashMap Nat Nat

/-- `x` and `y` are equal once the pairs in `pending` are merged. -/
def Linked (uf : UF) (pending : List (Nat × Nat)) (x y : Nat) : Prop :=
  ∀ E : Nat → Nat → Prop, Equivalence E → (∀ x y, uf.Equiv x y → E x y) →
    (∀ i j, (i, j) ∈ pending → E i j) → E x y

/-- The invariant while computing the closure of `R`. The pairs in `pending` are still to merge, and
the applications in `todo`, which use the class of `new`, are still to recheck. -/
structure WF (uf : UF) (fn arg : Array Nat) (index : Index) (R : Nat → Nat → Prop)
    (pending : List (Nat × Nat)) (new : Nat) (todo : List Nat) : Prop where
  fn_size : fn.size = uf.size
  arg_size : arg.size = uf.size
  redundant_size : index.redundant.size = uf.size
  uses_size : index.uses.size = uf.size
  /-- Nodes are older than the applications that use them. -/
  child_lt : ∀ f a n, App fn arg f a n → f < n ∧ a < n
  pending_lt : ∀ i j, (i, j) ∈ pending → i < uf.size ∧ j < uf.size
  todo_app : ∀ n ∈ todo, ∃ f a, App fn arg f a n
  uses_app : ∀ r n : Nat, n ∈ index.uses[r]! → ∃ f a, App fn arg f a n
  mem_uses : ∀ f a n : Nat, App fn arg f a n → index.redundant[n]! = false → ∀ c, c = f ∨ c = a →
    n ∈ index.uses[uf.rep c]! ∨ n ∈ todo ∧ uf.rep c = new
  /-- An application that isn't redundant is its own entry. -/
  mem_table : ∀ f a n : Nat, App fn arg f a n → index.redundant[n]! = false → n ∉ todo →
    index.table[key (uf.rep f) (uf.rep a)]? = some n
  /-- The entry of a key is an application with this key. -/
  table_app : ∀ f a n : Nat, index.table[key (uf.rep f) (uf.rep a)]? = some n →
    index.redundant[n]! = false ∧ ∃ g b, App fn arg g b n ∧ uf.Equiv g f ∧ uf.Equiv b a
  /-- Every application is linked to one with the same key that isn't redundant. -/
  linked : ∀ f a n, App fn arg f a n → ∃ g b m, App fn arg g b m ∧ index.redundant[m]! = false ∧
    uf.Equiv g f ∧ uf.Equiv b a ∧ Linked uf pending n m
  /-- Nothing is forgotten. -/
  complete : ∀ x y, R x y → Linked uf pending x y
  /-- Only consequences of `R` are merged. -/
  sound : ∀ x y, uf.Equiv x y ∨ (x, y) ∈ pending → Closure (App fn arg) R x y

end LeanCongruenceClosure
