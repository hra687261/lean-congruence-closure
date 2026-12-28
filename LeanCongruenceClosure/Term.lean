import LeanCongruenceClosure.Basic

/-! # Equalities between terms

`entails eqs s t` decides whether `s = t` follows from the equalities `eqs`. -/

namespace LeanCongruenceClosure

/-- Constants, and applications of a term to a term. `α` is the type of the names of constants. -/
inductive Term (α : Type) where
  | const (c : α)
  | app (f a : Term α)

/-- A congruence closure, and the node of each constant. -/
structure TermCC (α : Type) [BEq α] [Hashable α] where
  cc : CC := .empty
  consts : Std.HashMap α Nat := ∅

variable {α : Type} [BEq α] [Hashable α]

namespace TermCC

/-- Adds a term, if it isn't there yet. Returns its node. -/
def add (s : TermCC α) : Term α → TermCC α × Nat
  | .const c =>
    match s.consts[c]? with
    | some n => (s, n)
    | none =>
      let (cc, n) := s.cc.addConst
      ({ cc, consts := s.consts.insert c n }, n)
  | .app f a =>
    let (s, f) := s.add f
    let (s, a) := s.add a
    let (cc, n) := s.cc.addApp! f a
    ({ s with cc }, n)

/-- Asserts that two terms are equal. -/
def merge (s : TermCC α) (t u : Term α) : TermCC α :=
  let (s, i) := s.add t
  let (s, j) := s.add u
  { s with cc := (s.cc.merge! i j).1 }

end TermCC

/-- Whether `t = u` follows from the equalities `eqs`. -/
def entails (eqs : List (Term α × Term α)) (t u : Term α) : Bool :=
  let s := eqs.foldl (fun s (t, u) => s.merge t u) ({} : TermCC α)
  let (s, i) := s.add t
  let (s, j) := s.add u
  (s.cc.same! i j).2

end LeanCongruenceClosure
