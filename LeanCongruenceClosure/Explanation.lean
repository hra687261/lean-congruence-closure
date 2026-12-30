import LeanCongruenceClosure.WF
import Std.Data.TreeMap

/-! # Explanations, and the explanation checker

An explanation says why two nodes are equal. It is a list of steps, which are equalities with their
reasons/justifications, and can be replayed without a congruence closure. `check` replays
explanations, and the main theorem is `check_sound`, it states what it accepts as correct. -/

namespace LeanCongruenceClosure

/-- Steps to chain, as list of equality ids, each with a boolean indicating whether to invert it.
    Example: if step 0 is `a = b` and step 1 is `c = b`, `[(0, false), (1, true)]` proves `a = c`
(`a = b ∧ b = c → a = c`). -/
abbrev Path := List (Nat × Bool)

universe u

/-- Why the two nodes of a step are equal. `α` is the type of the labels given to `merge`. -/
inductive Reason (α : Type u) where
  /-- They were given to `merge`, with this label. -/
  | merge (label : α)
  /-- They are applications `f a` and `g b`: `fn` proves `f = g`, and `arg` proves `a = b`. -/
  | congr (fn arg : Path)
  deriving Repr, DecidableEq

/-- An equality, `lhs = rhs`, and why it holds. -/
structure Step (α : Type u) where
  /-- Unique in an explanation. It is the position of the merge in the log. -/
  id : Nat
  lhs : Nat
  rhs : Nat
  reason : Reason α
  deriving Repr, DecidableEq

/-- Why two nodes are equal: `path` leads from one to the other. -/
structure Explanation (α : Type u) where
  /-- Each step uses only earlier ones. -/
  steps : List (Step α)
  path : Path
  deriving Repr, DecidableEq

/-- Follows the steps of `path` from `x`, and returns the last node, or `none` if a step doesn't
start where the previous one ended. `sides?` maps the id of a step `l = r` to `(l, r)`.
Example: with the steps `a = b` and `b = c`, it goes from `a` to `c`. -/
def follow (sides? : Nat → Option (Nat × Nat)) (x : Nat) : Path → Option Nat
  | [] => some x
  | (id, back) :: path =>
    match sides? id with
    | some (l, r) =>
      if (if back then r else l) = x then follow sides? (if back then l else r) path else none
    | none => none

/-- Checks a step, and adds its two sides to `sides`, which has those of the earlier steps. -/
def checkStep {α : Type u} (app : Nat → Option (Nat × Nat)) (merged : α → Nat → Nat → Bool)
    (sides : Std.TreeMap Nat (Nat × Nat)) (s : Step α) : Option (Std.TreeMap Nat (Nat × Nat)) :=
  let ok :=
    match s.reason with
    | .merge label => merged label s.lhs s.rhs
    | .congr fn arg =>
      match app s.lhs, app s.rhs with
      | some (f, a), some (g, b) =>
        follow (sides[·]?) f fn == some g && follow (sides[·]?) a arg == some b
      | _, _ => false
  if ok then some (sides.insert s.id (s.lhs, s.rhs)) else none

/-- Checks that `e` proves `x = y`. `app n` is the function and the argument of the application `n`,
and `merged l i j` says whether `i` and `j` were merged with the label `l`. -/
def Explanation.check {α : Type u} (e : Explanation α) (app : Nat → Option (Nat × Nat))
    (merged : α → Nat → Nat → Bool) (x y : Nat) : Bool :=
  match e.steps.foldlM (checkStep app merged) ∅ with
  | some sides => follow (sides[·]?) x e.path == some y
  | none => false

/-! ## Proof -/

variable {α : Type u} {sides? : Nat → Option (Nat × Nat)} {App : Nat → Nat → Nat → Prop}
  {R : Nat → Nat → Prop}
  {app : Nat → Option (Nat × Nat)} {merged : α → Nat → Nat → Bool} {steps : List (Step α)}
  {x y : Nat} {path : Path}

theorem follow_sound (h : ∀ id l r, sides? id = some (l, r) → Closure App R l r)
    (hp : follow sides? x path = some y) : Closure App R x y := by
  fun_induction follow sides? x path with
  | case1 => simp_all; exact .refl
  | case2 id back path l r he ih =>
    have := h id l r he
    refine .trans ?_ (ih hp)
    cases back
    · exact this
    · exact this.symm
  | case3 => simp at hp
  | case4 => simp at hp

theorem checkSteps_sound {sides sides' : Std.TreeMap Nat (Nat × Nat)}
    (hs : ∀ (id : Nat) l r, sides[id]? = some (l, r) →
      Closure (fun f a n => app n = some (f, a)) (fun i j => ∃ l, merged l i j = true) l r)
    (h : steps.foldlM (checkStep app merged) sides = some sides') :
    ∀ (id : Nat) l r, sides'[id]? = some (l, r) →
      Closure (fun f a n => app n = some (f, a)) (fun i j => ∃ l, merged l i j = true) l r := by
  induction steps generalizing sides with
  | nil => cases h; exact hs
  | cons s later ih =>
    rw [List.foldlM_cons] at h
    have ⟨_, hc, h⟩ := Option.bind_eq_some_iff.1 h
    refine ih (fun id l r hid => ?_) h
    simp only [checkStep, Option.ite_none_right_eq_some, Option.some.injEq] at hc
    obtain ⟨hc, rfl⟩ := hc
    rw [Std.TreeMap.getElem?_insert] at hid
    split at hid
    · cases hid
      split at hc
      · exact .rel ⟨_, hc⟩
      · split at hc
        · rename_i f a g b h₁ h₂
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          exact .congr h₁ h₂ (follow_sound hs hc.1) (follow_sound hs hc.2)
        · simp at hc
    · exact hs id l r hid

/-- If `check` accepts an explanation of `x = y`, then it follows from the merged pairs, by
equivalence and congruence. -/
theorem Explanation.check_sound {e : Explanation α} (h : e.check app merged x y = true) :
    Closure (fun f a n => app n = some (f, a)) (fun i j => ∃ l, merged l i j = true) x y := by
  simp only [check] at h
  split at h
  · rename_i sides hs
    exact follow_sound (checkSteps_sound (by simp) hs) (by simpa using h)
  · simp at h

end LeanCongruenceClosure
