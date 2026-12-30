import LeanCongruenceClosure.WF

/-! # Explanations, and the explanation checker

An explanation says why two nodes are equal. It is a list of steps, which are equalities with their
reasons/justfications, and can be replayed without a congruence closure. `check` replays
explanations, and the main theorem is `check_sound`, it states what it accepts as correct. -/

namespace LeanCongruenceClosure

/-- Steps to chain, as list of equality ids, each with a boolean indicating whether to invert it.
    Example: if step 0 is `a = b` and step 1 is `c = b`, `[(0, false), (1, true)]` proves `a = c`
(`a = b ∧ b = c → a = c`). -/
abbrev Path := List (Nat × Bool)

/-- Why the two nodes of a step are equal. -/
inductive Reason where
  /-- They were given to `merge`, with this number. -/
  | merge (number : Nat)
  /-- They are applications `f a` and `g b`: `fn` proves `f = g`, and `arg` proves `a = b`. -/
  | congr (fn arg : Path)
  deriving Repr, DecidableEq

/-- An equality, `lhs = rhs`, and why it holds. -/
structure Step where
  /-- Unique in an explanation. It is the position of the merge in the log. -/
  id : Nat
  lhs : Nat
  rhs : Nat
  reason : Reason
  deriving Repr, DecidableEq

/-- Why two nodes are equal: `path` leads from one to the other. -/
structure Explanation where
  /-- Each step uses only earlier ones. -/
  steps : List Step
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

/-- The two nodes of the step `id`. -/
def Step.sides? (steps : List Step) (id : Nat) : Option (Nat × Nat) :=
  (steps.find? (·.id == id)).map fun s => (s.lhs, s.rhs)

/-- Checks the steps, given from the last one to the first one. -/
def checkSteps (app : Nat → Option (Nat × Nat)) (merged : Nat → Nat → Nat → Bool) :
    List Step → Bool
  | [] => true
  | s :: earlier =>
    checkSteps app merged earlier &&
    match s.reason with
    | .merge number => merged number s.lhs s.rhs
    | .congr fn arg =>
      match app s.lhs, app s.rhs with
      | some (f, a), some (g, b) =>
        follow (Step.sides? earlier) f fn == some g &&
        follow (Step.sides? earlier) a arg == some b
      | _, _ => false

/-- Checks that `e` proves `x = y`. `app n` is the function and the argument of the application `n`,
and `merged k i j` says whether `i` and `j` were merged with the number `k`. -/
def Explanation.check (e : Explanation) (app : Nat → Option (Nat × Nat))
    (merged : Nat → Nat → Nat → Bool) (x y : Nat) : Bool :=
  let steps := e.steps.reverse
  checkSteps app merged steps && follow (Step.sides? steps) x e.path == some y

/-! ## Proof -/

variable {sides? : Nat → Option (Nat × Nat)} {App : Nat → Nat → Nat → Prop} {R : Nat → Nat → Prop}
  {app : Nat → Option (Nat × Nat)} {merged : Nat → Nat → Nat → Bool} {steps : List Step}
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

theorem Step.mem_of_sides? {id l r : Nat} (h : Step.sides? steps id = some (l, r)) :
    ∃ s ∈ steps, s.id = id ∧ s.lhs = l ∧ s.rhs = r := by
  simp only [Step.sides?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  have ⟨s, h, hl, hr⟩ := h
  exact ⟨s, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, hl, hr⟩

theorem checkSteps_sound (h : checkSteps app merged steps = true) :
    ∀ s ∈ steps, Closure (fun f a n => app n = some (f, a)) (fun i j => ∃ k, merged k i j = true)
      s.lhs s.rhs := by
  induction steps with
  | nil => simp
  | cons s earlier ih =>
    simp only [checkSteps, Bool.and_eq_true] at h
    have ih := ih h.1
    have sides : ∀ id l r, Step.sides? earlier id = some (l, r) → Closure _ _ l r := fun id l r h =>
      have ⟨s, hs, _, hl, hr⟩ := Step.mem_of_sides? h
      hl ▸ hr ▸ ih s hs
    intro t ht
    rcases List.mem_cons.1 ht with rfl | ht
    · have h := h.2
      split at h
      · exact .rel ⟨_, h⟩
      · split at h
        · rename_i f a g b h₁ h₂
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact .congr h₁ h₂ (follow_sound sides h.1) (follow_sound sides h.2)
        · simp at h
    · exact ih t ht

/-- If `check` accepts an explanation of `x = y`, then it follows from the merged pairs, by
equivalence and congruence. -/
theorem Explanation.check_sound {e : Explanation} (h : e.check app merged x y = true) :
    Closure (fun f a n => app n = some (f, a)) (fun i j => ∃ k, merged k i j = true) x y := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  refine follow_sound (fun id l r he => ?_) h.2
  have ⟨s, hs, _, hl, hr⟩ := Step.mem_of_sides? he
  exact hl ▸ hr ▸ checkSteps_sound h.1 s hs

end LeanCongruenceClosure
