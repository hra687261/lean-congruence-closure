import LeanCongruenceClosure

/-! Small examples, checked when building. -/

open LeanCongruenceClosure

/-- `f a = f b` follows from `a = b`. -/
def congruence : CC × Bool :=
  let (cc, f)  := CC.empty.addConst
  let (cc, a)  := cc.addConst
  let (cc, b)  := cc.addConst
  let (cc, fa) := cc.addApp! f a
  let (cc, fb) := cc.addApp! f b
  let (cc, _)  := cc.merge! a b
  cc.same! fa fb

#guard congruence.2
-- `f`, `a = b` and `f a = f b`
#guard congruence.1.classes == [[0], [1, 2], [3, 4]]

/-- `f a c = f b d` follows from `a = b` and `c = d`. -/
def severalArgs : CC × Bool :=
  let (cc, f)   := CC.empty.addConst
  let (cc, a)   := cc.addConst
  let (cc, b)   := cc.addConst
  let (cc, c)   := cc.addConst
  let (cc, d)   := cc.addConst
  let (cc, fac) := cc.addApps! f [a, c]
  let (cc, fbd) := cc.addApps! f [b, d]
  let (cc, _)   := cc.merge! a b
  let (cc, _)   := cc.merge! c d
  cc.same! fac fbd

#guard severalArgs.2
-- `f`, `a = b`, `c = d`, `f a = f b` and `f a c = f b d`
#guard severalArgs.1.classes == [[0], [1, 2], [3, 4], [5, 7], [6, 8]]

/-- `f a = a` follows from `f (f (f a)) = a` and `f (f (f (f (f a)))) = a`. -/
def cycle : CC × Bool :=
  let (cc, f)  := CC.empty.addConst
  let (cc, a)  := cc.addConst
  let (cc, f₁) := cc.addApp! f a
  let (cc, f₂) := cc.addApp! f f₁
  let (cc, f₃) := cc.addApp! f f₂
  let (cc, f₄) := cc.addApp! f f₃
  let (cc, f₅) := cc.addApp! f f₄
  let (cc, _)  := cc.merge! f₃ a
  let (cc, _)  := cc.merge! f₅ a
  cc.same! f₁ a

#guard cycle.2
-- `f`, and all the others
#guard cycle.1.classes == [[0], [1, 2, 3, 4, 5, 6]]

/-! The same with terms. -/

def f : Term String → Term String := .app (.const "f")
def a : Term String := .const "a"
def b : Term String := .const "b"

#guard entails [(a, b)] (f a) (f b)
#guard entails [(f (f (f a)), a), (f (f (f (f (f a)))), a)] (f a) a
#guard !entails [(f a, f b)] a b

/-- `lookup` finds `f b` once `a = b`, though only `f a` was added. The nodes are `f = 0`, `a = 1`,
`b = 2` and `f a = 3`. -/
def looked : Option Nat × Option Nat :=
  let (cc, f) := CC.empty.addConst
  let (cc, a) := cc.addConst
  let (cc, b) := cc.addConst
  let (cc, _) := cc.addApp! f a
  let before := cc.lookup f b
  (before, (cc.merge! a b).1.lookup f b)

#guard looked == (none, some 3)

/-! Explanations. The merges have the labels `"h₁"` and `"h₂"`. -/

/-- `f a = f b` follows from `a = c` and `b = c`. The nodes are `f = 0`, `a = 1`, `b = 2`, `c = 3`,
`f a = 4` and `f b = 5`. -/
def explained : ExplainCC String :=
  let (s, f) := (ExplainCC.empty : ExplainCC String).addConst
  let (s, a) := s.addConst
  let (s, b) := s.addConst
  let (s, c) := s.addConst
  let (s, _) := s.addApp! f a
  let (s, _) := s.addApp! f b
  let (s, _) := s.merge! a c "h₁"
  (s.merge! b c "h₂").1

def why : Explanation String where
  steps := [
    { id := 0, lhs := 1, rhs := 3, reason := .merge "h₁" },
    { id := 1, lhs := 2, rhs := 3, reason := .merge "h₂" },
    -- the functions are the same node, and `b = c` then `c = a` for the arguments
    { id := 2, lhs := 5, rhs := 4, reason := .congr [] [(1, false), (0, true)] }]
  path := [(2, true)]

#guard explained.explain 4 5 == some why
#guard explained.explain 0 1 == none

/-- The applications, and the merges. -/
def apps (n : Nat) : Option (Nat × Nat) := [(4, 0, 1), (5, 0, 2)].lookup n
def merges (label : String) (i j : Nat) : Bool :=
  [("h₁", 1, 3), ("h₂", 2, 3)].contains (label, i, j)

-- the kernel can run the checker
example : why.check apps merges 4 5 := by decide +kernel

/-- Without labels: `merge!` is used as in `CC`. -/
def unlabeled : ExplainCC :=
  let (s, a) := (ExplainCC.empty : ExplainCC).addConst
  let (s, b) := s.addConst
  (s.merge! a b).1

#guard unlabeled.explain 0 1 ==
  some { steps := [{ id := 0, lhs := 0, rhs := 1, reason := .merge () }], path := [(0, false)] }

/-! Explanations between terms -/

/-- The labels of the merges in an explanation. -/
def labels (e : Option (Explanation String)) : Option (List String) :=
  e.map (·.steps.filterMap fun s => match s.reason with
    | .merge label => some label
    | .congr .. => none)

def d : Term String := .const "d"

-- `f a = f b` follows from `a = d` and `b = d`
#guard
  let s := (({} : ExplainTermCC String String).merge a d "h₁").merge b d "h₂"
  labels (s.explain (f a) (f b)).2 == some ["h₁", "h₂"]

-- `f a = d` follows from `a = b` and `f b = d`, though `f a` is there before `f b`
#guard
  let s := ((({} : ExplainTermCC String String).add (f a)).1.merge a b "h₁").merge (f b) d "h₂"
  labels (s.explain (f a) d).2 == some ["h₁", "h₂"] && (s.explain a d).2 == none
