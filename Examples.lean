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
