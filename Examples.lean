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
