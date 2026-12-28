import LeanCongruenceClosure.Basic

/-! # The congruence closure is correct

`cc.App f a n` says that node `n` is the application of `f` to `a`, and `cc.Equiv x y` that `x` and
`y` are in the same class.

## What is proved

* `equiv_congr`: the classes are closed under congruence.
* `find_snd`, `same_snd`: `find` returns the representative, and `same` decides `Equiv`.
* `equiv_find`, `equiv_same`, `equiv_addConst`, `equiv_addApp`: these operations change no class.
* `app_addApp_new`: the node returned by `addApp f a` is an application congruent to `f a`.
-/

namespace LeanCongruenceClosure.CC

open LeanUnionFind

/-- Node `n` is the application of `f` to `a`. -/
def App (cc : CC) (f a n : Nat) : Prop := LeanCongruenceClosure.App cc.fn cc.arg f a n

/-- `x` and `y` are in the same class. -/
def Equiv (cc : CC) (x y : Nat) : Prop := cc.uf.Equiv x y

variable {cc : CC} {f a g b n m x y i j : Nat}

theorem equiv_equivalence (cc : CC) : Equivalence cc.Equiv := cc.uf.equiv_equivalence

/-- An application is a node, newer than its function and argument. -/
theorem app_lt (h : cc.App f a n) : f < n ∧ a < n ∧ n < cc.size :=
  have ⟨h₁, h₂⟩ := cc.wf.child_lt f a n h
  ⟨h₁, h₂, Nat.lt_of_lt_of_eq (LeanCongruenceClosure.App.lt h) cc.wf.fn_size⟩

/-- Applications of equivalent functions to equivalent arguments are equivalent. -/
theorem equiv_congr (hn : cc.App f a n) (hm : cc.App g b m) (hf : cc.Equiv f g)
    (ha : cc.Equiv a b) : cc.Equiv n m :=
  cc.wf.equiv_congr hn hm hf ha

/-! ## `empty` and `addConst` -/

@[grind =] theorem empty_size : empty.size = 0 := rfl

@[grind =] theorem addConst_size : cc.addConst.1.size = cc.size + 1 := UF.push_size

@[grind =] theorem addConst_snd : cc.addConst.2 = cc.size := rfl

/-- `addConst` changes no class. The new node is alone, like any number that isn't a node. -/
theorem equiv_addConst : cc.addConst.1.Equiv x y ↔ cc.Equiv x y := UF.equiv_push

/-- `addConst` changes no application. -/
theorem app_addConst : cc.addConst.1.App f a n ↔ cc.App f a n := by
  have := cc.wf.fn_size
  have := cc.wf.arg_size
  simp only [App, LeanCongruenceClosure.App, addConst]
  grind

/-- A number that isn't a node is only equivalent to itself. -/
theorem equiv_outside (h : cc.size ≤ x) : cc.Equiv x y ↔ x = y :=
  UF.equiv_outside h

/-! ## `addApp` -/

section
variable (hf : f < cc.size) (ha : a < cc.size)

@[grind =] theorem addApp_size : (cc.addApp f a hf ha).1.size =
    if (cc.addApp f a hf ha).2 = cc.size then cc.size + 1 else cc.size := by
  fun_cases addApp cc f a hf ha with
  | case1 _ _ _ n h =>
    have ⟨_, _, _, h, _⟩ := cc.wf.table_app _ _ _ h
    have := h.lt
    have := cc.wf.fn_size
    grind
  | case2 _ _ _ _ app => exact UF.push_size.trans (ite_eq_left rfl).symm

/-- `addApp` changes no class. A new node is alone, like any number that isn't a node. -/
theorem equiv_addApp : (cc.addApp f a hf ha).1.Equiv x y ↔ cc.Equiv x y := by
  fun_cases addApp cc f a hf ha with
  | case1 => rfl
  | case2 => exact UF.equiv_push

/-- `addApp` changes no existing application. A new node is the application of `f` to `a`. -/
theorem app_addApp : (cc.addApp f a hf ha).1.App g b n ↔ cc.App g b n ∨
    n = cc.size ∧ (cc.addApp f a hf ha).2 = n ∧ g = f ∧ b = a := by
  have := cc.wf.fn_size
  have := cc.wf.arg_size
  fun_cases addApp cc f a hf ha with
  | case1 _ _ _ n h =>
    have ⟨_, _, _, h, _⟩ := cc.wf.table_app _ _ _ h
    have := h.lt
    grind
  | case2 => simp only [App, LeanCongruenceClosure.App]; grind

/-- `addApp f a` returns an application of nodes equivalent to `f` and `a`. -/
theorem app_addApp_new : ∃ g b, (cc.addApp f a hf ha).1.App g b (cc.addApp f a hf ha).2 ∧
    cc.Equiv g f ∧ cc.Equiv b a := by
  by_cases h : (cc.addApp f a hf ha).2 = cc.size
  · exact ⟨f, a, (app_addApp hf ha).2 (.inr ⟨h, rfl, rfl, rfl⟩), rfl, rfl⟩
  · revert h
    fun_cases addApp cc f a hf ha with
    | case1 _ _ _ n h => exact fun _ => (cc.wf.table_app _ _ _ h).2
    | case2 => exact fun h => absurd rfl h

end

/-! ## `find` and `same` -/

section
variable (hi : i < cc.size) (hj : j < cc.size)

@[grind =] theorem find_size : (cc.find i hi).1.size = cc.size := UF.find_size ..

/-- `find` returns the representative. -/
theorem find_snd : (cc.find i hi).2 = cc.uf.rep i := UF.find_snd hi

/-- `find` changes no class. -/
theorem equiv_find : (cc.find i hi).1.Equiv x y ↔ cc.Equiv x y := UF.equiv_find hi

/-- `find` changes no application. -/
theorem app_find : (cc.find i hi).1.App f a n ↔ cc.App f a n := .rfl

@[grind =] theorem same_size : (cc.same i j hi hj).1.size = cc.size := UF.same_size hi hj

/-- `same` decides whether `i` and `j` are equivalent. -/
theorem same_snd : (cc.same i j hi hj).2 = true ↔ cc.Equiv i j := UF.same_snd hi hj

/-- `same` changes no class. -/
theorem equiv_same : (cc.same i j hi hj).1.Equiv x y ↔ cc.Equiv x y := UF.equiv_same hi hj

/-- `same` changes no application. -/
theorem app_same : (cc.same i j hi hj).1.App f a n ↔ cc.App f a n := .rfl

end

end LeanCongruenceClosure.CC
