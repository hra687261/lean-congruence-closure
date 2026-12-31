import LeanCongruenceClosure.Basic

/-! # The congruence closure is correct

`cc.App f a n` says that node `n` is the application of `f` to `a`, and `cc.Equiv x y` that `x` and
`y` are in the same class.
`Closure App R` relates the nodes whose equality follows from `R`, by equivalence (reflexivity,
symmetry, transitivity) and congruence (`f a = g b` if `f = g` and `a = b`).

## What is proved

* `equiv_congr`: the classes are closed under congruence.
* `exists_active`: every application is congruent to one that isn't redundant (maybe itself), so
  redundant applications can be skipped.
* `mem_uses`: `uses` has all the applications that aren't redundant.
* `app_of_mem_uses`: `uses` has only applications.
* `equiv_merge`: after `merge i j`, two nodes are equivalent iff it follows from the old classes and
  `i = j`.
* `merge_snd`: `merge` returns `true` iff `i` and `j` weren't equivalent.
* `merge_false`: if `merge` returns `false`, it changes no class.
* `merge_val`: if equivalent nodes have the same value, and `i` and `j` have the same value, then
  after `merge i j` equivalent nodes still have the same value.
* `app_merge`: `merge` changes no application.
* `find_snd`, `same_snd`: `find` returns the representative, and `same` decides `Equiv`.
* `equiv_find`, `equiv_same`, `equiv_addConst`, `equiv_addApp`, `equiv_addApps`: these operations
  change no class.
* `app_addApp_new`: the node returned by `addApp f a` is an application congruent to `f a`.
* `lookup_isSome`, `lookup_eq_some`: `lookup f a` finds an application congruent to `f a` iff there
  is one.
* `addApp!_eq`, `addApps!_eq`, `find!_eq`, `merge!_eq`, `same!_eq`: in range, the
  `!` versions are the others.
* `ExtendsTo.addApp`, `ExtendsTo.merge`, etc.: every operation but `addConst` only adds
  applications and merges classes.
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

/-- Every application is congruent to one that isn't redundant. -/
theorem exists_active (h : cc.App f a n) : ∃ g b m, cc.App g b m ∧
    cc.index.redundant[m]! = false ∧ cc.Equiv g f ∧ cc.Equiv b a ∧ cc.Equiv n m :=
  have ⟨g, b, m, app, red, hf, ha, l⟩ := cc.wf.linked f a n h
  ⟨g, b, m, app, red, hf, ha, l.equiv⟩

/-- An application that isn't redundant is in the `uses` of the classes of its function and of its
argument. -/
theorem mem_uses (h : cc.App f a n) (red : cc.index.redundant[n]! = false) :
    n ∈ cc.index.uses[cc.uf.rep f]! ∧ n ∈ cc.index.uses[cc.uf.rep a]! := by
  have := cc.wf.mem_uses f a n h red
  grind

/-- `uses` has only applications. -/
theorem app_of_mem_uses {r : Nat} (h : n ∈ cc.index.uses[r]!) : ∃ f a, cc.App f a n :=
  cc.wf.uses_app r n h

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

/-! ## `lookup` -/

/-- `lookup f a` returns an application of nodes equivalent to `f` and `a`. -/
theorem lookup_eq_some (h : cc.lookup f a = some n) :
    ∃ g b, cc.App g b n ∧ cc.Equiv g f ∧ cc.Equiv b a :=
  (cc.wf.table_app f a n h).2

/-- `lookup f a` finds a node iff there is an application of nodes equivalent to `f` and `a`. -/
theorem lookup_isSome : (cc.lookup f a).isSome ↔
    ∃ g b n, cc.App g b n ∧ cc.Equiv g f ∧ cc.Equiv b a := by
  constructor
  · intro h
    have ⟨n, h⟩ := Option.isSome_iff_exists.1 h
    have ⟨g, b, h⟩ := lookup_eq_some h
    exact ⟨g, b, n, h⟩
  · rintro ⟨g, b, n, app, hf, ha⟩
    have ⟨g', b', m, app', red, hf', ha', _⟩ := exists_active app
    have h := cc.wf.mem_table g' b' m app' red (by simp)
    rw [show cc.uf.rep g' = cc.uf.rep f from hf'.trans hf,
      show cc.uf.rep b' = cc.uf.rep a from ha'.trans ha] at h
    simp [lookup, h]

/-- `addApps` changes no class, like `addApp`. -/
theorem equiv_addApps {args : List Nat} (hf : f < cc.size) (hargs : ∀ a ∈ args, a < cc.size) :
    (cc.addApps f args hf hargs).1.Equiv x y ↔ cc.Equiv x y := by
  fun_induction addApps cc f args hf hargs with
  | case1 => rfl
  | case2 => grind [equiv_addApp]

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

/-! ## `merge` -/

@[grind =] theorem merge_size : (cc.merge i j hi hj).1.size = cc.size :=
  (cc.merge i j hi hj).1.wf.fn_size.symm.trans cc.wf.fn_size

/-- After `merge i j`, two nodes are equivalent iff it follows from the old classes and `i = j`, by
equivalence and congruence. -/
theorem equiv_merge : (cc.merge i j hi hj).1.Equiv x y ↔
    Closure cc.App (fun x y => cc.Equiv x y ∨ x = i ∧ y = j) x y := by
  have h := (propagate cc.uf cc.fn cc.arg cc.index [(i, j)] (cc.wf.start (by grind))).2.equiv_iff
    (x := x) (y := y)
  simp only [List.mem_singleton, Prod.mk.injEq] at h
  exact h

/-- `merge` returns `true` iff `i` and `j` weren't equivalent. -/
theorem merge_snd : (cc.merge i j hi hj).2 = true ↔ ¬ cc.Equiv i j := by
  simp [merge, Equiv, UF.Equiv]

/-- If `merge` returns `false`, it changes no class. -/
theorem merge_false (h : (cc.merge i j hi hj).2 = false) :
    (cc.merge i j hi hj).1.Equiv x y ↔ cc.Equiv x y := by
  have hij : cc.Equiv i j := by grind [merge_snd hi hj]
  refine ⟨fun h => ?_, fun h => (equiv_merge hi hj).2 (.rel (.inl h))⟩
  replace h := (equiv_merge hi hj).1 h
  induction h with
  | rel h => rcases h with h | ⟨rfl, rfl⟩ <;> assumption
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr h₁ h₂ _ _ ih₁ ih₂ => exact equiv_congr h₁ h₂ ih₁ ih₂

/-- If equivalent nodes have the same value, and `i` and `j` too, then it's still true after
`merge i j`. The value of an application must depend only on those of its function and argument. -/
theorem merge_val {M : Type} {val : Nat → M} {app : M → M → M}
    (happ : ∀ f a n, cc.App f a n → val n = app (val f) (val a))
    (heq : ∀ x y, cc.Equiv x y → val x = val y) (hij : val i = val j)
    (h : (cc.merge i j hi hj).1.Equiv x y) : val x = val y := by
  replace h := (equiv_merge hi hj).1 h
  induction h with
  | rel h => rcases h with h | ⟨rfl, rfl⟩ <;> grind
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr h₁ h₂ _ _ ih₁ ih₂ => rw [happ _ _ _ h₁, happ _ _ _ h₂, ih₁, ih₂]

/-- `merge` changes no application. -/
theorem app_merge : (cc.merge i j hi hj).1.App f a n ↔ cc.App f a n := .rfl

end

/-! ## `addApp!`, `addApps!`, `find!`, `merge!`, `same!`

In range, they are `addApp`, `addApps`, `find`, `merge` and `same`, so all the theorems above
apply. -/

theorem addApp!_eq (hf : f < cc.size) (ha : a < cc.size) :
    cc.addApp! f a = cc.addApp f a hf ha := by
  simp [addApp!, hf, ha]

theorem addApps!_eq {args : List Nat} (hf : f < cc.size) (hargs : ∀ a ∈ args, a < cc.size) :
    cc.addApps! f args = cc.addApps f args hf hargs :=
  dite_eq_left ⟨hf, hargs⟩

theorem find!_eq (hi : i < cc.size) : cc.find! i = cc.find i hi := by
  simp [find!, hi]

theorem merge!_eq (hi : i < cc.size) (hj : j < cc.size) : cc.merge! i j = cc.merge i j hi hj := by
  simp [merge!, hi, hj]

theorem same!_eq (hi : i < cc.size) (hj : j < cc.size) : cc.same! i j = cc.same i j hi hj := by
  simp [same!, hi, hj]

/-! ## `ExtendsTo`

`cc.ExtendsTo cc'` is what every operation but `addConst` guarantees: `cc'` has everything that `cc`
has, and its new nodes are applications (the one that `addConst` adds isn't).

It's used to keep what we know about `cc` after any sequence of these operations. Each operation is
proved once to extend `cc`, and each fact is proved once to still hold after that.
Example: `WF.with_cc`, for the invariant of `TermCC`. -/

/-- `cc'` is `cc` after adding some applications and merging some classes. -/
structure ExtendsTo (cc cc' : CC) : Prop where
  size_le : cc.size ≤ cc'.size
  app_iff : ∀ {f a n}, n < cc.size → (cc'.App f a n ↔ cc.App f a n)
  equiv : ∀ {x y}, cc.Equiv x y → cc'.Equiv x y
  /-- The new nodes are applications. -/
  app_new : ∀ {n}, cc.size ≤ n → n < cc'.size → ∃ f a, cc'.App f a n

namespace ExtendsTo

variable {cc' cc'' : CC}

theorem refl : ExtendsTo cc cc :=
  ⟨Nat.le_refl _, fun _ => .rfl, id, fun h h' => absurd h' (Nat.not_lt.2 h)⟩

theorem app (h : ExtendsTo cc cc') (h' : cc.App f a n) : cc'.App f a n :=
  (h.app_iff (CC.app_lt h').2.2).2 h'

theorem trans (h : ExtendsTo cc cc') (h' : ExtendsTo cc' cc'') : ExtendsTo cc cc'' where
  size_le := Nat.le_trans h.size_le h'.size_le
  app_iff hn := (h'.app_iff (Nat.lt_of_lt_of_le hn h.size_le)).trans (h.app_iff hn)
  equiv := h'.equiv ∘ h.equiv
  app_new {n} hn hn' := by
    by_cases hc : n < cc'.size
    · have ⟨f, a, h⟩ := h.app_new hn hc
      exact ⟨f, a, h'.app h⟩
    · exact h'.app_new (Nat.not_lt.1 hc) hn'

theorem addApp (hf : f < cc.size) (ha : a < cc.size) : ExtendsTo cc (cc.addApp f a hf ha).1 where
  size_le := by grind
  app_iff hn := by
    rw [CC.app_addApp hf ha]
    exact ⟨fun h => h.resolve_right fun h => Nat.ne_of_lt hn h.1, .inl⟩
  equiv := (CC.equiv_addApp hf ha).2
  app_new {n} hn hn' :=
    ⟨f, a, (CC.app_addApp hf ha).2 (.inr (by grind))⟩

theorem addApp! : ExtendsTo cc (cc.addApp! f a).1 := by
  unfold CC.addApp!
  split
  · exact addApp ..
  · exact refl

theorem addApps {args : List Nat} (hf : f < cc.size) (hargs : ∀ a ∈ args, a < cc.size) :
    ExtendsTo cc (cc.addApps f args hf hargs).1 := by
  induction args generalizing cc f with
  | nil => exact refl
  | cons a args ih => exact (addApp hf (hargs a (.head _))).trans (ih ..)

theorem merge (hi : i < cc.size) (hj : j < cc.size) : ExtendsTo cc (cc.merge i j hi hj).1 where
  size_le := by grind
  app_iff _ := CC.app_merge hi hj
  equiv h := (CC.equiv_merge hi hj).2 (.rel (.inl h))
  app_new hn hn' := absurd hn' (by grind)

theorem merge! : ExtendsTo cc (cc.merge! i j).1 := by
  unfold CC.merge!
  split
  · exact merge ..
  · exact refl

theorem find (hi : i < cc.size) : ExtendsTo cc (cc.find i hi).1 where
  size_le := by grind
  app_iff _ := CC.app_find hi
  equiv := (CC.equiv_find hi).2
  app_new hn hn' := absurd hn' (by grind)

theorem same (hi : i < cc.size) (hj : j < cc.size) : ExtendsTo cc (cc.same i j hi hj).1 where
  size_le := by grind
  app_iff _ := CC.app_same hi hj
  equiv := (CC.equiv_same hi hj).2
  app_new hn hn' := absurd hn' (by grind)

end ExtendsTo

end LeanCongruenceClosure.CC
