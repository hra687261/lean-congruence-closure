import LeanCongruenceClosure.Basic
import LeanCongruenceClosure.Lemmas
import LeanCongruenceClosure.Log

/-! # A congruence closure that explains its equalities

`ExplainCC` is a `CC` with a log of its merges. It's a separate type, so that `CC` doesn't pay for
the log. `s.explain x y` returns the steps that prove `x = y`.

## What is proved

* `merge_cc`, `addApp_cc`, etc.: the operations do the same as those of `CC`, so the theorems of
  `Lemmas.lean` apply to `s.cc`.
* `explain_isSome`: `explain x y` returns an explanation iff `x` and `y` are equivalent.
* `check_explain`: `Explanation.check` accepts it.
* `merged_merge`: the merges in an explanation were really made, with these labels.
* `addAppNew`, `rep_addAppNew`: adds an application as a new node, even if there is a congruent one,
  and changes no other representative.
* `explain_merge`, `explain_addApp`, etc.: once two nodes are equivalent, their explanation never
  changes. -/

namespace LeanCongruenceClosure

open LeanUnionFind

universe u

/-- A congruence closure, and the log of its merges. As with `CC`, use only the structure returned
by an operation. `α` is the type of the labels. Without labels, write just `ExplainCC`. -/
structure ExplainCC (α : Type u := PUnit) where
  cc : CC
  log : Log α
  wf : log.WF cc.uf cc.fn cc.arg

/-- The pairs that `recheck` adds to `pending` are congruent applications. -/
theorem CC.recheck_congruent {R : Nat → Nat → Prop} {uf : UF} {fn arg : Array Nat} {new : Nat}
    {hnew : new < uf.size} {todo : List Nat} {index : Index} {pending : List (Nat × Nat)}
    {wf : WF uf fn arg index R pending new todo} :
    ∀ i j, (i, j) ∈ (recheck uf fn arg new hnew todo index pending wf).1.2 →
      (i, j) ∈ pending ∨ Log.Congruent uf.Equiv fn arg i j := by
  fun_induction recheck uf fn arg new hnew todo index pending wf with
  | case1 => exact fun _ _ => .inl
  | case2 _ _ _ _ _ _ _ _ h ih => simpa only [h, dite_true] using ih
  | case3 index _ app _ _ _ _ _ h _ _ h' _ _ ih =>
    have h' : index.table.getD (key (uf.rep fn[app]) (uf.rep arg[app])) app = app := h'
    simpa only [h, h', Bool.false_eq_true, dite_true, dite_false] using ih
  | case4 index pending app todo wf _ _ _ h k other h' _ ih =>
    intro i j hij
    have h'' : ¬index.table.getD (key (uf.rep fn[app]) (uf.rep arg[app])) app = app := h'
    simp only [h, h'', Bool.false_eq_true, dite_false] at hij
    rcases ih i j hij with hij | hij
    · rcases List.mem_cons.1 hij with hij | hij
      · have ht : index.table[k]? = some other := by
          simp only [other, Std.HashMap.getD_eq_getD_getElem?] at h' ⊢
          cases ht : index.table[k]? <;> simp_all
        have ⟨_, g, b, hm, hg, hb⟩ := wf.table_app _ _ _ ht
        cases hij
        exact .inr ⟨_, _, g, b, wf.head_app, hm, hg.symm, hb.symm⟩
      · exact .inl hij
    · exact .inr hij

theorem Log.Congruent.subst {uf uf' : UF} {fn arg : Array Nat} {old new n m : Nat}
    (h : Congruent uf.Equiv fn arg n m) (hs : uf.IsSubst uf' old new) :
    Congruent uf'.Equiv fn arg n m := by
  have ⟨f, a, g, b, hn, hm, hf, ha⟩ := h
  have equiv {x y} (h : uf.Equiv x y) : uf'.Equiv x y := by
    simp only [UF.Equiv, hs.rep_eq] at *; rw [h]
  exact ⟨f, a, g, b, hn, hm, equiv hf, equiv ha⟩

namespace ExplainCC

variable {α : Type u}

/-- Merges the classes of each pair in `pending`, and of the applications that
    become congruent. It also writes each merge to the log. `label` is that of the first pair of
    `pending`, if it's not a congruence. -/
def propagate {R : Nat → Nat → Prop} (uf : UF) (fn arg : Array Nat) (index : Index) (log : Log α)
    (label : Option α) (pending : List (Nat × Nat)) (wf : WF uf fn arg index R pending 0 [])
    (hlog : log.WF uf fn arg)
    (hpending : ∀ i j, (i, j) ∈ pending →
      Log.Congruent uf.Equiv fn arg i j ∨ label ≠ none ∧ pending = [(i, j)]) :
    { r : UF × Index × Log α // WF r.1 fn arg r.2.1 R [] 0 [] ∧ r.2.2.WF r.1 fn arg } :=
  match pending with
  | [] => ⟨(uf, index, log), wf, hlog⟩
  | (i, j) :: pending =>
    have ⟨hi, hj⟩ := wf.pending_lt i j (.head _)
    have hrest : ∀ i j, (i, j) ∈ pending → Log.Congruent uf.Equiv fn arg i j := by grind
    if h : uf.rep i = uf.rep j then
      propagate uf fn arg index log none pending (wf.skip_pair h) hlog
        fun i j h => .inl (hrest i j h)
    else
      let rep₁ := uf.rep i
      match h' : uf.linkGetSubst (uf.rep i) (uf.rep j) (UF.rep_isRoot hi) (UF.rep_isRoot hj) h with
      | (uf', old, new) =>
      have ⟨hs, hij⟩ := UF.linkGetSubst_eq h'
      have hold : old < index.uses.size := wf.uses_size ▸ hs.old_lt
      let todo := index.uses[old]
      let uses := index.uses.set! old []
      let log := log.push old
        { lhs := i, rhs := j, parent := new, rhsReplaced := new == rep₁, label }
      have hlog : log.WF uf' fn arg := hlog.subst hs (by grind) (by grind) rfl (by grind)
      match hr : CC.recheck uf' fn arg new (hs.size_eq ▸ hs.new_lt) todo { index with uses } pending
        (wf.subst hs hij hold) with
      | ⟨(index, pending'), wf⟩ =>
      have := hs.numClasses_lt
      propagate uf' fn arg index log none pending' wf hlog fun i j hm => by
        have := CC.recheck_congruent i j (by rw [hr]; exact hm)
        exact .inl (this.elim (fun h => (hrest i j h).subst hs) id)
termination_by (uf.numClasses, pending.length)

/-- The structure with no nodes. -/
def empty : ExplainCC α := ⟨.empty, ⟨#[], #[]⟩, .empty⟩

/-- Adds a constant, alone in its class, and returns the new node. As in the other
    operations, the structure is taken apart first, so that its arrays are updated in place. -/
def addConst (s : ExplainCC α) : ExplainCC α × Nat :=
  match s with
  | ⟨cc, ⟨time, links⟩, wf⟩ =>
    let r := cc.addConst
    ({ cc := r.1, log := ⟨time.push 0, links⟩
       wf := wf.push fun _ _ _ => CC.app_addConst.2 }, r.2)

/-! Lemmas on the union-find, to move to lean-union-find. -/

/-- A node just added has the lowest rank, 0, and on ties `link` replaces its second root. So the
new node is the one replaced. -/
theorem _root_.LeanUnionFind.UF.linkGetSubst_push {uf : UF} {r : Nat} (h₁ : uf.push.1.IsRoot r)
    (h₂ : uf.push.1.IsRoot uf.size) (hne : r ≠ uf.size) :
    (uf.push.1.linkGetSubst r uf.size h₁ h₂ hne).2 = (uf.size, r) := by
  have lt : r < uf.size := by have := h₁.lt; grind
  have h : ¬ (uf.push.1.rank[r]'(uf.push.1.wf.size_eq ▸ h₁.lt) <
      uf.push.1.rank[uf.size]'(uf.push.1.wf.size_eq ▸ h₂.lt)) := by
    have := uf.wf.size_eq
    simp [UF.push, UF.size, this]
  have hp := h₁.parent_eq
  simp only [UF.linkGetSubst]
  rw [ite_eq_left]
  simp only [UF.link, dite_eq_right h]
  split <;> grind

/-- Linking a node just added to a root `r`: `r` stays the representative. -/
theorem _root_.LeanUnionFind.UF.link_push_isSubst {uf : UF} {r : Nat} (h₁ : uf.push.1.IsRoot r)
    (h₂ : uf.push.1.IsRoot uf.size) (hne : r ≠ uf.size) :
    uf.push.1.IsSubst (uf.push.1.link r uf.size h₁ h₂ hne) uf.size r := by
  have h := UF.linkGetSubst_isSubst h₁ h₂ hne
  have h' := UF.linkGetSubst_push h₁ h₂ hne
  have e : (uf.push.1.linkGetSubst r uf.size h₁ h₂ hne).1 = uf.push.1.link r uf.size h₁ h₂ hne := by
    simp only [UF.linkGetSubst]; split <;> rfl
  simpa only [e, h'] using h

/-- `CC.addApp` returns an existing node, or adds one. -/
theorem _root_.LeanCongruenceClosure.CC.addApp_uf (cc : CC) (f a : Nat) (hf : f < cc.size)
    (ha : a < cc.size) :
    (cc.addApp f a).1 = cc ∨ (cc.addApp f a).1.uf = cc.uf.push.1 := by
  fun_cases CC.addApp cc f a hf ha with
  | case1 => exact .inl rfl
  | case2 => exact .inr rfl

/-- Returns a node equal to the application of `f` to `a`. It may be an existing
    `g b`, with `f = g` and `a = b`.
    Call `explain` on `f` and `g`, and on `a` and `b`, to know why. -/
def addApp (s : ExplainCC α) (f a : Nat) (hf : f < s.cc.size := by cc_range)
    (ha : a < s.cc.size := by cc_range) : ExplainCC α × Nat :=
  match s, hf, ha with
  | ⟨cc, ⟨time, links⟩, wf⟩, hf, ha =>
    match h : cc.addApp f a with
    | (cc', node) =>
      ({ cc := cc'
         -- not compared with `cc.size`: keeping `cc` until here would copy its arrays
         log := ⟨if cc'.size = time.size then time else time.push 0, links⟩
         wf := by
          have app f' a' n (h' : cc.App f' a' n) : cc'.App f' a' n := by
            have := (CC.app_addApp hf ha).2 (.inl h')
            rwa [h] at this
          rcases cc.addApp_uf f a hf ha with h' | h' <;> simp only [h] at h'
          · subst cc'
            simpa [wf.size.symm] using wf
          · have : cc'.size ≠ time.size := by simp [CC.size, h', UF.push_size, wf.size]
            rw [ite_eq_right this, h']
            exact wf.push app }, node)

/-- Adds the application of `f` to `a` as a new node, even if there is already a congruent one. It's
then merged with it, and the log says why. The other nodes keep their representative. -/
def addAppNew (s : ExplainCC α) (f a : Nat) (hf : f < s.cc.size := by cc_range)
    (ha : a < s.cc.size := by cc_range) : ExplainCC α × Nat :=
  match s, hf, ha with
  | ⟨⟨uf, fn, arg, index, wf⟩, ⟨time, links⟩, hlog⟩, hf, ha =>
    let node := uf.size
    have app g b n (h : App fn arg g b n) : App (fn.push f) (arg.push a) g b n := by
      have := h.lt
      have := wf.fn_size
      have := wf.arg_size
      simp only [App] at *
      grind
    let fnRep := uf.rep f
    let argRep := uf.rep a
    let k := key fnRep argRep
    match h : index.table[k]? with
    | none =>
      ({ cc :=
          { uf := uf.push.1
            fn := fn.push f
            arg := arg.push a
            index :=
              { redundant := index.redundant.push false
                uses := ((index.uses.modify fnRep (node :: ·)).modify argRep (node :: ·)).push []
                table := index.table.insert k node }
            wf := wf.addApp hf ha h }
         log := ⟨time.push 0, links⟩
         wf := hlog.push app }, node)
    | some other =>
      have lt : other < uf.size :=
        have ⟨_, _, _, h, _⟩ := wf.table_app _ _ _ h
        Nat.lt_of_lt_of_eq h.lt wf.fn_size
      let root := uf.rep other
      have hroot : uf.push.1.IsRoot root := by
        rw [show root = uf.push.1.rep other from UF.rep_push.symm]; exact UF.rep_isRoot (by grind)
      have rep_node : uf.push.1.rep node = node :=
        UF.rep_push.trans (UF.rep_outside (Nat.le_refl _))
      have hnode : uf.push.1.IsRoot node := by
        rw [← rep_node]; exact UF.rep_isRoot (by grind)
      have ne : root ≠ node := Nat.ne_of_lt (UF.rep_lt lt)
      have hs := UF.link_push_isSubst hroot hnode ne
      ({ cc :=
          { uf := uf.push.1.link root node hroot hnode ne
            fn := fn.push f
            arg := arg.push a
            index := { index with
              redundant := index.redundant.push true
              uses := index.uses.push [] }
            wf := wf.linkAppNew hf ha h hs }
         log := Log.push ⟨time.push 0, links⟩ node
          { lhs := node, rhs := other, parent := root, rhsReplaced := false, label := none }
         wf := (hlog.push app).subst hs rep_node UF.rep_push rfl fun _ =>
          have ⟨_, g, b, h₁, h₂, h₃⟩ := wf.table_app _ _ _ h
          have hf := wf.fn_size
          have ha := wf.arg_size
          ⟨f, a, g, b, by simp only [App]; grind, app _ _ _ h₁, UF.equiv_push.2 h₂.symm,
            UF.equiv_push.2 h₃.symm⟩ }, node)

/-- Returns the representative of the class of `i`. -/
def find (s : ExplainCC α) (i : Nat) (hi : i < s.cc.size := by cc_range) : ExplainCC α × Nat :=
  match s, hi with
  | ⟨cc, log, wf⟩, hi =>
    let r := cc.find i
    (⟨r.1, log, wf.mono (UF.find_size ..) (fun _ => UF.rep_find hi) fun _ _ _ => id⟩, r.2)

/-- Whether `i` and `j` are in the same class. -/
def same (s : ExplainCC α) (i j : Nat) (hi : i < s.cc.size := by cc_range)
    (hj : j < s.cc.size := by cc_range) : ExplainCC α × Bool :=
  match s, hi, hj with
  | ⟨cc, log, wf⟩, hi, hj =>
    let r := cc.same i j
    (⟨r.1, log, wf.mono (UF.same_size hi hj) (fun _ => UF.rep_same hi hj) fun _ _ _ => id⟩, r.2)

/-- Merges the classes of `i` and `j`, and of the applications that become
    congruent. Returns `true` iff `i` and `j` were in different classes.
    `label` says why `i = j`: it's the reason given by the explanations that use this merge. -/
def merge (s : ExplainCC α) (i j : Nat) (label : α := by exact ())
    (hi : i < s.cc.size := by cc_range)
    (hj : j < s.cc.size := by cc_range) : ExplainCC α × Bool :=
  match s, hi, hj with
  | ⟨⟨uf, fn, arg, index, wf⟩, log, hlog⟩, hi, hj =>
    let merged := uf.rep i != uf.rep j
    let ⟨(uf, index, log), wf, hlog⟩ := propagate uf fn arg index log (some label) [(i, j)]
      (wf.start (by grind)) hlog (by simp)
    (⟨⟨uf, fn, arg, index, wf.finish⟩, log, hlog⟩, merged)

/-- Why `x` and `y` are equal, or `none` if they aren't. -/
def explain (s : ExplainCC α) (x y : Nat) : Option (Explanation α) :=
  if s.cc.uf.rep x = s.cc.uf.rep y then some (s.log.explain s.cc.fn s.cc.arg x y) else none

/-- The function and the argument of `n`, if it's an application. -/
def app? (s : ExplainCC α) (n : Nat) : Option (Nat × Nat) :=
  match s.cc.fn[n]?, s.cc.arg[n]? with
  | some f, some a => if f = n then none else some (f, a)
  | _, _ => none

/-- `merge i j label` was called, when `i` and `j` weren't equivalent yet. -/
def Merged (s : ExplainCC α) (i j : Nat) (label : α) : Prop :=
  ∃ l ∈ s.log.links, l.lhs = i ∧ l.rhs = j ∧ l.label = some label

/-! ## The explanations are right -/

variable {s : ExplainCC α} {x y i j f a : Nat} {label m : α}

theorem app?_eq {n : Nat} : s.app? n = some (f, a) ↔ s.cc.App f a n := by
  simp only [app?, CC.App, App]
  grind

/-- Exactly the equivalent nodes have an explanation. -/
theorem explain_isSome : (s.explain x y).isSome ↔ s.cc.Equiv x y := by
  simp only [explain, CC.Equiv, UF.Equiv]
  split <;> simp_all

/-- The checker accepts the explanations, for any `merged` that knows the merges made. -/
theorem check_explain {e : Explanation α} {merged : α → Nat → Nat → Bool}
    (hm : ∀ i j label, s.Merged i j label → merged label i j = true)
    (h : s.explain x y = some e) : e.check s.app? merged x y = true := by
  simp only [explain] at h
  split at h
  · rename_i hxy
    obtain rfl := Option.some.inj h
    exact Log.check_explain s.wf (fun _ _ _ => app?_eq.2)
      (fun e l n hl hn => hm _ _ _ ⟨l, Array.mem_of_getElem? hl, rfl, rfl, hn⟩) hxy
  · simp at h

theorem propagate_links {R : Nat → Nat → Prop} {uf : UF} {fn arg : Array Nat} {index : Index}
    {log : Log α} {label : Option α} {pending : List (Nat × Nat)}
    {wf : WF uf fn arg index R pending 0 []} {hlog : log.WF uf fn arg}
    {hp : ∀ i j, (i, j) ∈ pending →
      Log.Congruent uf.Equiv fn arg i j ∨ label ≠ none ∧ pending = [(i, j)]} :
    ∀ l ∈ (propagate uf fn arg index log label pending wf hlog hp).1.2.2.links,
      l ∈ log.links ∨ l.label = none ∨ l.label = label ∧ (l.lhs, l.rhs) ∈ pending := by
  fun_induction propagate uf fn arg index log label pending wf hlog hp with
  | case1 => exact fun _ => .inl
  | case2 =>
    rename_i h _ _ ih
    simp only [h, dite_true]
    exact fun l hl => (ih l hl).imp_right fun h => .inl (h.elim id (·.1))
  | case3 =>
    rename_i h rep₁ uf' old new h' _ _ _ todo uses log' _ index pending' wf hr _ _ _ ih
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    simp only [todo, uses] at hr
    simp only [h, dite_false, hr]
    intro l hl
    rcases ih l hl with hl | hl | hl
    · rcases Array.mem_push.1 hl with hl | rfl
      · exact .inl hl
      · exact .inr (.inr ⟨rfl, .head _⟩)
    · exact .inr (.inl hl)
    · exact .inr (.inl hl.1)

/-! ## The operations do the same as those of `CC` -/

theorem propagate_eq {R : Nat → Nat → Prop} {uf : UF} {fn arg : Array Nat} {index : Index}
    {log : Log α} {label : Option α} {pending : List (Nat × Nat)}
    {wf : WF uf fn arg index R pending 0 []} {hlog : log.WF uf fn arg}
    {hp : ∀ i j, (i, j) ∈ pending →
      Log.Congruent uf.Equiv fn arg i j ∨ label ≠ none ∧ pending = [(i, j)]} :
    have r := (propagate uf fn arg index log label pending wf hlog hp).1
    (r.1, r.2.1) = (CC.propagate uf fn arg index pending wf).1 := by
  fun_induction propagate uf fn arg index log label pending wf hlog hp with
  | case1 => rw [CC.propagate]
  | case2 =>
    rename_i h _ _ ih
    rw [CC.propagate]
    simp only [h, dite_true]
    exact ih
  | case3 =>
    rename_i h rep₁ uf' old new h' _ _ _ todo uses log' _ index pending' wf hr _ _ _ ih
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    simp only [todo, uses] at hr
    rw [CC.propagate]
    simp only [h, dite_false, hr]
    exact ih

@[grind =] theorem empty_cc : (empty : ExplainCC α).cc = .empty := rfl

@[grind =] theorem addConst_cc : s.addConst.1.cc = s.cc.addConst.1 := rfl

@[grind =] theorem addConst_snd : s.addConst.2 = s.cc.size := rfl

section
variable (hf : f < s.cc.size) (ha : a < s.cc.size) (hi : i < s.cc.size) (hj : j < s.cc.size)

@[grind =] theorem addApp_cc : (s.addApp f a hf ha).1.cc = (s.cc.addApp f a hf ha).1 := rfl

@[grind =] theorem addApp_snd : (s.addApp f a hf ha).2 = (s.cc.addApp f a hf ha).2 := rfl

@[grind =] theorem find_cc : (s.find i hi).1.cc = (s.cc.find i hi).1 := rfl

@[grind =] theorem find_snd : (s.find i hi).2 = (s.cc.find i hi).2 := rfl

@[grind =] theorem same_cc : (s.same i j hi hj).1.cc = (s.cc.same i j hi hj).1 := rfl

@[grind =] theorem same_snd : (s.same i j hi hj).2 = (s.cc.same i j hi hj).2 := rfl

@[grind =] theorem merge_cc : (s.merge i j label hi hj).1.cc = (s.cc.merge i j hi hj).1 := by
  have h := propagate_eq (hlog := s.wf) (label := some label) (hp := by simp)
    (wf := s.cc.wf.start (pending := [(i, j)]) (by grind))
  simp only [Prod.ext_iff] at h
  simp only [merge, CC.merge, CC.mk.injEq, true_and]
  exact h

@[grind =] theorem merge_snd : (s.merge i j label hi hj).2 = (s.cc.merge i j hi hj).2 := rfl

/-! ## The merges in the explanations were really made -/

theorem merged_empty : ¬(empty : ExplainCC α).Merged x y m := by simp [Merged, empty]

theorem merged_addConst : s.addConst.1.Merged x y m ↔ s.Merged x y m := .rfl

theorem merged_addApp : (s.addApp f a hf ha).1.Merged x y m ↔ s.Merged x y m := .rfl

theorem merged_find : (s.find i hi).1.Merged x y m ↔ s.Merged x y m := .rfl

theorem merged_same : (s.same i j hi hj).1.Merged x y m ↔ s.Merged x y m := .rfl

/-- `merge i j label` adds at most itself. -/
theorem merged_merge (h : (s.merge i j label hi hj).1.Merged x y m) :
    s.Merged x y m ∨ x = i ∧ y = j ∧ m = label := by
  have ⟨l, hl, hx, hy, hm⟩ := h
  rcases propagate_links l hl with hl | hn | ⟨hn, hp⟩
  · exact .inl ⟨l, hl, hx, hy, hm⟩
  · simp [hn] at hm
  · simp only [List.mem_singleton, Prod.mk.injEq] at hp
    grind

end

/-! ## Several arguments -/

/-- Applies `f` to `args`, one at a time. `addApps f [a, b]` returns a node equal
to `(f a) b`. -/
def addApps (s : ExplainCC α) (f : Nat) (args : List Nat) (hf : f < s.cc.size := by cc_range)
    (hargs : ∀ a ∈ args, a < s.cc.size := by cc_range) : ExplainCC α × Nat :=
  match args, hargs with
  | [], _ => (s, f)
  | a :: args, hargs =>
    have ha := hargs a (.head _)
    match h : s.addApp f a with
    | (s', fa) =>
      have lt : fa < s'.cc.size ∧ s.cc.size ≤ s'.cc.size := by
        have := s.cc.addApp_lt f a hf ha
        rwa [← addApp_cc, ← addApp_snd, h] at this
      s'.addApps fa args lt.1 fun b hb => Nat.lt_of_lt_of_le (hargs b (.tail _ hb)) lt.2

theorem addApps_cc {args : List Nat} (hf : f < s.cc.size) (hargs : ∀ a ∈ args, a < s.cc.size) :
    ((s.addApps f args hf hargs).1.cc, (s.addApps f args hf hargs).2) =
      s.cc.addApps f args hf hargs := by
  fun_induction addApps s f args hf hargs with
  | case1 => rw [CC.addApps]
  | case2 s f hf a args hargs ha s' fa h lt ih =>
    rw [CC.addApps]
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ih

theorem merged_addApps {args : List Nat} (hf : f < s.cc.size) (hargs : ∀ a ∈ args, a < s.cc.size) :
    (s.addApps f args hf hargs).1.Merged x y m ↔ s.Merged x y m := by
  fun_induction addApps s f args hf hargs with
  | case1 => exact .rfl
  | case2 s f hf a args hargs ha s' fa h lt ih =>
    have := merged_addApp (x := x) (y := y) (m := m) hf ha
    rw [h] at this
    exact ih.trans this

/-! ## Later operations don't change the explanations -/

theorem propagate_le {R : Nat → Nat → Prop} {uf : UF} {fn arg : Array Nat} {index : Index}
    {log : Log α} {label : Option α} {pending : List (Nat × Nat)}
    {wf : WF uf fn arg index R pending 0 []} {hlog : log.WF uf fn arg}
    {hp : ∀ i j, (i, j) ∈ pending →
      Log.Congruent uf.Equiv fn arg i j ∨ label ≠ none ∧ pending = [(i, j)]} :
    log.Le (propagate uf fn arg index log label pending wf hlog hp).1.2.2 := by
  fun_induction propagate uf fn arg index log label pending wf hlog hp with
  | case1 => exact .refl
  | case2 =>
    rename_i h _ _ ih
    simp only [h, dite_true]
    exact ih
  | case3 =>
    rename_i log _ hlog _ _ _ _ _ _ _ _ h rep₁ uf' old new h' _ _ _ todo uses log' _ index pending'
      wf hr _ _ _ ih
    have hij := (UF.linkGetSubst_eq h').2
    obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
    simp only [todo, uses] at hr
    simp only [h, dite_false, hr]
    refine .trans (.push_link ?_) ih
    rcases hij with hij | hij <;> rw [(Prod.ext_iff.1 hij).1] <;>
      exact hlog.time_rep _

theorem explain_le {s' : ExplainCC α} (le : s.log.Le s'.log)
    (happ : ∀ f a n, s.cc.App f a n → s'.cc.App f a n) (h : s.cc.Equiv x y)
    (h' : s'.cc.Equiv x y) : s'.explain x y = s.explain x y := by
  simp only [CC.Equiv, UF.Equiv] at h h'
  simp only [explain, h, h', ite_true, s.wf.explain_eq le happ h]

theorem explain_addConst (h : s.cc.Equiv x y) : s.addConst.1.explain x y = s.explain x y :=
  explain_le .push_node (fun _ _ _ => CC.app_addConst.2) h (CC.equiv_addConst.2 h)

theorem explain_addApp (hf : f < s.cc.size) (ha : a < s.cc.size) (h : s.cc.Equiv x y) :
    (s.addApp f a hf ha).1.explain x y = s.explain x y := by
  refine explain_le ?_ (fun _ _ _ h => (CC.app_addApp hf ha).2 (.inl h)) h
    ((CC.equiv_addApp hf ha).2 h)
  simp only [addApp]
  split
  · exact .refl
  · exact .push_node

theorem explain_find (hi : i < s.cc.size) (h : s.cc.Equiv x y) :
    (s.find i hi).1.explain x y = s.explain x y :=
  explain_le .refl (fun _ _ _ => id) h ((CC.equiv_find hi).2 h)

theorem explain_same (hi : i < s.cc.size) (hj : j < s.cc.size) (h : s.cc.Equiv x y) :
    (s.same i j hi hj).1.explain x y = s.explain x y :=
  explain_le .refl (fun _ _ _ => id) h ((CC.equiv_same hi hj).2 h)

/-- So explaining `x = y` never uses a merge made after `x` and `y` became equivalent. -/
theorem explain_merge (hi : i < s.cc.size) (hj : j < s.cc.size) (h : s.cc.Equiv x y) :
    (s.merge i j label hi hj).1.explain x y = s.explain x y := by
  refine explain_le propagate_le (fun _ _ _ => id) h ?_
  rw [merge_cc]
  exact (CC.equiv_merge hi hj).2 (.rel (.inl h))

/-! ## `addAppNew` -/

section
variable {g b n : Nat} (hf : f < s.cc.size) (ha : a < s.cc.size)

theorem addAppNew_snd : (s.addAppNew f a hf ha).2 = s.cc.size := by
  simp only [addAppNew]; split <;> rfl

theorem addAppNew_fn : (s.addAppNew f a hf ha).1.cc.fn = s.cc.fn.push f := by
  simp only [addAppNew]; split <;> rfl

theorem addAppNew_size : (s.addAppNew f a hf ha).1.cc.size = s.cc.size + 1 := by
  rw [CC.size, ← CC.wf _ |>.fn_size, addAppNew_fn, Array.size_push, s.cc.wf.fn_size]

/-- The only new application is the new node. -/
theorem app_addAppNew : (s.addAppNew f a hf ha).1.cc.App g b n ↔
    s.cc.App g b n ∨ g = f ∧ b = a ∧ n = s.cc.size := by
  have := s.cc.wf.fn_size
  have := s.cc.wf.arg_size
  simp only [addAppNew]
  split <;> simp only [CC.App, App] <;> grind

/-- The new node gets the representative of a congruent application, if there is one, and the other
nodes keep theirs. -/
theorem rep_addAppNew : (s.addAppNew f a hf ha).1.cc.uf.rep x =
    if x = s.cc.size then ((s.cc.lookup f a).map s.cc.uf.rep).getD x else s.cc.uf.rep x := by
  simp only [addAppNew]
  split
  · rename_i h
    simp only [CC.lookup, h, UF.rep_push]
    split
    · rename_i h; exact UF.rep_outside (by grind)
    · rfl
  · rename_i other h
    have ⟨_, _, _, app, _⟩ := s.cc.wf.table_app _ _ _ h
    have lt := Nat.lt_of_lt_of_eq app.lt s.cc.wf.fn_size
    have out := UF.rep_outside (Nat.le_refl s.cc.uf.size)
    simp only [CC.lookup, h, Option.map_some, Option.getD_some]
    rw [(UF.link_push_isSubst _ _ _).rep_eq, UF.rep_push]
    by_cases hx : x < s.cc.uf.size
    · have := UF.rep_lt hx
      grind
    · rw [UF.rep_outside (Nat.not_lt.1 hx)]

theorem merged_addAppNew : (s.addAppNew f a hf ha).1.Merged x y m ↔ s.Merged x y m := by
  simp only [addAppNew]
  split
  · rfl
  · simp [Merged, Log.push]

/-- Once two nodes are equivalent, their explanation never changes. -/
theorem explain_addAppNew (h : s.cc.Equiv x y) :
    (s.addAppNew f a hf ha).1.explain x y = s.explain x y := by
  have out {z} (hz : ¬ z < s.cc.size) : s.cc.uf.rep z = z := UF.rep_outside (Nat.not_lt.1 hz)
  refine ExplainCC.explain_le ?_ (fun _ _ _ h => (app_addAppNew hf ha).2 (.inl h)) h ?_
  · simp only [addAppNew]
    split
    · exact .push_node
    · refine .trans .push_node (.push_link ?_)
      simp [Log.timeOf, ← s.wf.size]
  · simp only [CC.Equiv, UF.Equiv, rep_addAppNew] at h ⊢
    by_cases hx : x < s.cc.size <;> by_cases hy : y < s.cc.size
    · grind
    · have := UF.rep_lt hx; have := out hy; grind
    · have := UF.rep_lt hy; have := out hx; grind
    · grind
end

/-! ## Range checked at run time

Like the operations above, but they panic if a node is out of range, and return the structure
unchanged. -/

/-- Like `addApp`, but panics if `f` or `a` is out of range, and returns `f`. -/
def addApp! (s : ExplainCC α) (f a : Nat) : ExplainCC α × Nat :=
  if h : f < s.cc.size ∧ a < s.cc.size then s.addApp f a h.1 h.2
  else @panic _ ⟨(s, f)⟩ "ExplainCC.addApp!: node out of range"

/-- Like `addApps`, but panics if `f` or one of `args` is out of range, and returns `f`. -/
def addApps! (s : ExplainCC α) (f : Nat) (args : List Nat) : ExplainCC α × Nat :=
  if h : f < s.cc.size ∧ ∀ a ∈ args, a < s.cc.size then s.addApps f args h.1 h.2
  else @panic _ ⟨(s, f)⟩ "ExplainCC.addApps!: node out of range"

/-- Like `addAppNew`, but panics if `f` or `a` is out of range, and returns `f`. -/
def addAppNew! (s : ExplainCC α) (f a : Nat) : ExplainCC α × Nat :=
  if h : f < s.cc.size ∧ a < s.cc.size then s.addAppNew f a h.1 h.2
  else @panic _ ⟨(s, f)⟩ "ExplainCC.addAppNew!: node out of range"

/-- Like `find`, but panics if `i` is out of range, and returns `i`. -/
def find! (s : ExplainCC α) (i : Nat) : ExplainCC α × Nat :=
  if h : i < s.cc.size then s.find i h
  else @panic _ ⟨(s, i)⟩ "ExplainCC.find!: node out of range"

/-- Like `same`, but panics if `i` or `j` is out of range, and returns `false`. -/
def same! (s : ExplainCC α) (i j : Nat) : ExplainCC α × Bool :=
  if h : i < s.cc.size ∧ j < s.cc.size then s.same i j h.1 h.2
  else @panic _ ⟨(s, false)⟩ "ExplainCC.same!: node out of range"

/-- Like `merge`, but panics if `i` or `j` is out of range, and returns `false`. -/
def merge! (s : ExplainCC α) (i j : Nat) (label : α := by exact ()) : ExplainCC α × Bool :=
  if h : i < s.cc.size ∧ j < s.cc.size then s.merge i j label h.1 h.2
  else @panic _ ⟨(s, false)⟩ "ExplainCC.merge!: node out of range"

theorem addApp!_eq (hf : f < s.cc.size) (ha : a < s.cc.size) :
    s.addApp! f a = s.addApp f a hf ha := by
  simp [addApp!, hf, ha]

theorem addAppNew!_eq (hf : f < s.cc.size) (ha : a < s.cc.size) :
    s.addAppNew! f a = s.addAppNew f a hf ha := by
  simp [addAppNew!, hf, ha]

theorem addApps!_eq {args : List Nat} (hf : f < s.cc.size) (hargs : ∀ a ∈ args, a < s.cc.size) :
    s.addApps! f args = s.addApps f args hf hargs :=
  dite_eq_left ⟨hf, hargs⟩

theorem find!_eq (hi : i < s.cc.size) : s.find! i = s.find i hi := by
  simp [find!, hi]

theorem same!_eq (hi : i < s.cc.size) (hj : j < s.cc.size) :
    s.same! i j = s.same i j hi hj := by
  simp [same!, hi, hj]

theorem merge!_eq (hi : i < s.cc.size) (hj : j < s.cc.size) :
    s.merge! i j label = s.merge i j label hi hj := by
  simp [merge!, hi, hj]

end ExplainCC

end LeanCongruenceClosure
