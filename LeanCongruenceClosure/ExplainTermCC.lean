import LeanCongruenceClosure.ExplainCC
import LeanCongruenceClosure.Term

/-! # Explanations of equalities between terms

`ExplainTermCC` is a congruence closure on terms. `explain t u` gives the steps that prove `t = u`.
It is to `ExplainCC` what `TermCC` is to `CC`.

Explanations are between nodes, so each term gets its own node. Example: once `a = b`, adding `f b`
gives it a new node, even if `f a` has one. The log then has a step that says `f a = f b`, by
congruence. If `f b` got the node of `f a`, explanations would miss that `a = b` is needed.

## What is proved

* `isNode_unique`, `isNode_inj`, `exists_term`: each term has at most one node, and each node is
  that of exactly one term.
* `add_spec`: `add t` returns the node of `t`, and doesn't change the representatives of the nodes
  that were there.
* `merge_spec`: `merge t u label` logs at most one merge, between the nodes of `t` and `u`.
* `explain_isSome`: `explain t u` returns an explanation iff `t = u` holds in every model of the
  equalities merged.
* `explain_sound`: the merges in the explanation are enough to prove `t = u`. -/

namespace LeanCongruenceClosure

universe u

/-- A congruence closure that explains its equalities, where each term has its own node. `α` is the
    type of the names of constants, and `β` the type of the labels. -/
structure ExplainTermCC (α : Type) (β : Type u := PUnit) [BEq α] [Hashable α] where
  cc : ExplainCC β := .empty
  consts : Std.HashMap α Nat := ∅
  /-- Maps `key f a` to the node of `f a`. Even if `a = b`, `key f a` and `key f b` have different
      nodes. -/
  apps : Std.HashMap Nat Nat := ∅

variable {α : Type} {β : Type u} [BEq α] [Hashable α]

namespace ExplainTermCC

/-- Returns the application of the node `f` to the node `a`, and adds it if it isn't there yet.
    Panics if `f` or `a` is out of range. -/
def addApp! (s : ExplainTermCC α β) (f a : Nat) : ExplainTermCC α β × Nat :=
  let k := key f a
  match s.apps[k]? with
  | some n => (s, n)
  | none =>
    let (cc, n) := s.cc.addAppNew! f a
    ({ s with cc, apps := s.apps.insert k n }, n)

/-- Adds a term, if it isn't there yet. Returns its node. -/
def add (s : ExplainTermCC α β) : Term α → ExplainTermCC α β × Nat
  | .const c =>
    match s.consts[c]? with
    | some n => (s, n)
    | none =>
      let (cc, n) := s.cc.addConst
      ({ s with cc, consts := s.consts.insert c n }, n)
  | .app f a =>
    let (s, f) := s.add f
    let (s, a) := s.add a
    s.addApp! f a

/-- Asserts that two terms are equal. `label` identifies this equality in the explanations. -/
def merge (s : ExplainTermCC α β) (t u : Term α) (label : β := by exact ()) : ExplainTermCC α β :=
  let (s, i) := s.add t
  let (s, j) := s.add u
  { s with cc := (s.cc.merge! i j label).1 }

/-- Why `t = u`, or `none` if it doesn't follow from the equalities merged.
    The two terms are added first, if they aren't there yet. -/
def explain (s : ExplainTermCC α β) (t u : Term α) : ExplainTermCC α β × Option (Explanation β) :=
  let (s, i) := s.add t
  let (s, j) := s.add u
  (s, s.cc.explain i j)

/-! ## The nodes and the terms -/

/-- The same nodes and classes, without what is needed for explanations. -/
def terms (s : ExplainTermCC α β) : TermCC α := ⟨s.cc.cc, s.consts⟩

/-- What the nodes are. -/
structure WF (s : ExplainTermCC α β) : Prop where
  valid : s.terms.Valid
  /-- A node is a constant or an application. -/
  node : ∀ n < s.cc.cc.size, (∃ c : α, s.consts[c]? = some n) ∨ ∃ f a, s.cc.cc.App f a n
  /-- Not both. -/
  not_app : ∀ (c : α) n, s.consts[c]? = some n → ∀ f a, ¬ s.cc.cc.App f a n
  /-- Two constants have two nodes. -/
  inj : ∀ (c d : α) n, s.consts[c]? = some n → s.consts[d]? = some n → c = d
  apps : ∀ f a n, s.apps[key f a]? = some n ↔ s.cc.cc.App f a n

/-- `n` is the node of the term `t`. -/
def IsNode (s : ExplainTermCC α β) : Term α → Nat → Prop
  | .const c, n => s.consts[c]? = some n
  | .app f a, n => ∃ i j, s.IsNode f i ∧ s.IsNode a j ∧ s.cc.cc.App i j n

variable {s s' : ExplainTermCC α β} {t u : Term α} {label m : β} {x y n n' f a : Nat}

/-- A term has at most one node. -/
theorem isNode_unique (wf : s.WF) : ∀ {t n n'}, s.IsNode t n → s.IsNode t n' → n = n'
  | .const _, _, _, h, h' => Option.some.inj (h.symm.trans h')
  | .app .., n, n', ⟨i, j, h₁, h₂, h₃⟩, ⟨i', j', h₁', h₂', h₃'⟩ => by
    cases isNode_unique wf h₁ h₁'
    cases isNode_unique wf h₂ h₂'
    exact Option.some.inj (((wf.apps _ _ _).2 h₃).symm.trans ((wf.apps _ _ _).2 h₃'))

/-- Two terms have two nodes. -/
theorem isNode_inj (wf : s.WF) : ∀ {t u n}, s.IsNode t n → s.IsNode u n → t = u
  | .const _, .const _, _, h, h' => congrArg _ (wf.inj _ _ _ h h')
  | .const _, .app .., _, h, ⟨_, _, _, _, h'⟩ => absurd h' (wf.not_app _ _ h _ _)
  | .app .., .const _, _, ⟨_, _, _, _, h⟩, h' => absurd h (wf.not_app _ _ h' _ _)
  | .app .., .app .., n, ⟨i, j, h₁, h₂, h₃⟩, ⟨i', j', h₁', h₂', h₃'⟩ => by
    obtain rfl : i = i' := by have := h₃.1; have := h₃'.1; simp_all
    obtain rfl : j = j' := by have := h₃.2.1; have := h₃'.2.1; simp_all
    rw [isNode_inj wf h₁ h₁', isNode_inj wf h₂ h₂']

/-- Every node is that of a term. -/
theorem exists_term (wf : s.WF) (hn : n < s.cc.cc.size) : ∃ t, s.IsNode t n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
  rcases wf.node n hn with ⟨c, h⟩ | ⟨f, a, h⟩
  · exact ⟨.const c, h⟩
  · have ⟨hf, ha, _⟩ := CC.app_lt h
    have ⟨t, ht⟩ := ih f hf (Nat.lt_trans hf hn)
    have ⟨u, hu⟩ := ih a ha (Nat.lt_trans ha hn)
    exact ⟨.app t u, f, a, ht, hu, h⟩

theorem IsNode.lt (wf : s.WF) : ∀ {t n}, s.IsNode t n → n < s.cc.cc.size
  | .const _, _, h => wf.valid _ _ h
  | .app .., _, ⟨_, _, _, _, h⟩ => (CC.app_lt h).2.2

theorem IsNode.mono (h : TermCC.Le s.terms s'.terms) : ∀ {t n}, s.IsNode t n → s'.IsNode t n
  | .const _, _, h' => h.consts _ _ h'
  | .app .., _, ⟨i, j, h₁, h₂, h₃⟩ => ⟨i, j, h₁.mono h, h₂.mono h, h.app _ _ _ h₃⟩

theorem IsNode.denotes : ∀ {t n}, s.IsNode t n → s.terms.Denotes t n
  | .const _, n, h => ⟨n, h, rfl⟩
  | .app .., n, ⟨i, j, h₁, h₂, h₃⟩ => ⟨i, j, n, h₃, h₁.denotes, h₂.denotes, rfl⟩


/-! ## `add` -/

/-- What `addApp!` guarantees: `s'` is `s` with the application `n` of `f` to `a`. -/
structure AppSpec (s : ExplainTermCC α β) (f a : Nat) (s' : ExplainTermCC α β) (n : Nat) :
    Prop where
  wf : s'.WF
  /-- Nothing that `s` knew is lost. -/
  le : TermCC.Le s.terms s'.terms
  app : s'.cc.cc.App f a n
  consts : s'.consts = s.consts
  /-- No other application is added. -/
  app_new : ∀ g b x, s'.cc.cc.App g b x → s.cc.cc.App g b x ∨ g = f ∧ b = a
  /-- The nodes of `s` keep their representative. -/
  rep : ∀ x < s.cc.cc.size, s'.cc.cc.uf.rep x = s.cc.cc.uf.rep x
  /-- No equality is added: every model of `s` is a model of `s'`, where the nodes of `s` keep their
  value. -/
  sound : ∀ {M : Type} (m : Model α M) val, TermCC.Sound s.terms m val →
    ∃ val', TermCC.Sound s'.terms m val' ∧ ∀ x < s.cc.cc.size, val' x = val x

theorem addApp!_spec (wf : s.WF) (hf : f < s.cc.cc.size) (ha : a < s.cc.cc.size) :
    AppSpec s f a (s.addApp! f a).1 (s.addApp! f a).2 := by
  simp only [addApp!]
  split
  · rename_i n h
    exact ⟨wf, .refl, (wf.apps _ _ _).1 h, rfl, fun _ _ _ => .inl, fun _ _ => rfl,
      fun _ val h => ⟨val, h, fun _ _ => rfl⟩⟩
  · rename_i h
    rw [ExplainCC.addAppNew!_eq hf ha]
    have size := ExplainCC.addAppNew_size hf ha
    have app {g b n} := ExplainCC.app_addAppNew (g := g) (b := b) (n := n) hf ha
    have rep {x} := ExplainCC.rep_addAppNew (x := x) hf ha
    simp only [ExplainCC.addAppNew_snd hf ha]
    generalize (s.cc.addAppNew f a hf ha).1 = cc at size app rep ⊢
    have old {x} (hx : x < s.cc.cc.size) : cc.cc.uf.rep x = s.cc.cc.uf.rep x := by
      rw [rep, ite_eq_right (Nat.ne_of_lt hx)]
    have out {x} (hx : ¬ x < s.cc.cc.size) : s.cc.cc.uf.rep x = x :=
      LeanUnionFind.UF.rep_outside (Nat.not_lt.1 hx)
    have in' {x} (hx : x < s.cc.cc.size) : s.cc.cc.uf.rep x < s.cc.cc.size :=
      LeanUnionFind.UF.rep_lt hx
    refine ⟨⟨?_, ?_, ?_, wf.inj, ?_⟩, ⟨?_, fun _ _ => id, fun _ _ _ h => app.2 (.inl h), ?_⟩,
      app.2 (.inr ⟨rfl, rfl, rfl⟩), rfl, fun _ _ _ h => (app.1 h).imp_right fun h => ⟨h.1, h.2.1⟩,
      fun _ => old, fun m val hv => ?_⟩
    · exact fun c n h => by have := wf.valid c n h; simp only [terms] at *; omega
    · intro n hn
      by_cases hn' : n = s.cc.cc.size
      · exact .inr ⟨f, a, app.2 (.inr ⟨rfl, rfl, hn'⟩)⟩
      · exact (wf.node n (by simp only at hn; omega)).imp_right fun ⟨g, b, h⟩ =>
          ⟨g, b, app.2 (.inl h)⟩
    · intro c n hc g b h
      rcases app.1 h with h | ⟨_, _, rfl⟩
      · exact wf.not_app c n hc g b h
      · exact Nat.lt_irrefl _ (wf.valid c _ hc)
    · intro g b n
      have none n : ¬ s.cc.cc.App f a n := fun h' => by simp [(wf.apps f a n).2 h'] at h
      have := wf.apps g b n
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq, key_inj, app]
      split
      · rename_i h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Option.some.injEq, true_and, none n, false_or]
        exact eq_comm
      · grind
    · simp only [terms]; omega
    · intro x y h
      simp only [terms, CC.Equiv, LeanUnionFind.UF.Equiv] at h ⊢
      by_cases hx : x < s.cc.cc.size <;> by_cases hy : y < s.cc.cc.size
      · rw [old hx, old hy, h]
      · have := in' hx; have := out hy; omega
      · have := in' hy; have := out hx; omega
      · rw [out hx, out hy] at h; rw [h]
    · have lt {g b n} (h : s.cc.cc.App g b n) := CC.app_lt h
      refine ⟨fun x => if x = s.cc.cc.size then m.app (val f) (val a) else val x, ⟨?_, ?_, ?_⟩,
        fun x hx => ite_eq_right (Nat.ne_of_lt hx)⟩
      · intro c n h
        have := wf.valid c n h
        have := hv.const c n h
        simp only [terms] at *
        grind
      · intro g b n h
        rcases app.1 h with h | ⟨rfl, rfl, rfl⟩
        · have := lt h
          have := hv.app g b n h
          grind
        · grind
      · -- a congruent application has the value of the new node
        have new y (hy : y ≠ s.cc.cc.size)
            (h : cc.cc.uf.rep s.cc.cc.size = cc.cc.uf.rep y) : m.app (val f) (val a) = val y := by
          rw [rep, ite_eq_left rfl, rep, ite_eq_right hy] at h
          cases hl : s.cc.cc.lookup f a with
          | none =>
            simp only [hl, Option.map_none, Option.getD_none] at h
            by_cases hy' : y < s.cc.cc.size
            · have := in' hy'; omega
            · have := out hy'; omega
          | some o =>
            simp only [hl, Option.map_some, Option.getD_some] at h
            have ⟨g, b, h₁, h₂, h₃⟩ := CC.lookup_eq_some hl
            rw [← hv.equiv _ _ h₂, ← hv.equiv _ _ h₃, ← hv.app _ _ _ h₁]
            exact hv.equiv _ _ h
        intro x y h
        by_cases hx : x = s.cc.cc.size <;> by_cases hy : y = s.cc.cc.size
        · simp [hx, hy]
        · subst hx; simp only [hy, ite_true, ite_false]; exact new y hy h
        · subst hy; simp only [hx, ite_true, ite_false]; exact (new x hx h.symm).symm
        · simp only [hx, hy, ite_false]
          have h : cc.cc.uf.rep x = cc.cc.uf.rep y := h
          rw [rep, ite_eq_right hx, rep, ite_eq_right hy] at h
          exact hv.equiv _ _ h

variable [LawfulBEq α] [LawfulHashable α]

/-- What `add` guarantees: `s'` is `s` with the term `t`, and its node is `n`. -/
structure AddSpec (s : ExplainTermCC α β) (t : Term α) (s' : ExplainTermCC α β) (n : Nat) :
    Prop where
  wf : s'.WF
  isNode : s'.IsNode t n
  terms : TermCC.AddSpec s.terms t s'.terms n
  /-- The nodes of `s` keep their representative. -/
  rep : ∀ x < s.cc.cc.size, s'.cc.cc.uf.rep x = s.cc.cc.uf.rep x

theorem add_spec : ∀ {t : Term α} {s : ExplainTermCC α β}, s.WF →
    AddSpec s t (s.add t).1 (s.add t).2
  | .const c, s, wf => by
    simp only [add]
    split
    · rename_i n h
      exact ⟨wf, h, ⟨wf.valid, wf.valid c n h, .refl, ⟨n, h, rfl⟩, fun _ _ => .inl,
        fun _ _ _ => .inl, fun _ val h => ⟨val, h, fun _ _ => rfl⟩⟩, fun _ _ => rfl⟩
    · rename_i h
      -- the terms are those of `TermCC`
      have spec := TermCC.add_spec (t := .const c) wf.valid
      have e : s.terms.add (.const c) = (⟨s.cc.cc.addConst.1, s.consts.insert c s.cc.cc.size⟩,
          s.cc.cc.size) := by
        simp only [TermCC.add, terms, h]; rfl
      rw [e] at spec
      refine ⟨⟨spec.valid, ?_, ?_, ?_, ?_⟩, ?_, spec, fun _ _ => LeanUnionFind.UF.rep_push⟩
      · intro n hn
        by_cases hn' : n = s.cc.cc.size
        · exact .inl ⟨c, by simp [hn', ExplainCC.addConst_snd]⟩
        · have := s.cc.cc.addConst_size
          refine (wf.node n (by simp only [ExplainCC.addConst_cc] at hn; omega)).imp
            (fun ⟨d, hd⟩ => ⟨d, by grind⟩) fun ⟨f, a, h⟩ => ⟨f, a, CC.app_addConst.2 h⟩
      · intro d n hd f a app
        replace app : s.cc.cc.App f a n := CC.app_addConst.1 app
        have := CC.app_lt app
        have := wf.not_app d n
        grind
      · intro d e n hd he
        have := wf.inj d e n
        have := wf.valid d n
        have := wf.valid e n
        simp only [ExplainTermCC.terms] at *
        grind
      · exact fun f a n => (wf.apps f a n).trans CC.app_addConst.symm
      · simp [IsNode]
  | .app f a, s, wf => by
    have h₁ := add_spec (t := f) wf
    have h₂ := add_spec (t := a) h₁.wf
    have hi := Nat.lt_of_lt_of_le h₁.terms.lt h₂.terms.le.size
    have h₃ := addApp!_spec h₂.wf hi h₂.terms.lt
    simp only [add]
    have isNode : IsNode _ (.app f a) _ :=
      ⟨_, _, (h₁.isNode.mono h₂.terms.le).mono h₃.le, h₂.isNode.mono h₃.le, h₃.app⟩
    refine ⟨h₃.wf, isNode, ⟨h₃.wf.valid, isNode.lt h₃.wf, h₁.terms.le.trans
      (h₂.terms.le.trans h₃.le), isNode.denotes, fun c n h => ?_, fun i j n h => ?_,
      fun m val h => ?_⟩, fun x hx => ?_⟩
    · rcases h₂.terms.const_new c n ((congrArg (·[c]?) h₃.consts).symm.trans h) with h | h
      · exact (h₁.terms.const_new c n h).imp_right (.inr ∘ .inl)
      · exact .inr (.inr (.inr h))
    · rcases h₃.app_new i j n h with h | ⟨rfl, rfl⟩
      · rcases h₂.terms.app_new i j n h with h | ⟨g, b, h, hg, hb⟩
        · exact (h₁.terms.app_new i j n h).imp_right fun ⟨g, b, h, hg, hb⟩ =>
            ⟨g, b, .inr (.inl h), (hg.mono h₂.terms.le).mono h₃.le,
              (hb.mono h₂.terms.le).mono h₃.le⟩
        · exact .inr ⟨g, b, .inr (.inr h), hg.mono h₃.le, hb.mono h₃.le⟩
      · exact .inr ⟨f, a, .inl rfl, (h₁.terms.denotes.mono h₂.terms.le).mono h₃.le,
          h₂.terms.denotes.mono h₃.le⟩
    · have ⟨_, h, e₁⟩ := h₁.terms.sound m val h
      have ⟨_, h, e₂⟩ := h₂.terms.sound m _ h
      have ⟨val, h, e₃⟩ := h₃.sound m _ h
      refine ⟨val, h, fun x hx => ?_⟩
      have hx₁ := Nat.lt_of_lt_of_le hx h₁.terms.le.size
      rw [e₃ x (Nat.lt_of_lt_of_le hx₁ h₂.terms.le.size), e₂ x hx₁, e₁ x hx]
    · have hx₁ := Nat.lt_of_lt_of_le hx h₁.terms.le.size
      rw [h₃.rep x (Nat.lt_of_lt_of_le hx₁ h₂.terms.le.size), h₂.rep x hx₁, h₁.rep x hx]


/-! ## `merge` -/

/-- What `merge` guarantees: `s'` is `s` after merging `t` and `u`, with this label. -/
structure MergeSpec (s : ExplainTermCC α β) (t u : Term α) (label : β) (s' : ExplainTermCC α β) :
    Prop where
  wf : s'.WF
  terms : TermCC.MergeSpec s.terms t u s'.terms
  /-- At most one merge is logged, between the nodes of `t` and `u`. -/
  merged : ∀ x y m, s'.cc.Merged x y m → s.cc.Merged x y m ∨
    m = label ∧ s'.IsNode t x ∧ s'.IsNode u y

theorem _root_.LeanCongruenceClosure.ExplainCC.merged_addAppNew! {s : ExplainCC β} :
    (s.addAppNew! f a).1.Merged x y m ↔ s.Merged x y m := by
  unfold ExplainCC.addAppNew!
  split
  · exact ExplainCC.merged_addAppNew ..
  · rfl

omit [LawfulBEq α] [LawfulHashable α] in
theorem merged_add : ∀ {t : Term α} {s : ExplainTermCC α β},
    (s.add t).1.cc.Merged x y m ↔ s.cc.Merged x y m
  | .const c, s => by
    simp only [add]
    cases s.consts[c]?
    · exact ExplainCC.merged_addConst
    · rfl
  | .app f a, s => by
    simp only [add, addApp!]
    split
    · exact merged_add.trans merged_add
    · exact ExplainCC.merged_addAppNew!.trans (merged_add.trans merged_add)

theorem merge_spec (wf : s.WF) : MergeSpec s t u label (s.merge t u label) := by
  have h₁ := add_spec (t := t) wf
  have h₂ := add_spec (t := u) h₁.wf
  have hi := Nat.lt_of_lt_of_le h₁.terms.lt h₂.terms.le.size
  have hj := h₂.terms.lt
  have ht := h₁.isNode.mono h₂.terms.le
  have hu := h₂.isNode
  have hm {x y m} : ((s.add t).1.add u).1.cc.Merged x y m ↔ s.cc.Merged x y m :=
    merged_add.trans merged_add
  simp only [merge]
  generalize (s.add t).2 = i at *
  generalize ((s.add t).1.add u).2 = j at *
  have hs := h₁.terms.le.trans h₂.terms.le
  have sound : ∀ {M : Type} (m : Model α M) val, TermCC.Sound s.terms m val →
      ∃ val, TermCC.Sound ((s.add t).1.add u).1.terms m val := fun m val h =>
    have ⟨_, h, _⟩ := h₁.terms.sound m val h
    have ⟨val, h, _⟩ := h₂.terms.sound m _ h
    ⟨val, h⟩
  have wf₂ := h₂.wf
  generalize ((s.add t).1.add u).1 = s₂ at *
  replace hi : i < s₂.cc.cc.size := hi
  replace hj : j < s₂.cc.cc.size := hj
  rw [ExplainCC.merge!_eq hi hj]
  have cc := ExplainCC.merge_cc (label := label) hi hj
  have size : (s₂.cc.merge i j label hi hj).1.cc.size = s₂.cc.cc.size := by
    rw [cc, CC.merge_size]
  have app {f a n} : (s₂.cc.merge i j label hi hj).1.cc.App f a n ↔ s₂.cc.cc.App f a n := by
    rw [cc]; exact CC.app_merge hi hj
  have equiv {x y} (h : s₂.cc.cc.Equiv x y) : (s₂.cc.merge i j label hi hj).1.cc.Equiv x y := by
    rw [cc]; exact (CC.equiv_merge hi hj).2 (.rel (.inl h))
  have hij : (s₂.cc.merge i j label hi hj).1.cc.Equiv i j := by
    rw [cc]; exact (CC.equiv_merge hi hj).2 (.rel (.inr ⟨rfl, rfl⟩))
  have le : TermCC.Le s₂.terms { s₂ with cc := (s₂.cc.merge i j label hi hj).1 }.terms :=
    ⟨Nat.le_of_eq size.symm, fun _ _ => id, fun _ _ _ => app.2, fun _ _ => equiv⟩
  have valid : { s₂ with cc := (s₂.cc.merge i j label hi hj).1 }.terms.Valid :=
    fun c n h => Nat.lt_of_lt_of_le (wf₂.valid c n h) le.size
  refine ⟨⟨valid, ?_, ?_, wf₂.inj, fun f a n => (wf₂.apps f a n).trans app.symm⟩,
    ⟨valid, hs.trans le, ⟨j, (ht.mono le).denotes.equiv hij, (hu.mono le).denotes⟩, ?_⟩, ?_⟩
  · exact fun n hn => (wf₂.node n (size ▸ hn)).imp_right fun ⟨f, a, h⟩ => ⟨f, a, app.2 h⟩
  · exact fun c n hc f a h => wf₂.not_app c n hc f a (app.1 h)
  · intro M m val heq h
    have ⟨val, h⟩ := sound m val h
    refine ⟨val, h.const, fun f a n h' => h.app f a n (app.1 h'), fun x y hxy => ?_⟩
    replace hxy : (s₂.cc.merge i j label hi hj).1.cc.Equiv x y := hxy
    rw [cc] at hxy
    exact CC.merge_val hi hj h.app h.equiv (by rw [h.eval ht.denotes, h.eval hu.denotes, heq]) hxy
  · intro x y m h
    rcases ExplainCC.merged_merge hi hj h with h | ⟨rfl, rfl, rfl⟩
    · exact .inl (hm.1 h)
    · exact .inr ⟨rfl, ht.mono le, hu.mono le⟩

/-! ## The explanations -/

theorem WF.empty : ({} : ExplainTermCC α β).WF where
  valid := by simp [TermCC.Valid, terms]
  node n h := absurd h (Nat.not_lt_zero n)
  not_app := by simp
  inj := by simp
  apps := by simp [CC.App, App, ExplainCC.empty, CC.empty]

/-- `explain` returns an explanation iff `t = u` holds in every model of the equalities merged. -/
theorem explain_isSome {eqs : List (Term α × Term α × β)} :
    ((eqs.foldl (fun s (t, u, label) => s.merge t u label)
      ({} : ExplainTermCC α β)).explain t u).2.isSome ↔
      ∀ (M : Type) (m : Model α M), (∀ e ∈ eqs, m.eval e.1 = m.eval e.2.1) →
        m.eval t = m.eval u := by
  -- the state after merging the equalities
  have key : ∀ (eqs : List (Term α × Term α × β)) (eqs₀ : List (Term α × Term α))
      (s : ExplainTermCC α β), s.WF → s.terms.Knows eqs₀ →
      have s' := eqs.foldl (fun s (t, u, label) => s.merge t u label) s
      s'.WF ∧ s'.terms.Knows (eqs₀ ++ eqs.map fun e => (e.1, e.2.1)) := by
    intro eqs
    induction eqs with
    | nil => exact fun _ _ wf h => ⟨wf, by simpa using h⟩
    | cons e eqs ih =>
      intro _ _ wf h
      have spec := merge_spec (t := e.1) (u := e.2.1) (label := e.2.2) wf
      simpa using ih _ _ spec.wf (h.merge spec.terms)
  have ⟨wf, h⟩ := key eqs [] {} .empty .empty
  simp only [List.nil_append] at h
  simp only [explain]
  generalize eqs.foldl _ _ = s at wf h ⊢
  have ht := add_spec (t := t) wf
  have hu := add_spec (t := u) ht.wf
  have h := ((h.add ht.terms).add hu.terms).equiv_iff (ht.isNode.mono hu.terms.le).denotes
    hu.isNode.denotes
  simp only [List.forall_mem_map] at h
  exact ExplainCC.explain_isSome.trans h

/-- `check` only asks about the merges of the explanation. -/
theorem _root_.LeanCongruenceClosure.Explanation.check_congr {e : Explanation β}
    {app : Nat → Option (Nat × Nat)} {merged merged' : β → Nat → Nat → Bool}
    (h : ∀ st ∈ e.steps, ∀ l, st.reason = .merge l →
      merged l st.lhs st.rhs = merged' l st.lhs st.rhs) :
    e.check app merged x y = e.check app merged' x y := by
  have key : ∀ (steps : List (Step β)) sides, (∀ st ∈ steps, ∀ l, st.reason = .merge l →
      merged l st.lhs st.rhs = merged' l st.lhs st.rhs) →
      steps.foldlM (checkStep app merged) sides = steps.foldlM (checkStep app merged') sides := by
    intro steps
    induction steps with
    | nil => exact fun _ _ => rfl
    | cons st steps ih =>
      intro sides h
      have : checkStep app merged sides st = checkStep app merged' sides st := by
        have := h st (.head _)
        simp only [checkStep]
        split <;> simp_all
      rw [List.foldlM_cons, List.foldlM_cons, this]
      exact bind_congr fun sides => ih sides fun st h' => h st (.tail _ h')
  simp only [Explanation.check, key e.steps ∅ h]

/-- The merges in an explanation are enough to prove `t = u`: if each is between two terms with the
same value, then `t` and `u` have the same value. -/
theorem explain_sound (wf : s.WF) {e : Explanation β} (h : (s.explain t u).2 = some e)
    {M : Type} (m : Model α M) (hm : ∀ st ∈ e.steps, ∀ l, st.reason = .merge l →
      ∃ t' u', (s.explain t u).1.IsNode t' st.lhs ∧ (s.explain t u).1.IsNode u' st.rhs ∧
        m.eval t' = m.eval u') : m.eval t = m.eval u := by
  have ht := add_spec (t := t) wf
  have hu := add_spec (t := u) ht.wf
  have hi := ht.isNode.mono hu.terms.le
  have hj := hu.isNode
  have wf := hu.wf
  simp only [explain] at h hm
  generalize (s.add t).2 = i at *
  generalize ((s.add t).1.add u).2 = j at *
  generalize ((s.add t).1.add u).1 = s₂ at *
  classical
  -- the value of the term of a node
  let val n := if h : ∃ t, s₂.IsNode t n then m.eval h.choose else m.eval t
  have val_eq {t n} (h : s₂.IsNode t n) : val n = m.eval t := by
    have h' : ∃ t, s₂.IsNode t n := ⟨t, h⟩
    simp only [val, h', dite_true]
    rw [isNode_inj wf h'.choose_spec h]
  let merged (l : β) (i j : Nat) : Bool :=
    decide (∃ st ∈ e.steps, st.reason = .merge l ∧ st.lhs = i ∧ st.rhs = j)
  have hc : e.check s₂.cc.app? merged i j = true := by
    rw [Explanation.check_congr (merged' := fun _ _ _ => true)]
    · exact ExplainCC.check_explain (fun _ _ _ _ => rfl) h
    · intro st hst l hl
      exact decide_eq_true ⟨st, hst, hl, rfl, rfl⟩
  rw [← val_eq hi, ← val_eq hj]
  have closure := Explanation.check_sound hc
  clear ht hi hu hj h hc
  induction closure with
  | rel h =>
    have ⟨l, h⟩ := h
    have ⟨st, hst, hl, h₁, h₂⟩ := of_decide_eq_true h
    have ⟨t', u', ht', hu', e⟩ := hm st hst l hl
    subst h₁ h₂
    rw [val_eq ht', val_eq hu', e]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr h₁ h₂ _ _ ih₁ ih₂ =>
    have app {f a n} (h : s₂.cc.app? n = some (f, a)) : val n = m.app (val f) (val a) := by
      have h := ExplainCC.app?_eq.1 h
      have ⟨hf, ha, hn⟩ := CC.app_lt h
      have ⟨t, ht⟩ := exists_term wf (Nat.lt_trans hf hn)
      have ⟨u, hu⟩ := exists_term wf (Nat.lt_trans ha hn)
      rw [val_eq ht, val_eq hu, val_eq (t := .app t u) ⟨f, a, ht, hu, h⟩, Model.eval]
    rw [app h₁, app h₂, ih₁, ih₂]

end ExplainTermCC

end LeanCongruenceClosure
