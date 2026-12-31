import LeanCongruenceClosure.Basic
import LeanCongruenceClosure.Lemmas

/-! # Equalities between terms

`entails eqs s t` decides whether `s = t` follows from the equalities `eqs`. The main theorem is
`entails_iff`: it does iff `s = t` holds in every model of `eqs`. -/

namespace LeanCongruenceClosure

/-- Constants, and applications of a term to a term. `α` is the type of the names of constants. -/
inductive Term (α : Type) where
  | const (c : α)
  | app (f a : Term α)

/-- An interpretation of the constants and of application in the type `M`. -/
structure Model (α M : Type) where
  const : α → M
  app : M → M → M

/-- The value of a term. -/
def Model.eval {α M : Type} (m : Model α M) : Term α → M
  | .const c => m.const c
  | .app f a => m.app (m.eval f) (m.eval a)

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

/-! ## Proof -/

/-- `u` is `t`, or a part of it. Example: `f a` has the subterms `f a`, `f` and `a`. -/
def Term.IsSubterm {α : Type} (u : Term α) : Term α → Prop
  | .const c => u = .const c
  | .app f a => u = .app f a ∨ u.IsSubterm f ∨ u.IsSubterm a

namespace TermCC

/-- Node `n` is equivalent to the term `t`. -/
def Denotes (s : TermCC α) : Term α → Nat → Prop
  | .const c, n => ∃ m, s.consts[c]? = some m ∧ s.cc.Equiv m n
  | .app f a, n => ∃ g b m, s.cc.App g b m ∧ s.Denotes f g ∧ s.Denotes a b ∧ s.cc.Equiv m n

/-- Constants are nodes. -/
def Valid (s : TermCC α) : Prop := ∀ (c : α) n, s.consts[c]? = some n → n < s.cc.size

/-- What the nodes are. -/
structure WF (s : TermCC α) : Prop where
  valid : s.Valid
  /-- A node is a constant or an application. -/
  node : ∀ n < s.cc.size, (∃ c : α, s.consts[c]? = some n) ∨ ∃ f a, s.cc.App f a n
  /-- Not both. -/
  not_app : ∀ (c : α) n, s.consts[c]? = some n → ∀ f a, ¬ s.cc.App f a n
  /-- Two constants have two nodes. -/
  inj : ∀ (c d : α) n, s.consts[c]? = some n → s.consts[d]? = some n → c = d

/-- `s'` knows everything that `s` does. -/
structure Le (s s' : TermCC α) : Prop where
  size : s.cc.size ≤ s'.cc.size
  consts : ∀ (c : α) n, s.consts[c]? = some n → s'.consts[c]? = some n
  app : ∀ f a n, s.cc.App f a n → s'.cc.App f a n
  equiv : ∀ x y, s.cc.Equiv x y → s'.cc.Equiv x y

/-- `val` gives to each node its value in the model `m`. -/
structure Sound {M : Type} (s : TermCC α) (m : Model α M) (val : Nat → M) : Prop where
  const : ∀ (c : α) n, s.consts[c]? = some n → val n = m.const c
  app : ∀ f a n, s.cc.App f a n → val n = m.app (val f) (val a)
  equiv : ∀ x y, s.cc.Equiv x y → val x = val y

variable {s s' s'' : TermCC α} {t u : Term α} {n n' i j : Nat} {M : Type} {m : Model α M}
  {val : Nat → M}

theorem Le.refl : Le s s := ⟨Nat.le_refl _, by simp, by simp, by simp⟩

theorem Le.trans (h : Le s s') (h' : Le s' s'') : Le s s'' :=
  ⟨Nat.le_trans h.size h'.size, fun _ _ h₁ => h'.consts _ _ (h.consts _ _ h₁),
    fun _ _ _ h₁ => h'.app _ _ _ (h.app _ _ _ h₁), fun _ _ h₁ => h'.equiv _ _ (h.equiv _ _ h₁)⟩

theorem Denotes.mono (h : Le s s') : ∀ {t n}, s.Denotes t n → s'.Denotes t n
  | .const _, _, ⟨m, h₁, h₂⟩ => ⟨m, h.consts _ _ h₁, h.equiv _ _ h₂⟩
  | .app _ _, _, ⟨g, b, m, h₁, h₂, h₃, h₄⟩ =>
    ⟨g, b, m, h.app _ _ _ h₁, h₂.mono h, h₃.mono h, h.equiv _ _ h₄⟩

theorem Denotes.equiv (h : s.Denotes t n) (h' : s.cc.Equiv n n') : s.Denotes t n' := by
  cases t with
  | const => have ⟨m, h₁, h₂⟩ := h; exact ⟨m, h₁, h₂.trans h'⟩
  | app => have ⟨g, b, m, h₁, h₂, h₃, h₄⟩ := h; exact ⟨g, b, m, h₁, h₂, h₃, h₄.trans h'⟩

/-- The value of a node is the value of its term. -/
theorem Sound.eval (hs : Sound s m val) : ∀ {t n}, s.Denotes t n → val n = m.eval t
  | .const _, _, ⟨_, h₁, h₂⟩ => (hs.equiv _ _ h₂).symm.trans (hs.const _ _ h₁)
  | .app _ _, _, ⟨_, _, _, h₁, h₂, h₃, h₄⟩ => by
    rw [← hs.equiv _ _ h₄, hs.app _ _ _ h₁, hs.eval h₂, hs.eval h₃, Model.eval]

/-- What `add` guarantees: `s'` is `s` with the term `t`, and its node is `n`. -/
structure AddSpec (s : TermCC α) (t : Term α) (s' : TermCC α) (n : Nat) : Prop where
  valid : s'.Valid
  lt : n < s'.cc.size
  /-- Nothing that `s` knew is lost. -/
  le : Le s s'
  denotes : s'.Denotes t n
  /-- The new constants are in `t`. -/
  const_new : ∀ (c : α) n, s'.consts[c]? = some n →
    s.consts[c]? = some n ∨ (Term.const c).IsSubterm t
  /-- The new applications are in `t`. -/
  app_new : ∀ f a n, s'.cc.App f a n → s.cc.App f a n ∨
    ∃ g b, (Term.app g b).IsSubterm t ∧ s'.Denotes g f ∧ s'.Denotes b a
  /-- No equality is added: every model of `s` is a model of `s'`, where the nodes of `s` keep their
  value. -/
  sound : ∀ {M : Type} (m : Model α M) val, Sound s m val →
    ∃ val', Sound s' m val' ∧ ∀ n < s.cc.size, val' n = val n

/-- Gives the value `v` to a new node. The others keep theirs. -/
theorem Sound.extend (hs : Sound s m val) (hv : s.Valid) (v : M) {cc : CC}
    {consts : Std.HashMap α Nat}
    (const : ∀ (c : α) n, consts[c]? = some n →
      s.consts[c]? = some n ∨ n = s.cc.size ∧ v = m.const c)
    (app : ∀ f a n, cc.App f a n → s.cc.App f a n ∨
      n = s.cc.size ∧ f < n ∧ a < n ∧ v = m.app (val f) (val a))
    (equiv : ∀ x y, cc.Equiv x y → s.cc.Equiv x y) :
    ∃ val', Sound { cc, consts } m val' ∧ ∀ n < s.cc.size, val' n = val n := by
  refine ⟨fun x => if x = s.cc.size then v else val x, ⟨?_, ?_, ?_⟩,
    fun n hn => ite_eq_right (Nat.ne_of_lt hn)⟩
  · intro c n h
    have := hv c n
    have := hs.const c n
    grind
  · intro f a n h
    rcases app f a n h with h | ⟨rfl, h₁, h₂, h₃⟩
    · have := CC.app_lt h
      have := hs.app f a n h
      grind
    · grind
  · intro x y h
    have h := equiv x y h
    have := hs.equiv x y h
    by_cases hx : x = s.cc.size
    · have := (CC.equiv_outside (by omega)).1 h
      grind
    · by_cases hy : y = s.cc.size
      · have := (CC.equiv_outside (by omega)).1 h.symm
        grind
      · grind

/-- A model with one value per class, and `none` for the terms without a node. -/
noncomputable def model (s : TermCC α) : Model α (Option Nat) where
  const c := s.consts[c]?.map s.cc.uf.rep
  app
    | some x, some y => open Classical in
      if h : ∃ f a n, s.cc.App f a n ∧ s.cc.uf.rep f = x ∧ s.cc.uf.rep a = y
      then some (s.cc.uf.rep h.choose_spec.choose_spec.choose) else none
    | _, _ => none

theorem model_eval : ∀ {t : Term α} {n}, s.Denotes t n → s.model.eval t = some (s.cc.uf.rep n)
  | .const c, n, ⟨m, h₁, h₂⟩ => by
    simp only [Model.eval, model, h₁, Option.map_some]
    exact congrArg some h₂
  | .app f a, n, ⟨g, b, m, h₁, h₂, h₃, h₄⟩ => by
    have h : ∃ f a n, s.cc.App f a n ∧ s.cc.uf.rep f = s.cc.uf.rep g ∧
      s.cc.uf.rep a = s.cc.uf.rep b := ⟨g, b, m, h₁, rfl, rfl⟩
    have ⟨h₅, h₆, h₇⟩ := h.choose_spec.choose_spec.choose_spec
    simp only [Model.eval, model_eval h₂, model_eval h₃]
    simp only [model, h, dite_true]
    exact congrArg some ((CC.equiv_congr h₅ h₁ h₆ h₇).trans h₄)

/-- `WF` still holds after operations on `cc`, if they only add applications. -/
theorem WF.with_cc (wf : s.WF) {cc : CC} (size : s.cc.size ≤ cc.size)
    (app : ∀ f a n, n < s.cc.size → (cc.App f a n ↔ s.cc.App f a n))
    (new : ∀ n, s.cc.size ≤ n → n < cc.size → ∃ f a, cc.App f a n) : WF { s with cc } where
  valid c n h := Nat.lt_of_lt_of_le (wf.valid c n h) size
  node n hn := by
    by_cases h : n < s.cc.size
    · exact (wf.node n h).imp_right fun ⟨f, a, h'⟩ => ⟨f, a, (app f a n h).2 h'⟩
    · exact .inr (new n (Nat.not_lt.1 h) hn)
  not_app c n h f a h' := wf.not_app c n h f a ((app f a n (wf.valid c n h)).1 h')
  inj := wf.inj

/-- What `merge` guarantees: `s'` is `s` after merging `t` and `u`. -/
structure MergeSpec (s : TermCC α) (t u : Term α) (s' : TermCC α) : Prop where
  valid : s'.Valid
  /-- Nothing that `s` knew is lost. -/
  le : Le s s'
  /-- `t` and `u` are in the same class: they have an equivalent node in common. -/
  denotes : ∃ n, s'.Denotes t n ∧ s'.Denotes u n
  /-- Only consequences of `t = u` are added: every model of `s` where `t = u` is a model of
  `s'`. -/
  sound : ∀ {M : Type} (m : Model α M) val, m.eval t = m.eval u → Sound s m val →
    ∃ val, Sound s' m val

/-- `s` knows the equalities `eqs`, and nothing that doesn't follow from them. -/
structure Knows (s : TermCC α) (eqs : List (Term α × Term α)) : Prop where
  valid : s.Valid
  denotes : ∀ e ∈ eqs, ∃ n, s.Denotes e.1 n ∧ s.Denotes e.2 n
  sound : ∀ {M : Type} [Nonempty M] (m : Model α M), (∀ e ∈ eqs, m.eval e.1 = m.eval e.2) →
    ∃ val, Sound s m val

variable {eqs : List (Term α × Term α)}

theorem Knows.add (h : Knows s eqs) (h' : AddSpec s t s' n) : Knows s' eqs where
  valid := h'.valid
  denotes e he := have ⟨n, h₁, h₂⟩ := h.denotes e he; ⟨n, h₁.mono h'.le, h₂.mono h'.le⟩
  sound m he :=
    have ⟨val, hv⟩ := h.sound m he
    have ⟨val, hv, _⟩ := h'.sound m val hv
    ⟨val, hv⟩

theorem Knows.merge (h : Knows s eqs) (h' : MergeSpec s t u s') : Knows s' (eqs ++ [(t, u)]) where
  valid := h'.valid
  denotes e he := by
    rcases List.mem_append.1 he with he | he
    · have ⟨n, h₁, h₂⟩ := h.denotes e he
      exact ⟨n, h₁.mono h'.le, h₂.mono h'.le⟩
    · obtain rfl := List.mem_singleton.1 he
      exact h'.denotes
  sound m he :=
    have ⟨val, hv⟩ := h.sound m fun e h => he e (by simp [h])
    h'.sound m val (he (t, u) (by simp)) hv

/-- Two terms are equivalent iff they are equal in every model of `eqs`. -/
theorem Knows.equiv_iff (h : Knows s eqs) (ht : s.Denotes t i) (hu : s.Denotes u j) :
    s.cc.Equiv i j ↔ ∀ (M : Type) (m : Model α M), (∀ e ∈ eqs, m.eval e.1 = m.eval e.2) →
      m.eval t = m.eval u := by
  constructor
  · intro hij M m he
    have : Nonempty M := ⟨m.eval t⟩
    have ⟨val, hv⟩ := h.sound m he
    rw [← hv.eval ht, ← hv.eval hu, hv.equiv _ _ hij]
  · intro h'
    have := h' _ s.model fun e he => by
      have ⟨n, h₁, h₂⟩ := h.denotes e he
      rw [model_eval h₁, model_eval h₂]
    rw [model_eval ht, model_eval hu] at this
    exact Option.some.inj this

variable [LawfulBEq α] [LawfulHashable α]

theorem WF.empty : ({} : TermCC α).WF where
  valid := by simp [Valid]
  node n h := absurd h (Nat.not_lt_zero n)
  not_app := by simp
  inj := by simp

theorem WF.addConst (wf : s.WF) {c : α} (hc : s.consts[c]? = none) :
    WF ⟨s.cc.addConst.1, s.consts.insert c s.cc.size⟩ where
  valid d n h := by have := wf.valid d n; grind
  node n hn := by
    by_cases hn' : n = s.cc.size
    · exact .inl ⟨c, by simp [hn']⟩
    · exact (wf.node n (by grind)).imp (fun ⟨d, hd⟩ => ⟨d, by grind⟩)
        fun ⟨f, a, h⟩ => ⟨f, a, CC.app_addConst.2 h⟩
  not_app d n hd f a app := by
    replace app := CC.app_addConst.1 app
    have := CC.app_lt app
    have := wf.not_app d n
    grind
  inj d e n hd he := by
    have := wf.inj d e n
    have := wf.valid d n
    have := wf.valid e n
    grind

theorem WF.add {t : Term α} : ∀ {s : TermCC α}, s.WF → (s.add t).1.WF := by
  induction t with
  | const c =>
    intro s wf
    simp only [TermCC.add]
    split
    · exact wf
    · exact wf.addConst ‹_›
  | app f a ihf iha =>
    intro s wf
    have wf := iha (ihf wf)
    simp only [TermCC.add, CC.addApp!]
    split
    · rename_i h
      refine wf.with_cc (by grind) (fun g b n hn => ?_) fun n hn hn' => ?_
      · exact (CC.app_addApp h.1 h.2).trans (or_iff_left fun h => Nat.ne_of_lt hn h.1)
      · rw [CC.addApp_size h.1 h.2] at hn'
        split at hn'
        · have e : n = _ := Nat.le_antisymm (Nat.le_of_lt_succ hn') hn
          exact ⟨_, _, (CC.app_addApp h.1 h.2).2 (.inr ⟨e, by rw [e]; assumption, rfl, rfl⟩)⟩
        · exact absurd hn' (Nat.not_lt.2 hn)
    · exact wf

theorem WF.merge (wf : s.WF) : (s.merge t u).WF := by
  have wf := (wf.add (t := t)).add (t := u)
  simp only [TermCC.merge, CC.merge!]
  split
  · rename_i h
    exact wf.with_cc (by grind) (fun _ _ _ _ => CC.app_merge h.1 h.2)
      fun n hn hn' => absurd hn' (by grind)
  · exact wf

theorem add_spec {t : Term α} : ∀ {s : TermCC α}, s.Valid →
    AddSpec s t (s.add t).1 (s.add t).2 := by
  induction t with
  | const c =>
    intro s hs
    simp only [add]
    split
    · rename_i n h
      exact ⟨hs, hs c n h, .refl, ⟨n, h, rfl⟩, fun _ _ => .inl, fun _ _ _ => .inl,
        fun _ val h => ⟨val, h, fun _ _ => rfl⟩⟩
    · rename_i hc
      refine ⟨?_, by grind, ⟨by grind, ?_, ?_, ?_⟩, ⟨_, by simp, rfl⟩, ?_,
        fun _ _ _ h => .inl (CC.app_addConst.1 h), fun m val h => ?_⟩
      · intro c' n
        have := hs c' n
        grind
      · grind
      · exact fun _ _ _ => CC.app_addConst.2
      · exact fun _ _ => CC.equiv_addConst.2
      · intro c' n h
        simp only [Term.IsSubterm, Term.const.injEq]
        grind
      · exact h.extend hs (m.const c) (by grind) (fun _ _ _ h => .inl (CC.app_addConst.1 h))
          fun _ _ => CC.equiv_addConst.1
  | app f a ihf iha =>
    intro s hs
    have h₁ := ihf hs
    have h₂ := iha h₁.valid
    simp only [add]
    generalize s.add f = r₁ at h₁ h₂ ⊢
    obtain ⟨s₁, i⟩ := r₁
    generalize s₁.add a = r₂ at h₂ ⊢
    obtain ⟨s₂, j⟩ := r₂
    have hi : i < s₂.cc.size := Nat.lt_of_lt_of_le h₁.lt h₂.le.size
    have hj := h₂.lt
    simp only [CC.addApp!_eq hi hj]
    have le : Le s₂ { s₂ with cc := (s₂.cc.addApp i j hi hj).1 } :=
      ⟨by grind, by simp, fun _ _ _ h => (CC.app_addApp hi hj).2 (.inl h),
        fun _ _ => (CC.equiv_addApp hi hj).2⟩
    have ⟨g, b, app, hg, hb⟩ := CC.app_addApp_new hi hj
    refine ⟨fun c n h => Nat.lt_of_lt_of_le (h₂.valid c n h) le.size, (CC.app_lt app).2.2,
      h₁.le.trans (h₂.le.trans le), ⟨g, b, _, app, ?_, ?_, rfl⟩, fun c n h => ?_,
      fun f' a' n h => ?_, fun m val h => ?_⟩
    · exact ((h₁.denotes.mono h₂.le).equiv hg.symm).mono le
    · exact (h₂.denotes.equiv hb.symm).mono le
    · rcases h₂.const_new c n h with h | h
      · exact (h₁.const_new c n h).imp_right (.inr ∘ .inl)
      · exact .inr (.inr (.inr h))
    · rcases (CC.app_addApp hi hj).1 h with h | ⟨_, _, rfl, rfl⟩
      · rcases h₂.app_new _ _ _ h with h | ⟨g, b, h, hg, hb⟩
        · exact (h₁.app_new _ _ _ h).imp_right fun ⟨g, b, h, hg, hb⟩ =>
            ⟨g, b, .inr (.inl h), (hg.mono h₂.le).mono le, (hb.mono h₂.le).mono le⟩
        · exact .inr ⟨g, b, .inr (.inr h), hg.mono le, hb.mono le⟩
      · exact .inr ⟨f, a, .inl rfl, (h₁.denotes.mono h₂.le).mono le, h₂.denotes.mono le⟩
    · have ⟨val₁, h, e₁⟩ := h₁.sound m val h
      have ⟨val₂, h, e₂⟩ := h₂.sound m _ h
      have ⟨val₃, h, e₃⟩ : ∃ val', Sound { s₂ with cc := (s₂.cc.addApp i j hi hj).1 } m val' ∧
          ∀ n < s₂.cc.size, val' n = val₂ n := by
        refine h.extend h₂.valid (m.app (val₂ i) (val₂ j)) (fun _ _ => .inl) (fun f a n h => ?_)
          fun _ _ => (CC.equiv_addApp hi hj).1
        rcases (CC.app_addApp hi hj).1 h with h | ⟨rfl, _, rfl, rfl⟩
        · exact .inl h
        · exact .inr ⟨rfl, hi, hj, rfl⟩
      refine ⟨val₃, h, fun n hn => ?_⟩
      have hn₁ := Nat.lt_of_lt_of_le hn h₁.le.size
      rw [e₃ n (Nat.lt_of_lt_of_le hn₁ h₂.le.size), e₂ n hn₁, e₁ n hn]

theorem merge_spec (hs : s.Valid) : MergeSpec s t u (s.merge t u) := by
  have h₁ := add_spec (t := t) hs
  have h₂ := add_spec (t := u) h₁.valid
  simp only [merge]
  generalize s.add t = r₁ at h₁ h₂ ⊢
  obtain ⟨s₁, i⟩ := r₁
  generalize s₁.add u = r₂ at h₂ ⊢
  obtain ⟨s₂, j⟩ := r₂
  have hi : i < s₂.cc.size := Nat.lt_of_lt_of_le h₁.lt h₂.le.size
  have hj := h₂.lt
  have ht := h₁.denotes.mono h₂.le
  simp only [CC.merge!_eq hi hj]
  have le : Le s₂ { s₂ with cc := (s₂.cc.merge i j hi hj).1 } :=
    ⟨by grind, by simp, fun _ _ _ => (CC.app_merge hi hj).2,
      fun _ _ h => (CC.equiv_merge hi hj).2 (.rel (.inl h))⟩
  refine ⟨fun c n h => Nat.lt_of_lt_of_le (h₂.valid c n h) le.size, h₁.le.trans (h₂.le.trans le),
    ⟨j, (ht.mono le).equiv ((CC.equiv_merge hi hj).2 (.rel (.inr ⟨rfl, rfl⟩))),
      h₂.denotes.mono le⟩, fun m val heq h => ?_⟩
  have ⟨_, h, _⟩ := h₁.sound m val h
  have ⟨val, h, _⟩ := h₂.sound m _ h
  exact ⟨val, h.const, fun f a n h' => h.app f a n ((CC.app_merge hi hj).1 h'), fun _ _ =>
    CC.merge_val hi hj h.app h.equiv (by rw [h.eval ht, h.eval h₂.denotes, heq])⟩

theorem Knows.empty : Knows ({} : TermCC α) [] :=
  ⟨by simp [Valid], by simp, fun {M} ⟨v⟩ _ _ =>
    ⟨fun _ => v, by simp, by simp [CC.App, App, CC.empty], by simp⟩⟩

end TermCC

open TermCC

/-- `entails eqs t u` returns `true` iff `t = u` holds in every model of `eqs`. -/
theorem entails_iff [LawfulBEq α] [LawfulHashable α] {eqs : List (Term α × Term α)}
    {t u : Term α} : entails eqs t u = true ↔
      ∀ (M : Type) (m : Model α M), (∀ e ∈ eqs, m.eval e.1 = m.eval e.2) → m.eval t = m.eval u := by
  -- the state after merging the equalities
  have key : ∀ (eqs eqs₀ : List (Term α × Term α)) (s : TermCC α), Knows s eqs₀ →
      Knows (eqs.foldl (fun s (t, u) => s.merge t u) s) (eqs₀ ++ eqs) := by
    intro eqs
    induction eqs with
    | nil => exact fun _ _ h => by simpa using h
    | cons e eqs ih => exact fun _ _ h => by simpa using ih _ _ (h.merge (merge_spec h.valid))
  have h := key eqs [] {} .empty
  simp only [List.nil_append] at h
  simp only [entails]
  generalize eqs.foldl _ _ = s at h ⊢
  have ht := add_spec (t := t) h.valid
  have hu := add_spec (t := u) ht.valid
  have hi := Nat.lt_of_lt_of_le ht.lt hu.le.size
  rw [CC.same!_eq hi hu.lt, CC.same_snd hi hu.lt]
  exact ((h.add ht).add hu).equiv_iff (ht.denotes.mono hu.le) hu.denotes

end LeanCongruenceClosure
