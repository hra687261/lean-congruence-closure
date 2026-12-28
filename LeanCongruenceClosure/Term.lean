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

namespace TermCC

/-- Node `n` is equivalent to the term `t`. -/
def Denotes (s : TermCC α) : Term α → Nat → Prop
  | .const c, n => ∃ m, s.consts[c]? = some m ∧ s.cc.Equiv m n
  | .app f a, n => ∃ g b m, s.cc.App g b m ∧ s.Denotes f g ∧ s.Denotes a b ∧ s.cc.Equiv m n

/-- Constants are nodes. -/
def Valid (s : TermCC α) : Prop := ∀ (c : α) n, s.consts[c]? = some n → n < s.cc.size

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

/-- What `add` guarantees. -/
structure AddSpec (s : TermCC α) (t : Term α) (s' : TermCC α) (n : Nat) : Prop where
  valid : s'.Valid
  lt : n < s'.cc.size
  le : Le s s'
  denotes : s'.Denotes t n
  sound : ∀ {M : Type} (m : Model α M) val, Sound s m val → ∃ val, Sound s' m val

/-- Gives the value `v` to a new node. -/
theorem Sound.extend (hs : Sound s m val) (hv : s.Valid) (v : M) {cc : CC}
    {consts : Std.HashMap α Nat}
    (const : ∀ (c : α) n, consts[c]? = some n →
      s.consts[c]? = some n ∨ n = s.cc.size ∧ v = m.const c)
    (app : ∀ f a n, cc.App f a n → s.cc.App f a n ∨
      n = s.cc.size ∧ f < n ∧ a < n ∧ v = m.app (val f) (val a))
    (equiv : ∀ x y, cc.Equiv x y → s.cc.Equiv x y) :
    ∃ val, Sound { cc, consts } m val := by
  refine ⟨fun x => if x = s.cc.size then v else val x, ?_, ?_, ?_⟩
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

variable [LawfulBEq α] [LawfulHashable α]

theorem add_spec {t : Term α} : ∀ {s : TermCC α}, s.Valid →
    AddSpec s t (s.add t).1 (s.add t).2 := by
  induction t with
  | const c =>
    intro s hs
    simp only [add]
    split
    · rename_i n h
      exact ⟨hs, hs c n h, .refl, ⟨n, h, rfl⟩, fun _ val h => ⟨val, h⟩⟩
    · rename_i hc
      refine ⟨?_, by grind, ⟨by grind, ?_, ?_, ?_⟩, ⟨_, by simp, rfl⟩, fun m val h => ?_⟩
      · intro c' n
        have := hs c' n
        grind
      · grind
      · exact fun _ _ _ => CC.app_addConst.2
      · exact fun _ _ => CC.equiv_addConst.2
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
      h₁.le.trans (h₂.le.trans le), ⟨g, b, _, app, ?_, ?_, rfl⟩, fun m val h => ?_⟩
    · exact ((h₁.denotes.mono h₂.le).equiv hg.symm).mono le
    · exact (h₂.denotes.equiv hb.symm).mono le
    · have ⟨_, h⟩ := h₁.sound m val h
      have ⟨val, h⟩ := h₂.sound m _ h
      refine h.extend h₂.valid (m.app (val i) (val j)) (fun _ _ => .inl) (fun f a n h => ?_)
        fun _ _ => (CC.equiv_addApp hi hj).1
      rcases (CC.app_addApp hi hj).1 h with h | ⟨rfl, _, rfl, rfl⟩
      · exact .inl h
      · exact .inr ⟨rfl, hi, hj, rfl⟩

/-- What `merge` guarantees. -/
structure MergeSpec (s : TermCC α) (t u : Term α) (s' : TermCC α) : Prop where
  valid : s'.Valid
  le : Le s s'
  denotes : ∃ n, s'.Denotes t n ∧ s'.Denotes u n
  sound : ∀ {M : Type} (m : Model α M) val, m.eval t = m.eval u → Sound s m val →
    ∃ val, Sound s' m val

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
  have ⟨_, h⟩ := h₁.sound m val h
  have ⟨val, h⟩ := h₂.sound m _ h
  refine ⟨val, h.const, fun f a n h' => h.app f a n ((CC.app_merge hi hj).1 h'), fun x y h' => ?_⟩
  replace h' := (CC.equiv_merge hi hj).1 h'
  induction h' with
  | rel h' =>
    rcases h' with h' | ⟨rfl, rfl⟩
    · exact h.equiv _ _ h'
    · rw [h.eval ht, h.eval h₂.denotes, heq]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr app₁ app₂ _ _ ih₁ ih₂ => rw [h.app _ _ _ app₁, h.app _ _ _ app₂, ih₁, ih₂]

end TermCC

open TermCC

/-- `entails eqs t u` returns `true` iff `t = u` holds in every model of `eqs`. -/
theorem entails_iff [LawfulBEq α] [LawfulHashable α] {eqs : List (Term α × Term α)}
    {t u : Term α} : entails eqs t u = true ↔
      ∀ (M : Type) (m : Model α M), (∀ e ∈ eqs, m.eval e.1 = m.eval e.2) → m.eval t = m.eval u := by
  -- the state after merging the equalities
  have key : ∀ (eqs : List (Term α × Term α)) (s : TermCC α), s.Valid →
      have s' := eqs.foldl (fun s (t, u) => s.merge t u) s
      s'.Valid ∧ Le s s' ∧ (∀ e ∈ eqs, ∃ n, s'.Denotes e.1 n ∧ s'.Denotes e.2 n) ∧
      ∀ {M : Type} (m : Model α M) val, (∀ e ∈ eqs, m.eval e.1 = m.eval e.2) → Sound s m val →
        ∃ val, Sound s' m val := by
    intro eqs
    induction eqs with
    | nil => exact fun s hs => ⟨hs, .refl, by simp, fun _ val _ h => ⟨val, h⟩⟩
    | cons e eqs ih =>
      intro s hs
      have h := merge_spec (t := e.1) (u := e.2) hs
      have ⟨h₁, h₂, h₃, h₄⟩ := ih _ h.valid
      refine ⟨h₁, h.le.trans h₂, ?_, fun m val he h' => ?_⟩
      · intro e' he
        rcases List.mem_cons.1 he with rfl | he
        · have ⟨n, h₅, h₆⟩ := h.denotes
          exact ⟨n, h₅.mono h₂, h₆.mono h₂⟩
        · exact h₃ e' he
      · have ⟨val, h'⟩ := h.sound m val (he e (by simp)) h'
        exact h₄ m val (fun e he' => he e (by simp [he'])) h'
  have ⟨h₁, _, h₂, h₃⟩ := key eqs {} (by simp [Valid])
  simp only [entails]
  generalize eqs.foldl _ _ = s at *
  have ht := add_spec (t := t) h₁
  have hu := add_spec (t := u) ht.valid
  generalize s.add t = r₁ at ht hu ⊢
  obtain ⟨s₁, i⟩ := r₁
  generalize s₁.add u = r₂ at hu ⊢
  obtain ⟨s₂, j⟩ := r₂
  have hi : i < s₂.cc.size := Nat.lt_of_lt_of_le ht.lt hu.le.size
  have ht' := ht.denotes.mono hu.le
  simp only [CC.same!_eq hi hu.lt, CC.same_snd hi hu.lt]
  constructor
  · intro h M m he
    have ⟨_, h₄⟩ := h₃ m (fun _ => m.eval t) he ⟨by simp, by simp [CC.App, App, CC.empty], by simp⟩
    have ⟨_, h₄⟩ := ht.sound m _ h₄
    have ⟨val, h₄⟩ := hu.sound m _ h₄
    rw [← h₄.eval ht', ← h₄.eval hu.denotes, h₄.equiv _ _ h]
  · intro h
    have := h _ s₂.model fun e he => by
      have ⟨n, h₄, h₅⟩ := h₂ e he
      have le := ht.le.trans hu.le
      rw [model_eval (h₄.mono le), model_eval (h₅.mono le)]
    rw [model_eval ht', model_eval hu.denotes] at this
    exact Option.some.inj this

end LeanCongruenceClosure
