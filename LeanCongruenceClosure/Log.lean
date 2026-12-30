import LeanCongruenceClosure.Explanation
import Std.Data.TreeSet

/-! # The log of merges

It remembers how the classes were merged, without shortened paths, so that `path` can find why two
nodes are equal. `Log.WF` is its invariant. -/

namespace LeanCongruenceClosure

open LeanUnionFind

universe u

/-- Two nodes whose classes were merged. The representative of one of the classes was replaced by
that of the other. -/
structure Link (α : Type u) where
  lhs : Nat
  rhs : Nat
  /-- The representative that stayed. -/
  parent : Nat
  /-- Whether the replaced representative was that of `rhs`. Otherwise, it was that of `lhs`. -/
  rhsReplaced : Bool
  /-- The label given to `merge`, or `none` if `lhs` and `rhs` are congruent applications. -/
  label : Option α

/-- The links, and when each node was replaced. -/
structure Log (α : Type u) where
  /-- `0` for a representative, and `e + 1` for a node replaced by the link `e`. -/
  time : Array Nat
  /-- The oldest first. -/
  links : Array (Link α)

namespace Log

variable {α : Type u}

/-- When `x` was replaced. -/
def timeOf (log : Log α) (x : Nat) : Nat := log.time.getD x 0

/-- Adds a link, which replaces `old` by `link.parent`. -/
def push (log : Log α) (old : Nat) (link : Link α) : Log α where
  time := log.time.set! old (log.links.size + 1)
  links := log.links.push link

/-- The link that made `x` and `y` equivalent, for `x ≠ y`. Also returns whether the replaced
representative was that of `x`. It goes up from both nodes, always from the one replaced first.
`last` is only for termination: times increase on the way up. -/
def meet (log : Log α) (last x y : Nat) : Option (Nat × Bool) :=
  let tx := log.timeOf x
  let ty := log.timeOf y
  if tx ≠ 0 ∧ (ty = 0 ∨ tx < ty) then
    if h : last < tx ∧ tx - 1 < log.links.size then
      let parent := log.links[tx - 1].parent
      if parent = y then some (tx - 1, true) else log.meet tx parent y
    else none
  else if ty ≠ 0 then
    if h : last < ty ∧ ty - 1 < log.links.size then
      let parent := log.links[ty - 1].parent
      if parent = x then some (ty - 1, false) else log.meet ty x parent
    else none
  else none
termination_by log.links.size + 1 - last

/-- The path from `x` to `y`, followed by `rest`. It uses only the links before `k`. -/
def path (log : Log α) (k x y : Nat) (rest : Path) : Path :=
  if x = y then rest else
  match log.meet 0 x y with
  | none => rest
  | some (e, isX) =>
    if h : e < k ∧ e < log.links.size then
      let link := log.links[e]
      if isX = link.rhsReplaced then
        log.path e x link.rhs ((e, true) :: log.path e link.lhs y rest)
      else
        log.path e x link.lhs ((e, false) :: log.path e link.rhs y rest)
    else rest
termination_by k

/-- The link `e` as a step. Its paths use only the links before `e`. -/
def step (log : Log α) (fn arg : Array Nat) (e : Nat) (link : Link α) : Step α where
  id := e
  lhs := link.lhs
  rhs := link.rhs
  reason := match link.label with
    | some label => .merge label
    | none => .congr (log.path e (fn.getD link.lhs 0) (fn.getD link.rhs 0) [])
        (log.path e (arg.getD link.lhs 0) (arg.getD link.rhs 0) [])

/-- Adds to `steps` the links in `todo` and all those they need, which are before `k`. The latest
one is taken first, so each one is taken once. -/
def collect (log : Log α) (fn arg : Array Nat) (k : Nat) (todo : Std.TreeSet Nat)
    (steps : List (Step α)) : List (Step α) :=
  match todo.max? with
  | none => steps
  | some e =>
    if h : e < k ∧ e < log.links.size then
      let step := log.step fn arg e log.links[e]
      let todo := todo.erase e
      let todo := match step.reason with
        | .merge _ => todo
        | .congr p q => (todo.insertMany (p.map (·.1))).insertMany (q.map (·.1))
      log.collect fn arg e todo (step :: steps)
    else steps
termination_by k

/-- Why `x` and `y` are equal, if they are equivalent. -/
def explain (log : Log α) (fn arg : Array Nat) (x y : Nat) : Explanation α :=
  let path := log.path log.links.size x y []
  ⟨log.collect fn arg log.links.size (.ofList (path.map (·.1))) [], path⟩

/-! ## Proof -/

/-- The two nodes of a link before `k`. -/
def sides? (log : Log α) (k id : Nat) : Option (Nat × Nat) :=
  if id < k then log.links[id]?.map fun l => (l.lhs, l.rhs) else none

/-- `r` was the representative of `x`, before the link `k`. -/
inductive Climb (log : Log α) (k : Nat) : Nat → Nat → Prop
  | refl {x} : Climb log k x x
  | step {x r e l} : log.timeOf x = e + 1 → e < k → log.links[e]? = some l →
      Climb log k l.parent r → Climb log k x r

/-- `x` and `y` were equivalent before the link `k`. -/
def Join (log : Log α) (k x y : Nat) : Prop := ∃ r, log.Climb k x r ∧ log.Climb k y r

/-- Applications of equivalent functions to equivalent arguments. -/
def Congruent (E : Nat → Nat → Prop) (fn arg : Array Nat) (n m : Nat) : Prop :=
  ∃ f a g b, App fn arg f a n ∧ App fn arg g b m ∧ E f g ∧ E a b

/-- The log describes the classes of `uf`. -/
structure WF (uf : UF) (fn arg : Array Nat) (log : Log α) : Prop where
  size : log.time.size = uf.size
  climb : ∀ x, log.Climb log.links.size x (uf.rep x)
  time_rep : ∀ x, log.timeOf (uf.rep x) = 0
  /-- Times increase on the way up. -/
  time_lt : ∀ x e, log.timeOf x = e + 1 → ∃ l, log.links[e]? = some l ∧
    (log.timeOf l.parent = 0 ∨ e + 1 < log.timeOf l.parent)
  /-- A link replaces one node. -/
  time_inj : ∀ x y, log.timeOf x = log.timeOf y → log.timeOf x ≠ 0 → x = y
  link : ∀ e l, log.links[e]? = some l →
    (∃ old, log.timeOf old = e + 1 ∧ log.Climb e (if l.rhsReplaced then l.rhs else l.lhs) old ∧
      log.Climb e (if l.rhsReplaced then l.lhs else l.rhs) l.parent) ∧
    (l.label = none → Congruent (log.Join e) fn arg l.lhs l.rhs)

variable {log : Log α} {uf uf' : UF} {fn arg : Array Nat} {k k' x y z r e old new : Nat}
  {link : Link α}
  {b : Bool}

theorem Climb.trans (h : log.Climb k x y) (h' : log.Climb k y z) : log.Climb k x z := by
  induction h with
  | refl => exact h'
  | step h₁ h₂ h₃ _ ih => exact .step h₁ h₂ h₃ (ih h')

theorem Climb.mono (h : log.Climb k x y) (hk : k ≤ k') : log.Climb k' x y := by
  induction h with
  | refl => exact .refl
  | step h₁ h₂ h₃ _ ih => exact .step h₁ (Nat.lt_of_lt_of_le h₂ hk) h₃ ih

theorem Join.symm (h : log.Join k x y) : log.Join k y x := have ⟨r, h₁, h₂⟩ := h; ⟨r, h₂, h₁⟩

/-- The first step up. -/
theorem Climb.up (h : log.Climb k x r) (hx : log.timeOf x = e + 1)
    (hl : log.links[e]? = some link) :
    x = r ∨ e < k ∧ log.Climb k link.parent r := by
  cases h with
  | refl => exact .inl rfl
  | step h₁ h₂ h₃ h₄ =>
    obtain rfl := Nat.succ.inj (hx.symm.trans h₁)
    rw [hl] at h₃
    obtain rfl := Option.some.inj h₃
    exact .inr ⟨h₂, h₄⟩

theorem Climb.root (h : log.Climb k x r) (hx : log.timeOf x = 0) : x = r := by
  cases h with
  | refl => rfl
  | step h₁ => omega

theorem links_lt (h : log.links[e]? = some link) : e < log.links.size :=
  (Array.getElem?_eq_some_iff.1 h).1

namespace WF

/-- Times increase on the way up. -/
theorem climb_time (wf : log.WF uf fn arg) (h : log.Climb k x r) :
    x = r ∨ log.timeOf x ≠ 0 ∧ (log.timeOf r = 0 ∨ log.timeOf x < log.timeOf r) := by
  induction h with
  | refl => exact .inl rfl
  | step h₁ h₂ h₃ _ ih =>
    have ⟨l, hl, h⟩ := wf.time_lt _ _ h₁
    rw [h₃] at hl
    obtain rfl := Option.some.inj hl
    grind

/-- What `meet` returns for two different nodes that were equivalent before `k`. -/
theorem meet_spec (wf : log.WF uf fn arg) {last : Nat} (hne : x ≠ y) (h : log.Join k x y)
    (hx : log.timeOf x ≠ 0 → last < log.timeOf x) (hy : log.timeOf y ≠ 0 → last < log.timeOf y) :
    ∃ e b l old, log.meet last x y = some (e, b) ∧ e < k ∧ last ≤ e ∧ log.links[e]? = some l ∧
      log.timeOf old = e + 1 ∧
      log.Climb e (if b then x else y) old ∧ log.Climb e (if b then y else x) l.parent := by
  have ⟨r, hxr, hyr⟩ := h
  have cx := wf.climb_time hxr
  have cy := wf.climb_time hyr
  -- the first step up from the node `z` replaced first
  have up (z : Nat) (hz : log.timeOf z ≠ 0) (hzr : z ≠ r) (h : log.Climb k z r) :
      ∃ e l, log.timeOf z = e + 1 ∧ e < k ∧ log.links[e]? = some l ∧ log.Climb k l.parent r ∧
        (log.timeOf l.parent = 0 ∨ e + 1 < log.timeOf l.parent) := by
    have ⟨l, hl, ht⟩ := wf.time_lt z (log.timeOf z - 1) (by omega)
    have ⟨h₁, h₂⟩ := (h.up (by omega) hl).resolve_left hzr
    exact ⟨_, l, by omega, h₁, hl, h₂, ht⟩
  fun_induction meet log last x y with
  | case1 last x t hlt parent t' ht =>
    have ⟨e, l, h₁, h₂, h₃, _⟩ := up x ht.1 (by grind) hxr
    have he : t - 1 = e := by omega
    exact ⟨e, true, l, x, by rw [he], h₂, by omega, h₃, h₁, .refl, by grind [Climb.refl]⟩
  | case2 last x y t t' ht hlt parent hp ih =>
    have ⟨e, l, h₁, h₂, h₃, h₄, h₅⟩ := up x ht.1 (by grind) hxr
    have hl : l.parent = parent := by grind
    rw [hl] at h₄ h₅
    have ⟨e', b, l', old, g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := ih hp ⟨r, h₄, hyr⟩ (by omega) (by omega)
      h₄ hyr (wf.climb_time h₄) cy
    have step {z} (h : log.Climb e' parent z) : log.Climb e' x z :=
      .step h₁ (by omega) h₃ (hl ▸ h)
    refine ⟨e', b, l', old, g₁, g₂, by omega, g₄, g₅, ?_⟩
    cases b
    · exact ⟨g₆, step g₇⟩
    · exact ⟨step g₆, g₇⟩
  | case3 last x y t t' ht hlt =>
    have ⟨e, l, h₁, h₂, h₃, _⟩ := up x ht.1 (by grind) hxr
    have := (Array.getElem?_eq_some_iff.1 h₃).1
    exact absurd ⟨hx ht.1, by omega⟩ hlt
  | case4 last y t' ht' hlt parent t ht =>
    have ⟨e, l, h₁, h₂, h₃, _⟩ := up y ht' (by grind) hyr
    have he : t' - 1 = e := by omega
    exact ⟨e, false, l, y, by rw [he], h₂, by omega, h₃, h₁, .refl, by grind [Climb.refl]⟩
  | case5 last x y t t' ht ht' hlt parent hp ih =>
    have := wf.time_inj x y
    have ⟨e, l, h₁, h₂, h₃, h₄, h₅⟩ := up y ht' (by grind) hyr
    have hl : l.parent = parent := by grind
    rw [hl] at h₄ h₅
    have ⟨e', b, l', old, g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := ih (Ne.symm hp) ⟨r, hxr, h₄⟩ (by grind)
      (by omega) hxr h₄ cx (wf.climb_time h₄)
    have step {z} (h : log.Climb e' parent z) : log.Climb e' y z :=
      .step h₁ (by omega) h₃ (hl ▸ h)
    refine ⟨e', b, l', old, g₁, g₂, by omega, g₄, g₅, ?_⟩
    cases b
    · exact ⟨step g₆, g₇⟩
    · exact ⟨g₆, step g₇⟩
  | case6 last x y t t' ht ht' hlt =>
    have := wf.time_inj x y
    have ⟨e, l, h₁, h₂, h₃, _⟩ := up y ht' (by grind) hyr
    have := (Array.getElem?_eq_some_iff.1 h₃).1
    exact absurd ⟨hy ht', by omega⟩ hlt
  | case7 last x y t t' ht ht' =>
    exact absurd ((hxr.root (by grind)).trans (hyr.root (by grind)).symm) hne

/-- `path` leads from `x` to `y`, if they were equivalent before `k`. -/
theorem path_spec (wf : log.WF uf fn arg) {rest : Path} (h : log.Join k x y) (hk : k ≤ k')
    (hr : follow (log.sides? k') y rest = some z) :
    follow (log.sides? k') x (log.path k x y rest) = some z := by
  induction k using Nat.strongRecOn generalizing x y rest with
  | _ k ih =>
  rw [path]
  split
  · subst x; exact hr
  · rename_i hne
    have ⟨e, b, l, old, h₁, h₂, _, h₃, h₄, h₅, h₆⟩ :=
      wf.meet_spec (last := 0) hne h (by omega) (by omega)
    have hlt := links_lt h₃
    have hl : log.links[e] = l := by grind
    have sides : log.sides? k' e = some (l.lhs, l.rhs) := by
      simp [Log.sides?, h₃, Nat.lt_of_lt_of_le h₂ hk]
    have ⟨⟨old', g₁, g₂, g₃⟩, _⟩ := wf.link e l h₃
    obtain rfl := wf.time_inj old old' (by omega) (by omega)
    simp only [h₁, h₂, hlt, and_self, dite_true, hl]
    have le : e ≤ k' := by omega
    cases b <;> cases hb : l.rhsReplaced <;> simp only [hb, reduceCtorEq, ite_true, ite_false,
      Bool.false_eq_true] at h₅ h₆ g₂ g₃ ⊢
    · exact ih e h₂ ⟨_, h₆, g₃⟩ le (by simpa [follow, sides] using ih e h₂ ⟨_, g₂, h₅⟩ le hr)
    · exact ih e h₂ ⟨_, h₆, g₃⟩ le (by simpa [follow, sides] using ih e h₂ ⟨_, g₂, h₅⟩ le hr)
    · exact ih e h₂ ⟨_, h₅, g₂⟩ le (by simpa [follow, sides] using ih e h₂ ⟨_, g₃, h₆⟩ le hr)
    · exact ih e h₂ ⟨_, h₅, g₂⟩ le (by simpa [follow, sides] using ih e h₂ ⟨_, g₃, h₆⟩ le hr)

/-- Equivalent nodes have joined. -/
theorem join (wf : log.WF uf fn arg) (h : uf.Equiv x y) : log.Join log.links.size x y :=
  ⟨uf.rep x, wf.climb x, h ▸ wf.climb y⟩

theorem empty : WF (α := α) .empty #[] #[] ⟨#[], #[]⟩ where
  size := rfl
  climb x := by rw [UF.rep_outside (Nat.zero_le x)]; exact .refl
  time_rep := by simp [timeOf]
  time_lt := by simp [timeOf]
  time_inj := by simp [timeOf]
  link := by simp

/-- Changing the union-find without changing the classes, and adding applications. -/
theorem mono {fn' arg' : Array Nat} (wf : log.WF uf fn arg) (hs : uf'.size = uf.size)
    (hr : ∀ x, uf'.rep x = uf.rep x) (app : ∀ f a n, App fn arg f a n → App fn' arg' f a n) :
    log.WF uf' fn' arg' :=
  { wf with
    size := wf.size.trans hs.symm
    climb := fun x => hr x ▸ wf.climb x
    time_rep := fun x => hr x ▸ wf.time_rep x
    link := fun e l h =>
      have ⟨h₁, h₂⟩ := wf.link e l h
      ⟨h₁, fun hl =>
        have ⟨f, a, g, b, hn, hm, h⟩ := h₂ hl
        ⟨f, a, g, b, app _ _ _ hn, app _ _ _ hm, h⟩⟩ }

/-- Adding a node. -/
theorem push {fn' arg' : Array Nat} (wf : log.WF uf fn arg)
    (app : ∀ f a n, App fn arg f a n → App fn' arg' f a n) :
    WF uf.push.1 fn' arg' { log with time := log.time.push 0 } := by
  have time x : timeOf { log with time := log.time.push 0 } x = log.timeOf x := by
    simp only [timeOf, Array.getD_eq_getD_getElem?, Array.getElem?_push]; grind
  have climb {k x r} (h : log.Climb k x r) : Climb { log with time := log.time.push 0 } k x r := by
    induction h with
    | refl => exact .refl
    | step h₁ h₂ h₃ _ ih => exact .step ((time _).trans h₁) h₂ h₃ ih
  constructor
  case size => simp [wf.size, UF.push_size]
  case climb => intro x; rw [UF.rep_push]; exact climb (wf.climb x)
  case time_rep => intro x; rw [time, UF.rep_push]; exact wf.time_rep x
  case time_lt => simpa only [time] using wf.time_lt
  case time_inj => simpa only [time] using wf.time_inj
  case link =>
    intro e l h
    have ⟨⟨old, h₁, h₂, h₃⟩, h₄⟩ := wf.link e l h
    refine ⟨⟨old, (time old).trans h₁, climb h₂, climb h₃⟩, fun hl => ?_⟩
    have ⟨f, a, g, b, hn, hm, ⟨r, j₁, j₂⟩, r', j₃, j₄⟩ := h₄ hl
    exact ⟨f, a, g, b, app _ _ _ hn, app _ _ _ hm, ⟨r, climb j₁, climb j₂⟩, r', climb j₃, climb j₄⟩

/-- Adding a link, when the representative `old` is replaced by `new`. -/
theorem subst (wf : log.WF uf fn arg) (hs : uf.IsSubst uf' old new)
    (hold : uf.rep (if link.rhsReplaced then link.rhs else link.lhs) = old)
    (hnew : uf.rep (if link.rhsReplaced then link.lhs else link.rhs) = new) (hp : link.parent = new)
    (hc : link.label = none → Congruent uf.Equiv fn arg link.lhs link.rhs) :
    (log.push old link).WF uf' fn arg := by
  have lt : old < log.time.size := wf.size ▸ hs.old_lt
  have time x : (log.push old link).timeOf x =
      if x = old then log.links.size + 1 else log.timeOf x := by
    simp only [timeOf, Log.push, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds]
    grind
  have links (e : Nat) (l : Link α) (h : log.links[e]? = some l) :
      (log.push old link).links[e]? = some l := by
    have := links_lt h
    simp only [Log.push, Array.getElem?_push]; grind
  have time_old : log.timeOf old = 0 := hs.rep_old ▸ wf.time_rep old
  have time_new : log.timeOf new = 0 := hs.rep_new ▸ wf.time_rep new
  have climb {k x r} (h : log.Climb k x r) : (log.push old link).Climb k x r := by
    induction h with
    | refl => exact .refl
    | step h₁ h₂ h₃ _ ih =>
      exact .step (by rw [time, ite_eq_right (by grind)]; exact h₁) h₂ (links _ _ h₃) ih
  have join {k x y} (h : log.Join k x y) : (log.push old link).Join k x y :=
    have ⟨r, h₁, h₂⟩ := h; ⟨r, climb h₁, climb h₂⟩
  have size : (log.push old link).links.size = log.links.size + 1 := by simp [Log.push]
  have last : (log.push old link).links[log.links.size]? = some link := by simp [Log.push]
  have ne := hs.ne
  constructor
  case size => simp [Log.push, wf.size, hs.size_eq]
  case climb =>
    intro x
    have h := (climb (wf.climb x)).mono (Nat.le_succ _)
    rw [hs.rep_eq, size]
    split
    · rename_i hx
      exact (hx ▸ h).trans (.step (by simp [time]) (Nat.lt_succ_self _) last (hp ▸ .refl))
    · exact h
  case time_rep =>
    intro x
    have := wf.time_rep x
    rw [hs.rep_eq, time]
    grind
  case time_lt =>
    intro x e h
    rw [time] at h
    split at h
    · obtain rfl := Nat.succ.inj h
      exact ⟨link, last, .inl (by rw [time, hp]; grind)⟩
    · have ⟨l, hl, h'⟩ := wf.time_lt x e h
      have := links_lt hl
      exact ⟨l, links _ _ hl, by rw [time]; grind⟩
  case time_inj =>
    intro x y h h'
    have lt z : log.timeOf z ≤ log.links.size := by
      rcases Nat.eq_zero_or_pos (log.timeOf z) with h | h
      · omega
      · have ⟨l, hl, _⟩ := wf.time_lt z (log.timeOf z - 1) (by omega)
        have := links_lt hl
        omega
    have := lt x
    have := lt y
    have := wf.time_inj x y
    simp only [time] at h h'
    grind
  case link =>
    intro e l h
    rcases Nat.lt_trichotomy e log.links.size with he | rfl | he
    · have h : log.links[e]? = some l := by
        simp only [Log.push, Array.getElem?_push] at h; grind
      have ⟨⟨o, h₁, h₂, h₃⟩, h₄⟩ := wf.link e l h
      refine ⟨⟨o, by rw [time]; grind, climb h₂, climb h₃⟩, fun hl => ?_⟩
      have ⟨f, a, g, b, hn, hm, j₁, j₂⟩ := h₄ hl
      exact ⟨f, a, g, b, hn, hm, join j₁, join j₂⟩
    · rw [last] at h
      obtain rfl := Option.some.inj h
      refine ⟨⟨old, by simp [time], ?_, ?_⟩, fun hl => ?_⟩
      · have := climb (wf.climb (if link.rhsReplaced then link.rhs else link.lhs))
        rwa [hold] at this
      · have := climb (wf.climb (if link.rhsReplaced then link.lhs else link.rhs))
        rwa [hnew, ← hp] at this
      · have ⟨f, a, g, b, hn, hm, j₁, j₂⟩ := hc hl
        exact ⟨f, a, g, b, hn, hm, join (wf.join j₁), join (wf.join j₂)⟩
    · have := links_lt h
      omega

end WF

/-! ### The checker accepts the explanations -/

theorem sides?_lt {id : Nat} {p : Nat × Nat} (h : log.sides? k id = some p) :
    id < k ∧ id < log.links.size := by
  simp only [sides?] at h
  split at h
  · have ⟨_, h, _⟩ := Option.map_eq_some_iff.1 h
    exact ⟨by assumption, links_lt h⟩
  · simp at h

theorem follow_lt {p : Path} (h : follow (log.sides? k) x p = some y) :
    ∀ e ∈ p.map (·.1), e < k ∧ e < log.links.size := by
  fun_induction follow (log.sides? k) x p with
  | case1 => simp
  | case2 id back path l r he ih =>
    intro e hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact sides?_lt he
    · exact ih h e hm
  | case3 => simp at h
  | case4 => simp at h

/-- `sides` has the two nodes of links of `log`. -/
def Sides (log : Log α) (sides : Std.TreeMap Nat (Nat × Nat)) : Prop :=
  ∀ (e : Nat) p, sides[e]? = some p → ∃ l, log.links[e]? = some l ∧ p = (l.lhs, l.rhs)

theorem Sides.follow {sides : Std.TreeMap Nat (Nat × Nat)} (hs : log.Sides sides) {p : Path}
    (h : follow (log.sides? k) x p = some y) (hp : ∀ e ∈ p.map (·.1), e ∈ sides) :
    follow (sides[·]?) x p = some y := by
  fun_induction LeanCongruenceClosure.follow (log.sides? k) x p with
  | case1 => exact h
  | case2 id back path l r he ih =>
    have mem := hp id (by simp)
    have hid : sides[id]? = some sides[id] := Std.TreeMap.getElem?_eq_some_getElem mem
    have ⟨link, hl, h'⟩ := hs id _ hid
    have : sides[id]? = some (l, r) := by
      simp only [sides?, hl] at he
      grind
    simp only [LeanCongruenceClosure.follow, this, ite_true]
    exact ih h fun e he => hp e (by simp only [List.map_cons, List.mem_cons]; exact .inr he)
  | case3 => simp at h
  | case4 => simp at h

variable {app : Nat → Option (Nat × Nat)} {merged : α → Nat → Nat → Bool}

theorem collect_spec (wf : log.WF uf fn arg)
    (happ : ∀ f a n, App fn arg f a n → app n = some (f, a))
    (hm : ∀ (e : Nat) l n, log.links[e]? = some l → l.label = some n → merged n l.lhs l.rhs = true)
    (todo : Std.TreeSet Nat) (steps : List (Step α)) (h : ∀ e ∈ todo, e < k ∧ e < log.links.size) :
    ∃ new sides, log.collect fn arg k todo steps = new ++ steps ∧
      new.foldlM (checkStep app merged) ∅ = some sides ∧ log.Sides sides ∧
      ∀ e ∈ todo, e ∈ sides := by
  fun_induction collect log fn arg k todo steps with
  | case1 k todo steps hmax =>
    refine ⟨[], ∅, rfl, rfl, by simp [Sides], fun e he => ?_⟩
    exact absurd he (Std.TreeSet.not_mem_of_isEmpty (Std.TreeSet.max?_eq_none_iff.1 hmax))
  | case2 k todo steps e hmax he s todo₁ todo₂ ih =>
    have ⟨mem, max⟩ := Std.TreeSet.max?_eq_some_iff_mem_and_forall.1 hmax
    have hl : log.links[e]? = some log.links[e] := Array.getElem?_eq_getElem he.2
    have erase {i} : i ∈ todo₁ ↔ i ∈ todo ∧ i ≠ e := by
      simp only [todo₁, Std.TreeSet.mem_erase, ne_eq, Nat.compare_eq_eq]; grind
    have lt {i} (hi : i ∈ todo₁) : i < e ∧ i < log.links.size := by
      have ⟨hi, hne⟩ := erase.1 hi
      have := max i hi
      rw [Nat.isLE_compare] at this
      exact ⟨by omega, (h i hi).2⟩
    -- what the step `e` needs, and why the checker accepts it
    have need : (∀ i ∈ todo₂, i < e ∧ i < log.links.size) ∧ (∀ i ∈ todo₁, i ∈ todo₂) ∧
        ∀ sides, log.Sides sides → (∀ i ∈ todo₂, i ∈ sides) →
          checkStep app merged sides s = some (sides.insert s.id (s.lhs, s.rhs)) := by
      cases hn : log.links[e].label with
      | some n =>
        have hr : s.reason = .merge n := by simp [s, step, hn]
        have ht : todo₂ = todo₁ := by simp only [todo₂, hr]
        rw [ht]
        refine ⟨fun _ => lt, fun _ => id, fun sides _ _ => ?_⟩
        simp only [checkStep, hr]
        simp only [s, step, hm e _ n hl hn, ite_true]
      | none =>
        have ⟨f, a, g, b, h₁, h₂, j₁, j₂⟩ := (wf.link e _ hl).2 hn
        have hp := wf.path_spec (z := g) (rest := []) j₁ (Nat.le_refl e) rfl
        have hq := wf.path_spec (z := b) (rest := []) j₂ (Nat.le_refl e) rfl
        have hr : s.reason = .congr (log.path e f g []) (log.path e a b []) := by
          simp only [s, step, hn]
          simp [Array.getD_eq_getD_getElem?, h₁.1, h₁.2.1, h₂.1, h₂.2.1]
        have ht {i} : i ∈ todo₂ ↔ i ∈ todo₁ ∨ i ∈ (log.path e f g []).map (·.1) ∨
            i ∈ (log.path e a b []).map (·.1) := by
          simp only [todo₂, hr, Std.TreeSet.mem_insertMany_list, List.contains_iff_mem, or_assoc]
        refine ⟨fun i hi => ?_, fun _ hi => ht.2 (.inl hi), fun sides hs hi => ?_⟩
        · rcases ht.1 hi with hi | hi | hi
          · exact lt hi
          · exact follow_lt hp i hi
          · exact follow_lt hq i hi
        · have hp := hs.follow hp fun i h => hi i (ht.2 (.inr (.inl h)))
          have hq := hs.follow hq fun i h => hi i (ht.2 (.inr (.inr h)))
          have h₁ := happ _ _ _ h₁
          have h₂ := happ _ _ _ h₂
          simp only [checkStep, hr]
          simp only [s, step, h₁, h₂, hp, hq, beq_self_eq_true, Bool.and_self, ite_true]
    have ⟨lt₂, sub, check⟩ := need
    have ⟨new, sides, h₁, h₂, h₃, h₄⟩ := ih lt₂
    refine ⟨new ++ [s], sides.insert s.id (s.lhs, s.rhs), by simp [h₁], ?_, fun i p hi => ?_,
      fun i hi => ?_⟩
    · simp [List.foldlM_append, h₂, check sides h₃ h₄]
    · rw [Std.TreeMap.getElem?_insert] at hi
      split at hi
      · rename_i hie
        cases hi
        exact ⟨_, Nat.compare_eq_eq.1 hie ▸ hl, rfl⟩
      · exact h₃ i p hi
    · rw [Std.TreeMap.mem_insert]
      by_cases hie : i = e
      · exact .inl (Nat.compare_eq_eq.2 hie.symm)
      · exact .inr (h₄ i (sub i (erase.2 ⟨hi, hie⟩)))
  | case3 k todo steps e hmax he =>
    exact absurd (h e (Std.TreeSet.max?_eq_some_iff_mem_and_forall.1 hmax).1) he

/-- The checker accepts the explanation of two equivalent nodes. -/
theorem check_explain (wf : log.WF uf fn arg)
    (happ : ∀ f a n, App fn arg f a n → app n = some (f, a))
    (hm : ∀ (e : Nat) l n, log.links[e]? = some l → l.label = some n → merged n l.lhs l.rhs = true)
    (h : uf.Equiv x y) : (log.explain fn arg x y).check app merged x y = true := by
  have hp := wf.path_spec (z := y) (rest := []) (wf.join h) (Nat.le_refl _) rfl
  have mem {i} : i ∈ (.ofList ((log.path log.links.size x y []).map (·.1)) : Std.TreeSet Nat) ↔
      i ∈ (log.path log.links.size x y []).map (·.1) := by
    rw [Std.TreeSet.mem_ofList, List.contains_iff_mem]
  have spec := collect_spec wf happ hm (.ofList ((log.path log.links.size x y []).map (·.1))) []
    fun i hi => follow_lt hp i (mem.1 hi)
  have ⟨steps, sides, h₁, h₂, h₃, h₄⟩ := spec
  have hp := h₃.follow hp fun i hi => h₄ i (mem.2 hi)
  simp [explain, Explanation.check, h₁, h₂, hp]

/-! ### Later merges don't change the explanations -/

/-- `log'` is `log` with more links, and maybe more nodes. -/
structure Le (log log' : Log α) : Prop where
  link : ∀ (e : Nat) l, log.links[e]? = some l → log'.links[e]? = some l
  time : ∀ x, log.timeOf x ≠ 0 → log'.timeOf x = log.timeOf x
  /-- Representatives are replaced later. -/
  time_zero : ∀ x, log.timeOf x = 0 → log'.timeOf x = 0 ∨ log.links.size < log'.timeOf x

theorem Le.refl : log.Le log := ⟨fun _ _ => id, fun _ _ => rfl, fun _ => .inl⟩

theorem Le.size_le {log' : Log α} (h : log.Le log') : log.links.size ≤ log'.links.size := by
  apply Nat.le_of_not_lt
  intro hlt
  have := links_lt (h.link _ _ (Array.getElem?_eq_getElem hlt))
  omega

theorem Le.trans {log' log'' : Log α} (h : log.Le log') (h' : log'.Le log'') : log.Le log'' where
  link e l hl := h'.link e l (h.link e l hl)
  time x hx := by rw [h'.time x (by rwa [h.time x hx]), h.time x hx]
  time_zero x hx := by
    have := h.size_le
    rcases h.time_zero x hx with h₁ | h₁
    · rcases h'.time_zero x h₁ with h₂ | h₂
      · exact .inl h₂
      · exact .inr (by omega)
    · exact .inr (by rw [h'.time x (by omega)]; exact h₁)

theorem Le.push_node : log.Le { log with time := log.time.push 0 } := by
  have time x : timeOf { log with time := log.time.push 0 } x = log.timeOf x := by
    simp only [timeOf, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    grind
  exact ⟨fun _ _ => id, fun x _ => time x, fun x h => .inl ((time x).trans h)⟩

theorem Le.push_link (h : log.timeOf old = 0) : log.Le (log.push old link) where
  link e l hl := by
    have := links_lt hl
    simp only [push, Array.getElem?_push]
    grind
  time x hx := by
    simp only [timeOf, push, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds] at *
    grind
  time_zero x hx := by
    simp only [timeOf, push, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
      Array.getElem?_setIfInBounds] at *
    grind

namespace WF

variable {log' : Log α}

theorem meet_eq (wf : log.WF uf fn arg) (le : log.Le log') {last : Nat} (hne : x ≠ y)
    (h : log.Join k x y) : log'.meet last x y = log.meet last x y := by
  -- the first step up from a replaced node
  have up (z : Nat) (hz : log.timeOf z ≠ 0) : ∃ l, log.links[log.timeOf z - 1]? = some l ∧
      log'.links[log.timeOf z - 1]? = some l ∧
      ∀ r, log.Climb k z r → z = r ∨ log.Climb k l.parent r := by
    have ⟨l, hl, _⟩ := wf.time_lt z (log.timeOf z - 1) (by omega)
    exact ⟨l, hl, le.link _ _ hl, fun r h => (h.up (by omega) hl).imp_right (·.2)⟩
  have time := le.time
  have zero := le.time_zero
  have size := le.size_le
  fun_induction meet log last x y with
  | case1 last x t hlt parent t' ht =>
    have ⟨l, hl, hl', _⟩ := up x ht.1
    have := time x ht.1
    have := zero parent
    have := time parent
    rw [meet]
    grind
  | case2 last x y t t' ht hlt parent hp ih =>
    have ⟨l, hl, hl', hup⟩ := up x ht.1
    have ⟨r, hx, hy⟩ := h
    have cy := wf.climb_time hy
    have := time x ht.1
    have := zero y
    have := time y
    have hl : l.parent = parent := by grind
    have ih := ih hp ⟨r, hl ▸ (hup r hx).resolve_left (by grind), hy⟩
    rw [meet]
    grind
  | case3 last x y t t' ht hlt =>
    have ⟨l, hl, hl', _⟩ := up x ht.1
    have := links_lt hl
    have := time x ht.1
    have := zero y
    have := time y
    rw [meet]
    grind
  | case4 last y t' ht' hlt parent t ht =>
    have ⟨l, hl, hl', _⟩ := up y ht'
    have := time y ht'
    have := zero parent
    have := time parent
    rw [meet]
    grind
  | case5 last x y t t' ht ht' hlt parent hp ih =>
    have ⟨l, hl, hl', hup⟩ := up y ht'
    have ⟨r, hx, hy⟩ := h
    have cx := wf.climb_time hx
    have := wf.time_inj x y
    have := time y ht'
    have := zero x
    have := time x
    have hl : l.parent = parent := by grind
    have ih := ih (Ne.symm hp) ⟨r, hx, hl ▸ (hup r hy).resolve_left (by grind)⟩
    rw [meet]
    grind
  | case6 last x y t t' ht ht' hlt =>
    have ⟨l, hl, hl', _⟩ := up y ht'
    have := links_lt hl
    have := time y ht'
    have := zero x
    have := time x
    rw [meet]
    grind
  | case7 last x y t t' ht ht' =>
    have ⟨r, hx, hy⟩ := h
    exact absurd ((hx.root (by grind)).trans (hy.root (by grind)).symm) hne

theorem path_eq (wf : log.WF uf fn arg) (le : log.Le log') {rest : Path} (h : log.Join k x y)
    (hk : k ≤ k') : log'.path k' x y rest = log.path k x y rest := by
  induction k using Nat.strongRecOn generalizing x y k' rest with
  | _ k ih =>
  rw [path, path]
  split
  · rfl
  · rename_i hne
    have ⟨e, b, l, old, h₁, h₂, _, h₃, h₄, h₅, h₆⟩ :=
      wf.meet_spec (last := 0) hne h (by omega) (by omega)
    have hlt := links_lt h₃
    have hlt' := links_lt (le.link _ _ h₃)
    have hl : log.links[e] = l := by grind
    have hl' : log'.links[e] = l := by have := le.link _ _ h₃; grind
    have hk' : e < k' := by omega
    have ⟨⟨old', g₁, g₂, g₃⟩, _⟩ := wf.link e l h₃
    obtain rfl := wf.time_inj old old' (by omega) (by omega)
    simp only [wf.meet_eq le hne h, h₁, h₂, hk', hlt, hlt', and_self, dite_true, hl, hl']
    have eq {x y rest} (h : log.Join e x y) : log'.path e x y rest = log.path e x y rest :=
      ih e h₂ h (Nat.le_refl e)
    cases b <;> cases hb : l.rhsReplaced <;> simp only [hb, reduceCtorEq, ite_true, ite_false,
      Bool.false_eq_true] at h₅ h₆ g₂ g₃ ⊢
    · rw [eq ⟨_, h₆, g₃⟩, eq ⟨_, g₂, h₅⟩]
    · rw [eq ⟨_, h₆, g₃⟩, eq ⟨_, g₂, h₅⟩]
    · rw [eq ⟨_, h₅, g₂⟩, eq ⟨_, g₃, h₆⟩]
    · rw [eq ⟨_, h₅, g₂⟩, eq ⟨_, g₃, h₆⟩]

theorem step_eq {fn' arg' : Array Nat} (wf : log.WF uf fn arg) (le : log.Le log')
    (happ : ∀ f a n, App fn arg f a n → App fn' arg' f a n) (hl : log.links[e]? = some link) :
    log'.step fn' arg' e link = log.step fn arg e link := by
  cases hn : link.label with
  | some => simp [step, hn]
  | none =>
    have ⟨f, a, g, b, h₁, h₂, j₁, j₂⟩ := (wf.link e _ hl).2 hn
    have h₁' := happ _ _ _ h₁
    have h₂' := happ _ _ _ h₂
    simp [step, hn, Array.getD_eq_getD_getElem?, h₁.1, h₁.2.1, h₂.1, h₂.2.1, h₁'.1, h₁'.2.1,
      h₂'.1, h₂'.2.1, wf.path_eq le j₁ (Nat.le_refl e), wf.path_eq le j₂ (Nat.le_refl e)]
/-- A congruence uses only earlier links. -/
theorem step_lt {p q : Path} (wf : log.WF uf fn arg) (hl : log.links[e]? = some link)
    (h : (log.step fn arg e link).reason = .congr p q) :
    ∀ i, i ∈ p.map (·.1) ∨ i ∈ q.map (·.1) → i < e ∧ i < log.links.size := by
  cases hn : link.label with
  | some => simp [step, hn] at h
  | none =>
    have ⟨f, a, g, b, h₁, h₂, j₁, j₂⟩ := (wf.link e _ hl).2 hn
    simp only [step, hn, Array.getD_eq_getD_getElem?, h₁.1, h₁.2.1, h₂.1, h₂.2.1,
      Option.getD_some, Reason.congr.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro i hi
    rcases hi with hi | hi
    · exact follow_lt (wf.path_spec (z := g) j₁ (Nat.le_refl e) rfl) i hi
    · exact follow_lt (wf.path_spec (z := b) j₂ (Nat.le_refl e) rfl) i hi

theorem collect_eq {fn' arg' : Array Nat} {todo : Std.TreeSet Nat} {steps : List (Step α)}
    (wf : log.WF uf fn arg) (le : log.Le log')
    (happ : ∀ f a n, App fn arg f a n → App fn' arg' f a n)
    (h : ∀ e ∈ todo, e < k ∧ e < log.links.size) (hk : k ≤ k') :
    log'.collect fn' arg' k' todo steps = log.collect fn arg k todo steps := by
  fun_induction collect log fn arg k todo steps generalizing k' with
  | case1 k todo steps hmax => rw [collect]; simp only [hmax]
  | case2 k todo steps e hmax he s todo₁ todo₂ ih =>
    have ⟨mem, max⟩ := Std.TreeSet.max?_eq_some_iff_mem_and_forall.1 hmax
    have hl : log.links[e]? = some log.links[e] := Array.getElem?_eq_getElem he.2
    have hlt := links_lt (le.link _ _ hl)
    have hl' : log'.links[e] = log.links[e] := by have := le.link _ _ hl; grind
    have lt {i} (hi : i ∈ todo₁) : i < e ∧ i < log.links.size := by
      simp only [todo₁, Std.TreeSet.mem_erase, ne_eq, Nat.compare_eq_eq] at hi
      have := max i hi.2
      rw [Nat.isLE_compare] at this
      exact ⟨by omega, (h i hi.2).2⟩
    have lt₂ : ∀ i ∈ todo₂, i < e ∧ i < log.links.size := by
      intro i hi
      cases hr : s.reason with
      | merge => simp only [todo₂, hr] at hi; exact lt hi
      | congr p q =>
        simp only [todo₂, hr, Std.TreeSet.mem_insertMany_list, List.contains_iff_mem,
          or_assoc] at hi
        exact hi.elim lt (wf.step_lt hl hr i)
    rw [collect]
    have : e < k' := by omega
    simp only [hmax, this, hlt, and_self, dite_true, hl', wf.step_eq le happ hl]
    exact ih lt₂ (Nat.le_refl e)
  | case3 k todo steps e hmax he =>
    exact absurd (h e (Std.TreeSet.max?_eq_some_iff_mem_and_forall.1 hmax).1) he

/-- Later merges and nodes don't change the explanation of nodes that were already equivalent. -/
theorem explain_eq {fn' arg' : Array Nat} (wf : log.WF uf fn arg) (le : log.Le log')
    (happ : ∀ f a n, App fn arg f a n → App fn' arg' f a n) (h : uf.Equiv x y) :
    log'.explain fn' arg' x y = log.explain fn arg x y := by
  have hp := wf.path_spec (z := y) (rest := []) (wf.join h) (Nat.le_refl _) rfl
  simp only [explain, wf.path_eq le (wf.join h) le.size_le]
  rw [wf.collect_eq le happ (fun i hi => ?_) le.size_le]
  rw [Std.TreeSet.mem_ofList, List.contains_iff_mem] at hi
  exact follow_lt hp i hi

end WF

end Log

end LeanCongruenceClosure
