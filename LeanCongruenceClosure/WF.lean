import LeanUnionFind
import Std.Data.HashMap

/-! # The congruence closure invariant

`WF` ("well-formed") is stated on plain data. For each change that `Basic.lean` makes to the data,
a lemma proves that `WF` still holds. -/

namespace LeanCongruenceClosure

open LeanUnionFind

/-- Node `n` is the application of `f` to `a`. A constant is its own function. -/
def App (fn arg : Array Nat) (f a n : Nat) : Prop :=
  fn[n]? = some f ∧ arg[n]? = some a ∧ f ≠ n

/-- What follows from `R` by equivalence and by congruence, where `App f a n` means that `n` is the
application of `f` to `a`. -/
inductive Closure (App : Nat → Nat → Nat → Prop) (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | rel {x y} : R x y → Closure App R x y
  | refl {x} : Closure App R x x
  | symm {x y} : Closure App R x y → Closure App R y x
  | trans {x y z} : Closure App R x y → Closure App R y z → Closure App R x z
  | congr {f a n g b m} : App f a n → App g b m →
      Closure App R f g → Closure App R a b → Closure App R n m

/-- Encodes two numbers as one. Different pairs have different keys. -/
@[inline] def key (f a : Nat) : Nat :=
  if f < a then a * a + f else f * f + f + a

/-- Different pairs have different keys: `key f a` is between `m * m` and `(m + 1) * (m + 1) - 1`,
where `m` is the maximum of `f` and `a`, so it determines `m`. -/
theorem key_inj {f a g b : Nat} : key f a = key g b ↔ f = g ∧ a = b := by
  have bounds (f a : Nat) : max f a * max f a ≤ key f a ∧
      key f a < (max f a + 1) * (max f a + 1) := by
    unfold key
    split
    · rw [Nat.max_eq_right (by omega)]; simp only [Nat.add_mul, Nat.mul_add]; omega
    · rw [Nat.max_eq_left (by omega)]; simp only [Nat.add_mul, Nat.mul_add]; omega
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h₁ := bounds f a
  have h₂ := bounds g b
  have : max f a = max g b := by
    have := Nat.mul_self_lt_mul_self_iff.1 (Nat.lt_of_le_of_lt h₁.1 (h ▸ h₂.2))
    have := Nat.mul_self_lt_mul_self_iff.1 (Nat.lt_of_le_of_lt h₂.1 (h ▸ h₁.2))
    omega
  clear h₁ h₂ bounds
  unfold key at h
  split at h <;> split at h
  · obtain rfl : a = b := by omega
    omega
  · obtain rfl : a = g := by omega
    omega
  · obtain rfl : f = b := by omega
    omega
  · obtain rfl : f = g := by omega
    omega

/-- What is needed to find congruent applications. -/
structure Index where
  /-- Whether to skip the application, because another one has the same key.
  Example: once `a = b`, one of `f a` and `f b` is redundant (the one not containing the
  representative). -/
  redundant : Array Bool
  /-- For each representative, the applications that use its class, as function or argument.
  Example: `f a` is in `uses[f]` and `uses[a]`. Their keys change when the class is merged. -/
  uses : Array (List Nat)
  /-- Maps `key f a` to the application of `f` to `a`, where `f` and `a` are representatives.
  Example: once `a = b`, with `a` the representative, looking up `f b` finds `f a`. -/
  table : Std.HashMap Nat Nat

/-- `x` and `y` are equal once the pairs in `pending` are merged. -/
def Linked (uf : UF) (pending : List (Nat × Nat)) (x y : Nat) : Prop :=
  ∀ E : Nat → Nat → Prop, Equivalence E → (∀ x y, uf.Equiv x y → E x y) →
    (∀ i j, (i, j) ∈ pending → E i j) → E x y

/-- The invariant while computing the closure of `R`. The pairs in `pending` are still to merge, and
the applications in `todo`, which use the class of `new`, are still to recheck. -/
structure WF (uf : UF) (fn arg : Array Nat) (index : Index) (R : Nat → Nat → Prop)
    (pending : List (Nat × Nat)) (new : Nat) (todo : List Nat) : Prop where
  fn_size : fn.size = uf.size
  arg_size : arg.size = uf.size
  redundant_size : index.redundant.size = uf.size
  uses_size : index.uses.size = uf.size
  /-- Nodes are older than the applications that use them. -/
  child_lt : ∀ f a n, App fn arg f a n → f < n ∧ a < n
  pending_lt : ∀ i j, (i, j) ∈ pending → i < uf.size ∧ j < uf.size
  todo_app : ∀ n ∈ todo, ∃ f a, App fn arg f a n
  uses_app : ∀ r n : Nat, n ∈ index.uses[r]! → ∃ f a, App fn arg f a n
  mem_uses : ∀ f a n : Nat, App fn arg f a n → index.redundant[n]! = false → ∀ c, c = f ∨ c = a →
    n ∈ index.uses[uf.rep c]! ∨ n ∈ todo ∧ uf.rep c = new
  /-- An application that isn't redundant is its own entry. -/
  mem_table : ∀ f a n : Nat, App fn arg f a n → index.redundant[n]! = false → n ∉ todo →
    index.table[key (uf.rep f) (uf.rep a)]? = some n
  /-- The entry of a key is an application with this key. -/
  table_app : ∀ f a n : Nat, index.table[key (uf.rep f) (uf.rep a)]? = some n →
    index.redundant[n]! = false ∧ ∃ g b, App fn arg g b n ∧ uf.Equiv g f ∧ uf.Equiv b a
  /-- Every application is linked to one with the same key that isn't redundant. -/
  linked : ∀ f a n, App fn arg f a n → ∃ g b m, App fn arg g b m ∧ index.redundant[m]! = false ∧
    uf.Equiv g f ∧ uf.Equiv b a ∧ Linked uf pending n m
  /-- Nothing is forgotten. -/
  complete : ∀ x y, R x y → Linked uf pending x y
  /-- Only consequences of `R` are merged. -/
  sound : ∀ x y, uf.Equiv x y ∨ (x, y) ∈ pending → Closure (App fn arg) R x y

variable {uf uf' : UF} {fn arg : Array Nat} {index : Index} {R : Nat → Nat → Prop}
  {pending : List (Nat × Nat)} {new n m f a g b x y i j : Nat} {todo : List Nat}

theorem App.lt (h : App fn arg f a n) : n < fn.size := by
  have := h.1; grind

theorem Linked.mono {pending' : List (Nat × Nat)} (h : Linked uf pending x y)
    (equiv : ∀ x y, uf.Equiv x y → Linked uf' pending' x y)
    (pairs : ∀ i j, (i, j) ∈ pending → Linked uf' pending' i j) : Linked uf' pending' x y :=
  fun E hE h₁ h₂ => h E hE (fun x y h => equiv x y h E hE h₁ h₂) fun i j h => pairs i j h E hE h₁ h₂

theorem Linked.of_equiv (h : uf.Equiv x y) : Linked uf pending x y := fun _ _ h₁ _ => h₁ _ _ h

theorem Linked.of_mem (h : (x, y) ∈ pending) : Linked uf pending x y := fun _ _ _ h₂ => h₂ _ _ h

theorem Linked.trans {z : Nat} (h : Linked uf pending x y) (h' : Linked uf pending y z) :
    Linked uf pending x z := fun E hE h₁ h₂ => hE.trans (h E hE h₁ h₂) (h' E hE h₁ h₂)

/-- With nothing pending, linked nodes are in the same class. -/
theorem Linked.equiv (h : Linked uf [] x y) : uf.Equiv x y :=
  h _ uf.equiv_equivalence (fun _ _ h => h) (by simp)

namespace WF

/-- The representative of the function or argument of an application is a node. -/
theorem rep_lt (wf : WF uf fn arg index R pending new todo) (h : App fn arg f a n)
    (hc : x = f ∨ x = a) : uf.rep x < uf.size := by
  have := wf.child_lt f a n h
  have := h.lt
  have := wf.fn_size
  exact UF.rep_lt (by grind)

/-- With nothing left to do, the classes are closed under congruence (i.e. congruent applications
are in the same class). -/
theorem equiv_congr (wf : WF uf fn arg index R [] new []) (hn : App fn arg f a n)
    (hm : App fn arg g b m) (hf : uf.Equiv f g) (ha : uf.Equiv a b) : uf.Equiv n m := by
  have ⟨f₁, a₁, n₁, app₁, red₁, eqf₁, eqa₁, l₁⟩ := wf.linked f a n hn
  have ⟨g₁, b₁, m₁, app₂, red₂, eqf₂, eqa₂, l₂⟩ := wf.linked g b m hm
  have e₁ := wf.mem_table _ _ _ app₁ red₁ (by simp)
  have e₂ := wf.mem_table _ _ _ app₂ red₂ (by simp)
  have := l₁.equiv
  have := l₂.equiv
  simp only [UF.Equiv] at *
  grind

/-- With nothing left to do, the classes are the closure of `R`. -/
theorem equiv_iff (wf : WF uf fn arg index R [] new []) :
    uf.Equiv x y ↔ Closure (App fn arg) R x y := by
  refine ⟨fun h => wf.sound x y (.inl h), fun h => ?_⟩
  induction h with
  | rel h => exact (wf.complete _ _ h).equiv
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr h₁ h₂ _ _ ih₁ ih₂ => exact wf.equiv_congr h₁ h₂ ih₁ ih₂

/-- Starts to merge the pairs in `pending`. -/
theorem start (wf : WF uf fn arg index R [] 0 [])
    (h : ∀ i j, (i, j) ∈ pending → i < uf.size ∧ j < uf.size) :
    WF uf fn arg index (fun x y => uf.Equiv x y ∨ (x, y) ∈ pending) pending 0 [] :=
  { wf with
    pending_lt := h
    todo_app := by simp
    linked := fun f a n h =>
      have ⟨g, b, m, h₁, h₂, h₃, h₄, h₅⟩ := wf.linked f a n h
      ⟨g, b, m, h₁, h₂, h₃, h₄, .of_equiv h₅.equiv⟩
    complete := fun _ _ h => h.elim .of_equiv .of_mem
    sound := fun _ _ h => .rel h }

/-- Changing the union-find without changing the classes. -/
theorem of_rep (wf : WF uf fn arg index R pending new todo) (hs : uf'.size = uf.size)
    (hr : ∀ x, uf'.rep x = uf.rep x) : WF uf' fn arg index R pending new todo := by
  have he x y : uf'.Equiv x y ↔ uf.Equiv x y := by simp [UF.Equiv, hr]
  have hl x y : Linked uf' pending x y ↔ Linked uf pending x y := by simp only [Linked, he]
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := wf
  constructor <;> simpa only [hs, hr, he, hl]

/-- The first pair is already in one class. -/
theorem skip_pair (wf : WF uf fn arg index R ((i, j) :: pending) new todo) (h : uf.Equiv i j) :
    WF uf fn arg index R pending new todo := by
  have hl x y (hl : Linked uf ((i, j) :: pending) x y) : Linked uf pending x y :=
    hl.mono (fun _ _ => .of_equiv) fun x y h' => by
      rcases List.mem_cons.1 h' with h' | h'
      · cases h'; exact .of_equiv h
      · exact .of_mem h'
  exact { wf with
    pending_lt := fun i j h => wf.pending_lt i j (.tail _ h)
    linked := fun f a n h =>
      have ⟨g, b, m, h₁, h₂, h₃, h₄, h₅⟩ := wf.linked f a n h
      ⟨g, b, m, h₁, h₂, h₃, h₄, hl _ _ h₅⟩
    complete := fun _ _ h => hl _ _ (wf.complete _ _ h)
    sound := fun x y h => wf.sound x y (h.imp_right (.tail _)) }

/-- The classes of the first pair are merged. What uses the old one is to recheck. -/
theorem subst (wf : WF uf fn arg index R ((i, j) :: pending) x []) {old : Nat}
    (h : uf.IsSubst uf' old new)
    (hij : (old, new) = (uf.rep i, uf.rep j) ∨ (old, new) = (uf.rep j, uf.rep i))
    (hold : old < index.uses.size) :
    WF uf' fn arg { index with uses := index.uses.set! old [] } R pending new index.uses[old] := by
  rw [← getElem!_pos index.uses old hold]
  have ⟨hs, _, _, _, hne, _, _, hr⟩ := h
  have he x y (h : uf.Equiv x y) : uf'.Equiv x y := by simp_all [UF.Equiv]
  have hij' : uf'.Equiv i j := by simp only [UF.Equiv, hr]; grind
  have hl x y (hl : Linked uf ((i, j) :: pending) x y) : Linked uf' pending x y :=
    hl.mono (fun _ _ h => .of_equiv (he _ _ h)) fun x y h' => by
      rcases List.mem_cons.1 h' with h' | h'
      · cases h'; exact .of_equiv hij'
      · exact .of_mem h'
  have hc : Closure (App fn arg) R old new := by
    have ri : Closure (App fn arg) R (uf.rep i) i := wf.sound _ _ (.inl uf.rep_rep)
    have rj : Closure (App fn arg) R (uf.rep j) j := wf.sound _ _ (.inl uf.rep_rep)
    have ij : Closure (App fn arg) R i j := wf.sound _ _ (.inr (by simp))
    rcases hij with h | h <;> cases h
    · exact ri.trans (ij.trans rj.symm)
    · exact rj.trans (ij.symm.trans ri.symm)
  have rep_sound x : Closure (App fn arg) R x (uf'.rep x) := by
    have := wf.sound x (uf.rep x) (.inl uf.rep_rep.symm)
    rw [hr]; split
    · rename_i h; exact this.trans (h ▸ hc)
    · exact this
  have hu := wf.uses_size
  constructor
  case fn_size => exact hs ▸ wf.fn_size
  case arg_size => exact hs ▸ wf.arg_size
  case redundant_size => exact hs ▸ wf.redundant_size
  case uses_size => simp [hs, hu]
  case child_lt => exact wf.child_lt
  case pending_lt => exact fun i j h => hs ▸ wf.pending_lt i j (.tail _ h)
  case todo_app => exact wf.uses_app old
  case uses_app => intro r n; have := wf.uses_app r n; grind
  case mem_uses => intro f a n app red c hc; have := wf.mem_uses f a n app red c hc; grind
  case mem_table =>
    intro f a n app red hn
    have := wf.mem_uses f a n app red
    have := wf.mem_table f a n app red
    grind
  case table_app =>
    intro f a n h
    have rf : uf.rep (uf'.rep f) = uf'.rep f := by grind [UF.rep_rep]
    have ra : uf.rep (uf'.rep a) = uf'.rep a := by grind [UF.rep_rep]
    have ⟨h₁, g, b, h₂, h₃, h₄⟩ := wf.table_app (uf'.rep f) (uf'.rep a) n (by rw [rf, ra]; exact h)
    refine ⟨h₁, g, b, h₂, ?_, ?_⟩ <;> simp only [UF.Equiv] at * <;> grind
  case linked =>
    intro f a n h
    have ⟨g, b, m, h₁, h₂, h₃, h₄, h₅⟩ := wf.linked f a n h
    exact ⟨g, b, m, h₁, h₂, he _ _ h₃, he _ _ h₄, hl _ _ h₅⟩
  case complete => exact fun x y h => hl _ _ (wf.complete x y h)
  case sound =>
    rintro x y (h | h)
    · exact (rep_sound x).trans (h ▸ (rep_sound y).symm)
    · exact wf.sound x y (.inr (.tail _ h))

/-- The first application to recheck is redundant. -/
theorem skip_app (wf : WF uf fn arg index R pending new (n :: todo))
    (h : index.redundant[n]! = true) : WF uf fn arg index R pending new todo :=
  { wf with
    todo_app := fun n h => wf.todo_app n (.tail _ h)
    mem_uses := by have := wf.mem_uses; grind
    mem_table := by have := wf.mem_table; grind }

/-- No other application has the key of `n`. -/
theorem keep (wf : WF uf fn arg index R pending new (n :: todo)) (app : App fn arg f a n)
    (hn : index.redundant[n]! = false) (hnew : new < uf.size)
    (h : index.table.getD (key (uf.rep f) (uf.rep a)) n = n) :
    WF uf fn arg { index with
      uses := index.uses.modify new (n :: ·)
      table := index.table.insert (key (uf.rep f) (uf.rep a)) n } R pending new todo := by
  have hu := wf.uses_size
  rw [Std.HashMap.getD_eq_getD_getElem?] at h
  exact { wf with
    uses_size := by simp [hu]
    todo_app := fun n h => wf.todo_app n (.tail _ h)
    uses_app := fun r m h => by
      have := wf.uses_app r m
      by_cases m = n <;> grind
    mem_uses := by have := wf.mem_uses; grind
    mem_table := by
      intro g b m app' red hm
      have := wf.mem_table g b m app' red
      simp only [Std.HashMap.getElem?_insert, App] at *
      grind
    table_app := by
      intro g b m
      have := wf.table_app g b m
      simp only [Std.HashMap.getElem?_insert, beq_iff_eq, key_inj]
      split
      · rintro ⟨rfl⟩; exact ⟨hn, f, a, app, by grind [UF.Equiv]⟩
      · exact this }

/-- Another application `m` has the key of `n`. -/
theorem mark (wf : WF uf fn arg index R pending new (n :: todo)) (app : App fn arg f a n)
    (h : index.table.getD (key (uf.rep f) (uf.rep a)) n = m) (hne : m ≠ n) :
    WF uf fn arg { index with redundant := index.redundant.set! n true } R ((n, m) :: pending) new
      todo := by
  have hr := wf.redundant_size
  have hs := wf.fn_size
  have lt := app.lt
  have hm : index.table[key (uf.rep f) (uf.rep a)]? = some m := by
    rw [Std.HashMap.getD_eq_getD_getElem?] at h; grind
  have ⟨red, g, b, app', eqf, eqa⟩ := wf.table_app f a m hm
  have lt' := app'.lt
  have hl x y (h : Linked uf pending x y) : Linked uf ((n, m) :: pending) x y :=
    h.mono (fun _ _ => .of_equiv) fun _ _ h => .of_mem (.tail _ h)
  constructor
  case fn_size => exact hs
  case arg_size => exact wf.arg_size
  case redundant_size => simp [hr]
  case uses_size => exact wf.uses_size
  case child_lt => exact wf.child_lt
  case pending_lt => have := wf.pending_lt; grind
  case todo_app => exact fun n h => wf.todo_app n (.tail _ h)
  case uses_app => exact wf.uses_app
  case mem_uses => have := wf.mem_uses; grind
  case mem_table => have := wf.mem_table; grind
  case table_app =>
    intro f' a' n' h'
    have ⟨red', g', b', app₂, eqf', eqa'⟩ := wf.table_app f' a' n' h'
    refine ⟨?_, g', b', app₂, eqf', eqa'⟩
    have : n' ≠ n := by
      rintro rfl
      have : f = g' := by simp_all [App]
      have : a = b' := by simp_all [App]
      simp only [UF.Equiv] at *
      grind
    grind
  case linked =>
    intro f' a' n' h'
    have ⟨g', b', m', h₁, h₂, h₃, h₄, h₅⟩ := wf.linked f' a' n' h'
    by_cases e : m' = n
    · subst e
      have : f = g' := by simp_all [App]
      have : a = b' := by simp_all [App]
      subst_vars
      exact ⟨g, b, _, app', by grind, eqf.trans h₃, eqa.trans h₄,
        (hl _ _ h₅).trans (.of_mem (by simp))⟩
    · exact ⟨g', b', m', h₁, by grind, h₃, h₄, hl _ _ h₅⟩
  case complete => exact fun x y h => hl _ _ (wf.complete x y h)
  case sound =>
    rintro x y (h | h)
    · exact wf.sound x y (.inl h)
    · rcases List.mem_cons.1 h with h | h
      · cases h
        exact .congr app app' (wf.sound _ _ (.inl eqf.symm)) (wf.sound _ _ (.inl eqa.symm))
      · exact wf.sound x y (.inr h)

/-- With nothing left to recheck, `new` doesn't matter. -/
theorem of_new (wf : WF uf fn arg index R pending new []) : WF uf fn arg index R pending 0 [] :=
  { wf with mem_uses := fun f a n h red c hc => by simpa using wf.mem_uses f a n h red c hc }

theorem finish (wf : WF uf fn arg index R [] 0 []) : WF uf fn arg index uf.Equiv [] 0 [] := by
  simpa using wf.start (pending := []) (by simp)

theorem empty : WF .empty #[] #[] ⟨#[], #[], ∅⟩ UF.empty.Equiv [] 0 [] := by
  constructor
  case complete => exact fun _ _ => .of_equiv
  case sound => exact fun _ _ h => .rel (by simpa using h)
  all_goals first | rfl | simp [App]; try exact fun _ => List.not_mem_nil

/-- Adds a constant. -/
theorem addConst (wf : WF uf fn arg index uf.Equiv [] 0 []) :
    WF uf.push.1 (fn.push uf.size) (arg.push uf.size)
      { index with redundant := index.redundant.push false, uses := index.uses.push [] }
      uf.push.1.Equiv [] 0 [] := by
  have hf := wf.fn_size
  have ha := wf.arg_size
  have hr := wf.redundant_size
  have hu := wf.uses_size
  have app f a n : App (fn.push uf.size) (arg.push uf.size) f a n ↔ App fn arg f a n := by
    simp only [App]; grind
  have red n (h : n < uf.size) : (index.redundant.push false)[n]! = index.redundant[n]! := by grind
  constructor <;> simp only [UF.equiv_push, UF.rep_push, UF.push_size, Array.size_push, *]
  case child_lt => exact wf.child_lt
  case pending_lt => simp
  case todo_app => simp
  case uses_app => intro r n h; exact wf.uses_app r n (by grind)
  case mem_uses =>
    intro f a n h hn c hc
    have := wf.mem_uses f a n h (by have := h.lt; grind) c hc
    have := wf.rep_lt h hc
    grind
  case mem_table => intro f a n h hn; exact wf.mem_table f a n h (by have := h.lt; grind)
  case table_app =>
    intro f a n h
    have ⟨h₁, g, b, h₂, h₃⟩ := wf.table_app f a n h
    exact ⟨by have := h₂.lt; grind, g, b, h₂, h₃⟩
  case linked =>
    intro f a n h
    have ⟨g, b, m, h₁, h₂, h₃, h₄, h₅⟩ := wf.linked f a n h
    exact ⟨g, b, m, h₁, by have := h₁.lt; grind, h₃, h₄, .of_equiv (UF.equiv_push.2 h₅.equiv)⟩
  case complete => exact fun _ _ h => .of_equiv (UF.equiv_push.2 h)
  case sound => exact fun _ _ h => .rel (UF.equiv_push.2 (by simpa using h))

/-- Adds the application of `f` to `a`, when there is no congruent one. -/
theorem addApp (wf : WF uf fn arg index uf.Equiv [] 0 []) (hf : f < uf.size) (ha : a < uf.size)
    (h : index.table[key (uf.rep f) (uf.rep a)]? = none) :
    WF uf.push.1 (fn.push f) (arg.push a)
      { redundant := index.redundant.push false
        uses := ((index.uses.modify (uf.rep f) (uf.size :: ·)).modify (uf.rep a)
          (uf.size :: ·)).push []
        table := index.table.insert (key (uf.rep f) (uf.rep a)) uf.size }
      uf.push.1.Equiv [] 0 [] := by
  have hfn := wf.fn_size
  have harg := wf.arg_size
  have hr := wf.redundant_size
  have hu := wf.uses_size
  have rf := UF.rep_lt hf
  have ra := UF.rep_lt ha
  have app g b n : App (fn.push f) (arg.push a) g b n ↔
      App fn arg g b n ∨ g = f ∧ b = a ∧ n = uf.size := by
    simp only [App]; grind
  constructor <;> simp only [UF.equiv_push, UF.rep_push, UF.push_size, Array.size_push,
    Array.size_modify, *]
  case child_lt => have := wf.child_lt; grind
  case pending_lt => simp
  case todo_app => simp
  case uses_app =>
    intro r n h
    have := wf.uses_app r n
    grind
  case mem_uses =>
    rintro g b n (h | ⟨rfl, rfl, rfl⟩) hn c hc
    · have := wf.mem_uses g b n h (by have := h.lt; grind) c hc
      have := wf.rep_lt h hc
      grind
    · grind
  case mem_table =>
    rintro g b n (h' | ⟨rfl, rfl, rfl⟩) hn _
    · have := wf.mem_table g b n h' (by have := h'.lt; grind) (by simp)
      grind
    · simp
  case table_app =>
    intro g b n
    simp only [Std.HashMap.getElem?_insert, beq_iff_eq, key_inj]
    split
    · rintro ⟨rfl⟩
      exact ⟨by grind, f, a, .inr ⟨rfl, rfl, rfl⟩, by grind [UF.Equiv]⟩
    · intro h
      have ⟨h₁, g', b', h₂, h₃⟩ := wf.table_app g b n h
      exact ⟨by have := h₂.lt; grind, g', b', .inl h₂, h₃⟩
  case linked =>
    rintro g b n (h | ⟨rfl, rfl, rfl⟩)
    · have ⟨g, b, m, h₁, h₂, h₃, h₄, h₅⟩ := wf.linked g b n h
      exact ⟨g, b, m, .inl h₁, by have := h₁.lt; grind, h₃, h₄,
        .of_equiv (UF.equiv_push.2 h₅.equiv)⟩
    · exact ⟨g, b, _, .inr ⟨rfl, rfl, rfl⟩, by grind, rfl, rfl, .of_equiv rfl⟩
  case complete => exact fun _ _ h => .of_equiv (UF.equiv_push.2 h)
  case sound => exact fun _ _ h => .rel (UF.equiv_push.2 (by simpa using h))

/-- Adds the application of `f` to `a`, when `other` is congruent to it. It's redundant, and still
to merge with `other`. -/
theorem addAppNew {other : Nat} (wf : WF uf fn arg index uf.Equiv [] 0 []) (hf : f < uf.size)
    (ha : a < uf.size) (h : index.table[key (uf.rep f) (uf.rep a)]? = some other) :
    WF uf.push.1 (fn.push f) (arg.push a)
      { index with redundant := index.redundant.push true, uses := index.uses.push [] }
      uf.push.1.Equiv [(other, uf.size)] 0 [] := by
  have hfn := wf.fn_size
  have harg := wf.arg_size
  have hr := wf.redundant_size
  have hu := wf.uses_size
  have app g b n : App (fn.push f) (arg.push a) g b n ↔
      App fn arg g b n ∨ g = f ∧ b = a ∧ n = uf.size := by
    simp only [App]; grind
  have ⟨redo, g₀, b₀, app₀, hg₀, hb₀⟩ := wf.table_app f a other h
  have lt₀ := app₀.lt
  constructor <;> simp only [UF.equiv_push, UF.rep_push, UF.push_size, Array.size_push, *]
  case child_lt => have := wf.child_lt; grind
  case pending_lt => grind
  case todo_app => simp
  case uses_app =>
    intro r n h
    have := wf.uses_app r n
    grind
  case mem_uses =>
    rintro g b n (h | ⟨rfl, rfl, rfl⟩) hn c hc
    · have := wf.mem_uses g b n h (by have := h.lt; grind) c hc
      have := wf.rep_lt h hc
      grind
    · grind
  case mem_table =>
    rintro g b n (h' | ⟨rfl, rfl, rfl⟩) hn _
    · exact wf.mem_table g b n h' (by have := h'.lt; grind) (by simp)
    · grind
  case table_app =>
    intro g b n h
    have ⟨h₁, g', b', h₂, h₃⟩ := wf.table_app g b n h
    exact ⟨by have := h₂.lt; grind, g', b', .inl h₂, h₃⟩
  case linked =>
    rintro g b n (h | ⟨rfl, rfl, rfl⟩)
    · have ⟨g, b, m, h₁, h₂, h₃, h₄, h₅⟩ := wf.linked g b n h
      exact ⟨g, b, m, .inl h₁, by have := h₁.lt; grind, h₃, h₄,
        .of_equiv (UF.equiv_push.2 h₅.equiv)⟩
    · exact ⟨g₀, b₀, other, .inl app₀, by grind, hg₀, hb₀,
        fun E hE _ h => hE.symm (h _ _ (.head _))⟩
  case complete => exact fun _ _ h => .of_equiv (UF.equiv_push.2 h)
  case sound =>
    rintro x y (h | h)
    · exact .rel (UF.equiv_push.2 h)
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .congr ((app _ _ _).2 (.inl app₀)) ((app _ _ _).2 (.inr ⟨rfl, rfl, rfl⟩))
        (.rel (UF.equiv_push.2 hg₀)) (.rel (UF.equiv_push.2 hb₀))
/-- Then merges it with `other`, whose representative stays. -/
theorem linkAppNew {other : Nat} (wf : WF uf fn arg index uf.Equiv [] 0 []) (hf : f < uf.size)
    (ha : a < uf.size) (h : index.table[key (uf.rep f) (uf.rep a)]? = some other)
    (hs : uf.push.1.IsSubst uf' uf.size (uf.rep other)) :
    WF uf' (fn.push f) (arg.push a)
      { index with redundant := index.redundant.push true, uses := index.uses.push [] }
      uf'.Equiv [] 0 [] := by
  have hu := wf.uses_size
  have h := (wf.addAppNew hf ha h).subst hs
    (.inr (by rw [UF.rep_push, UF.rep_push, UF.rep_outside (Nat.le_refl _)])) (by simp [hu])
  have e : (index.uses.push []).set! uf.size [] = index.uses.push [] := by
    apply Array.ext <;> grind
  have e' : (index.uses.push [])[uf.size]'(by simp [hu]) = [] := by grind
  simp only [e, e'] at h
  exact h.of_new.finish

/-! ## Range proofs -/

theorem head_lt (wf : WF uf fn arg index R pending new (n :: todo)) :
    n < fn.size ∧ n < arg.size ∧ n < index.redundant.size := by
  have ⟨_, _, h⟩ := wf.todo_app n (.head _)
  have := h.lt
  have := wf.fn_size
  have := wf.arg_size
  have := wf.redundant_size
  omega

theorem head_app (wf : WF uf fn arg index R pending new (n :: todo)) :
    App fn arg (fn[n]'wf.head_lt.1) (arg[n]'wf.head_lt.2.1) n := by
  have ⟨_, _, h⟩ := wf.todo_app n (.head _)
  have := wf.head_lt
  simp only [App] at *
  grind

end WF

end LeanCongruenceClosure
