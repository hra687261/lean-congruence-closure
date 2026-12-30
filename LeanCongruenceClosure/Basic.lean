import LeanCongruenceClosure.WF

namespace LeanCongruenceClosure

open LeanUnionFind

/-- A congruence closure over the nodes `0`, ..., `cc.size - 1`. A node is a constant, or the
application of a node to a node. Applications are curried, so `f a b` is `(f a) b`.

After an operation, use only the structure it returns. If the old one is still used later, the
result is correct, but the arrays are copied instead of being updated in place, which is slow. -/
structure CC where
  /-- The union-find classes. -/
  uf : UF
  /-- The function of each application. For a constant, the node itself. -/
  fn : Array Nat
  /-- The argument of each (curried) application. For a constant, the node itself. -/
  arg : Array Nat
  /-- What is needed to find congruent applications. -/
  index : Index
  /-- The classes are closed under congruence, and the index is up to date. -/
  wf : WF uf fn arg index uf.Equiv [] 0 []

namespace CC

/-- Number of nodes. The nodes are `0`, ..., `cc.size - 1`. -/
abbrev size (cc : CC) : Nat := cc.uf.size

/-- Tries to prove that a node is in range. It is used as the proof by default. -/
macro "cc_range" : tactic => `(tactic| first | assumption | grind | decide)

/-- The structure with no nodes. Use `addConst` and `addApp` to add some. -/
def empty : CC where
  uf := .empty
  fn := #[]
  arg := #[]
  index := ⟨#[], #[], ∅⟩
  wf := WF.empty

/-- Adds a constant, alone in its class. Returns the new node, which is `cc.size`. -/
def addConst (cc : CC) : CC × Nat :=
  let node := cc.size
  ({ uf := cc.uf.push.1
     fn := cc.fn.push node
     arg := cc.arg.push node
     index := { cc.index with
       redundant := cc.index.redundant.push false
       uses := cc.index.uses.push [] }
     wf := cc.wf.addConst }, node)

/-- Returns a node equal to the application of `f` to `a`. It's an existing application if one is
congruent to it, and otherwise a new node, alone in its class. -/
def addApp (cc : CC) (f a : Nat) (hf : f < cc.size := by cc_range)
    (ha : a < cc.size := by cc_range) : CC × Nat :=
  let fnRep := cc.uf.rep f
  let argRep := cc.uf.rep a
  let k := key fnRep argRep
  match h : cc.index.table[k]? with
  | some app => (cc, app)
  | none =>
    let app := cc.size
    ({ uf := cc.uf.push.1
       fn := cc.fn.push f
       arg := cc.arg.push a
       index :=
         { redundant := cc.index.redundant.push false
           uses := ((cc.index.uses.modify fnRep (app :: ·)).modify argRep (app :: ·)).push []
           table := cc.index.table.insert k app }
       wf := cc.wf.addApp hf ha h }, app)

/-- Returns an application congruent to that of `f` to `a`, or `none` if there isn't one. Unlike
`addApp`, it never adds a node. -/
def lookup (cc : CC) (f a : Nat) : Option Nat :=
  cc.index.table[key (cc.uf.rep f) (cc.uf.rep a)]?

/-- `addApp` returns a node, and removes none. -/
theorem addApp_lt (cc : CC) (f a : Nat) (hf : f < cc.size) (ha : a < cc.size) :
    (cc.addApp f a).2 < (cc.addApp f a).1.size ∧ cc.size ≤ (cc.addApp f a).1.size := by
  fun_cases addApp cc f a hf ha with
  | case1 _ _ _ n h =>
    have ⟨_, _, _, h, _⟩ := cc.wf.table_app _ _ _ h
    exact ⟨Nat.lt_of_lt_of_eq h.lt cc.wf.fn_size, Nat.le_refl _⟩
  | case2 => grind [UF.push_size]

/-- Applies `f` to `args`, one at a time: `addApps f [a, b]` returns a node equal to `(f a) b`. -/
def addApps (cc : CC) (f : Nat) (args : List Nat) (hf : f < cc.size := by cc_range)
    (hargs : ∀ a ∈ args, a < cc.size := by cc_range) : CC × Nat :=
  match args, hargs with
  | [], _ => (cc, f)
  | a :: args, hargs =>
    have ha := hargs a (.head _)
    match h : cc.addApp f a with
    | (cc', fa) =>
      have := cc.addApp_lt f a hf ha
      cc'.addApps fa args (by grind) (by grind)

/-- Returns the representative of the class of `i`. -/
def find (cc : CC) (i : Nat) (hi : i < cc.size := by cc_range) : CC × Nat :=
  match h : cc.uf.find i hi with
  | (uf, rep) =>
    ({ cc with uf, wf := (cc.wf.of_rep (by grind) (by grind [UF.rep_find])).finish }, rep)

/-- Rechecks the applications in `todo`, whose keys may have changed because their class now has the
representative `new`. Adds to `pending` the pairs of applications deduced to be congruent. -/
def recheck {R : Nat → Nat → Prop} (uf : UF) (fn arg : Array Nat) (new : Nat) (hnew : new < uf.size)
    (todo : List Nat) (index : Index) (pending : List (Nat × Nat))
    (wf : WF uf fn arg index R pending new todo) :
    { r : Index × List (Nat × Nat) // WF uf fn arg r.1 R r.2 0 [] } :=
  match todo with
  | [] => ⟨(index, pending), wf.of_new⟩
  | app :: todo =>
    have ⟨lt_fn, lt_arg, lt_redundant⟩ := wf.head_lt
    if hr : index.redundant[app] then
      recheck uf fn arg new hnew todo index pending (wf.skip_app (by grind))
    else
      let k := key (uf.rep fn[app]) (uf.rep arg[app])
      -- the application with this key, or `app` itself if there is none
      let other := index.table.getD k app
      if h : other = app then
        -- `app` is added twice if its function and argument are in the same class, as in `f f`.
        -- It's harmless, and it can't really happen since such terms aren't well typed.
        let table := index.table.insert k app
        let uses := index.uses.modify new (app :: ·)
        recheck uf fn arg new hnew todo { index with table, uses } pending
          (wf.keep wf.head_app (by grind) hnew h)
      else
        let redundant := index.redundant.set! app true
        recheck uf fn arg new hnew todo { index with redundant } ((app, other) :: pending)
          (wf.mark wf.head_app rfl h)

/-- Merges the classes of each pair in `pending`, and of the applications that become congruent. -/
def propagate {R : Nat → Nat → Prop} (uf : UF) (fn arg : Array Nat) (index : Index)
    (pending : List (Nat × Nat)) (wf : WF uf fn arg index R pending 0 []) :
    { r : UF × Index // WF r.1 fn arg r.2 R [] 0 [] } :=
  match pending with
  | [] => ⟨(uf, index), wf⟩
  | (i, j) :: pending =>
    have ⟨hi, hj⟩ := wf.pending_lt i j (.head _)
    if h : uf.rep i = uf.rep j then propagate uf fn arg index pending (wf.skip_pair h)
    else
      -- `old` and `new` are the two representatives, the union-find chooses which one stays
      match h' : uf.linkGetSubst (uf.rep i) (uf.rep j) (UF.rep_isRoot hi) (UF.rep_isRoot hj) h with
      | (uf', old, new) =>
      have ⟨hs, hij⟩ := UF.linkGetSubst_eq h'
      have hold : old < index.uses.size := wf.uses_size ▸ hs.old_lt
      let todo := index.uses[old]
      let uses := index.uses.set! old []
      let ⟨(index, pending), wf⟩ := recheck uf' fn arg new (hs.size_eq ▸ hs.new_lt) todo
        { index with uses } pending (wf.subst hs hij hold)
      have := hs.numClasses_lt
      propagate uf' fn arg index pending wf
termination_by (uf.numClasses, pending.length)

/-- Merges the classes of `i` and `j`, and of the applications that become congruent.
Returns `true` iff `i` and `j` were in different classes. -/
def merge (cc : CC) (i j : Nat) (hi : i < cc.size := by cc_range)
    (hj : j < cc.size := by cc_range) : CC × Bool :=
  let merged := cc.uf.rep i != cc.uf.rep j
  let ⟨(uf, index), wf⟩ := propagate cc.uf cc.fn cc.arg cc.index [(i, j)]
    (cc.wf.start (by grind))
  ({ cc with uf, index, wf := wf.finish }, merged)

/-- Whether `i` and `j` are in the same class. -/
def same (cc : CC) (i j : Nat) (hi : i < cc.size := by cc_range)
    (hj : j < cc.size := by cc_range) : CC × Bool :=
  match h : cc.uf.same i j hi hj with
  | (uf, eq) =>
    ({ cc with uf, wf := (cc.wf.of_rep (by grind) (by grind [UF.rep_same])).finish }, eq)

/-! ## Range checked at run time

Instead of range proofs, these panic if a node is out of range: they print an error, and the
program goes on with the structure unchanged. -/

/-- Like `addApp`, but panics if `f` or `a` is out of range, and returns `f`. -/
def addApp! (cc : CC) (f a : Nat) : CC × Nat :=
  if h : f < cc.size ∧ a < cc.size then cc.addApp f a h.1 h.2
  else @panic _ ⟨(cc, f)⟩ "CC.addApp!: node out of range"

/-- Like `addApps`, but panics if `f` or one of `args` is out of range, and returns `f`. -/
def addApps! (cc : CC) (f : Nat) (args : List Nat) : CC × Nat :=
  if h : f < cc.size ∧ ∀ a ∈ args, a < cc.size then cc.addApps f args h.1 h.2
  else @panic _ ⟨(cc, f)⟩ "CC.addApps!: node out of range"

/-- Like `find`, but panics if `i` is out of range, and returns `i`. -/
def find! (cc : CC) (i : Nat) : CC × Nat :=
  if h : i < cc.size then cc.find i h
  else @panic _ ⟨(cc, i)⟩ "CC.find!: node out of range"

/-- Like `merge`, but panics if `i` or `j` is out of range, and returns `false`. -/
def merge! (cc : CC) (i j : Nat) : CC × Bool :=
  if h : i < cc.size ∧ j < cc.size then cc.merge i j h.1 h.2
  else @panic _ ⟨(cc, false)⟩ "CC.merge!: node out of range"

/-- Like `same`, but panics if `i` or `j` is out of range, and returns `false`. -/
def same! (cc : CC) (i j : Nat) : CC × Bool :=
  if h : i < cc.size ∧ j < cc.size then cc.same i j h.1 h.2
  else @panic _ ⟨(cc, false)⟩ "CC.same!: node out of range"

/-- The classes, as lists of nodes, for display. -/
def classes (cc : CC) : List (List Nat) :=
  cc.uf.classes

end CC

end LeanCongruenceClosure
