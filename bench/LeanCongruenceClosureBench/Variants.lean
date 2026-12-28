import LeanCongruenceClosure

/-! The implementations to compare. All but `CC` use unchecked reads. -/

open LeanUnionFind LeanCongruenceClosure Std

/-- The operations timed. `call f args` applies `f` to `args`, one at a time unless n-ary. -/
class Ops (σ : Type) where
  empty : σ
  const : σ → σ × Nat
  call : σ → Nat → List Nat → σ × Nat
  merge : σ → Nat → Nat → σ × Bool
  same : σ → Nat → Nat → σ × Bool

@[specialize] def curried {σ} (app : σ → Nat → Nat → σ × Nat) (s : σ) (f : Nat) : List Nat → σ × Nat
  | [] => (s, f)
  | a :: args => let (s, f) := app s f a; curried app s f args

@[reducible] def ccOps : Ops CC :=
  ⟨CC.empty, CC.addConst, curried CC.addApp!, CC.merge!, CC.same!⟩

/-! ## The original algorithm: an array of representatives, and the nodes of each class -/

structure Ref where
  rep : Array Nat
  nodes : Array (List Nat)
  size : Array Nat
  uses : Array (List (Nat × Nat × Nat))
  table : HashMap (Nat × Nat) (Nat × Nat × Nat)

namespace Ref

def const (s : Ref) : Ref × Nat :=
  let n := s.rep.size
  ({ s with rep := s.rep.push n, nodes := s.nodes.push [n], size := s.size.push 1,
            uses := s.uses.push [] }, n)

def app (s : Ref) (f a : Nat) : Ref × Nat :=
  let k := (s.rep[f]!, s.rep[a]!)
  match s.table[k]? with
  | some (_, _, n) => (s, n)
  | none =>
    let (s, n) := s.const
    let e := (f, a, n)
    ({ s with uses := (s.uses.modify k.1 (e :: ·)).modify k.2 (e :: ·),
              table := s.table.insert k e }, n)

partial def propagate (s : Ref) : List (Nat × Nat) → Ref
  | [] => s
  | (i, j) :: pending =>
    let a := s.rep[i]!
    let b := s.rep[j]!
    if a == b then propagate s pending else
    let (old, new) := if s.size[a]! ≤ s.size[b]! then (a, b) else (b, a)
    let moved := s.nodes[old]!
    let todo := s.uses[old]!
    let s := { s with
      rep := moved.foldl (·.set! · new) s.rep
      nodes := (s.nodes.set! old []).modify new (moved.foldl (fun l n => n :: l))
      size := s.size.set! new (s.size[a]! + s.size[b]!)
      uses := s.uses.set! old [] }
    let (s, pending) := todo.foldl (init := (s, pending)) fun (s, pending) (f, a, n) =>
      let k := (s.rep[f]!, s.rep[a]!)
      match s.table[k]? with
      | some (_, _, m) => (s, (n, m) :: pending)
      | none => ({ s with table := s.table.insert k (f, a, n),
                          uses := s.uses.modify new ((f, a, n) :: ·) }, pending)
    propagate s pending

@[reducible] def ops : Ops Ref where
  empty := ⟨#[], #[], #[], #[], ∅⟩
  const := const
  call := curried app
  merge s i j := let r := s.rep[i]! != s.rep[j]!; (s.propagate [(i, j)], r)
  same s i j := let r := s.rep[i]! == s.rep[j]!; (s, r)

end Ref

/-! ## Variants of this library, over the lists of uses and the table -/

/-- Lists with constant-time append. -/
inductive Rope
  | nil
  | cons (n : Nat) (l : Rope)
  | append (l₁ l₂ : Rope)
  deriving Inhabited

/-- What `recheck` does with one application: `step` takes the rest of the work as `k`. -/
class Uses (υ : Type) extends Inhabited υ where
  cons : Nat → υ → υ
  append : υ → υ → υ
  /-- Runs `step` on each application, in continuation style, so that no pair is allocated. -/
  loop {σ π : Type} : (∀ {β : Type}, σ → π → Nat → (σ → π → β) → β) → υ → σ → π → σ × π

@[specialize] def Rope.loop {σ π : Type} (step : ∀ {β : Type}, σ → π → Nat → (σ → π → β) → β) :
    Rope → σ → π → σ × π
  | nil, s, p => (s, p)
  | cons n l, s, p => step s p n fun s p => loop step l s p
  | append l₁ l₂, s, p => let (s, p) := loop step l₁ s p; loop step l₂ s p

@[specialize] def listLoop {σ π : Type} (step : ∀ {β : Type}, σ → π → Nat → (σ → π → β) → β) :
    List Nat → σ → π → σ × π
  | [], s, p => (s, p)
  | n :: l, s, p => step s p n fun s p => listLoop step l s p

@[specialize] def arrayLoop {σ π : Type} (step : ∀ {β : Type}, σ → π → Nat → (σ → π → β) → β)
    (l : Array Nat) (i : Nat) (s : σ) (p : π) : σ × π :=
  if h : i < l.size then step s p l[i] fun s p => arrayLoop step l (i + 1) s p else (s, p)

instance : Uses Rope := { default := .nil, cons := .cons, append := .append, loop := Rope.loop }
instance : Uses (List Nat) :=
  { default := [], cons := .cons, append := .append, loop := listLoop }
instance : Uses (Array Nat) :=
  { default := #[], cons := fun n l => l.push n, loop := fun f l => arrayLoop f l 0
    append := fun l₁ l₂ => if l₁.size ≤ l₂.size then l₂ ++ l₁ else l₁ ++ l₂ }

class Table (τ : Type) extends Inhabited τ where
  getD : τ → Nat → Nat → Nat
  insert : τ → Nat → Nat → τ

instance : Table (HashMap Nat Nat) := { getD := fun t k n => t.getD k n, insert := .insert }

/-- Open addressing: slot `s` has the key `keys[s]` and the value `vals[s] - 1`, or is free if
`vals[s] = 0`. The number of slots is a power of two. -/
structure Flat where
  keys : Array Nat
  vals : Array Nat
  count : Nat

namespace Flat

@[inline] def start (k size : Nat) : Nat :=
  let h := k.toUInt64 * 0x9E3779B97F4A7C15
  ((h ^^^ (h >>> 32)) &&& (size.toUInt64 - 1)).toNat

partial def slot (t : Flat) (k s : Nat) : Nat :=
  if t.vals[s]! == 0 || t.keys[s]! == k then s
  else slot t k (if s + 1 == t.keys.size then 0 else s + 1)

def put (t : Flat) (k v : Nat) : Flat :=
  let s := t.slot k (start k t.keys.size)
  let new := t.vals[s]! == 0
  { keys := t.keys.set! s k, vals := t.vals.set! s v, count := if new then t.count + 1 else t.count }

def grow (t : Flat) : Flat :=
  if 2 * t.count < t.keys.size then t else
  let size := 2 * t.keys.size
  t.keys.size.fold (init := ⟨.replicate size 0, .replicate size 0, 0⟩) fun s _ u =>
    if t.vals[s]! == 0 then u else u.put t.keys[s]! t.vals[s]!

instance : Table Flat where
  default := ⟨.replicate 16 0, .replicate 16 0, 0⟩
  getD t k n := let v := t.vals[t.slot k (start k t.keys.size)]!; if v == 0 then n else v - 1
  insert t k n := (t.put k (n + 1)).grow

end Flat

/-- `υ` for the lists of uses, `τ` for the table. If `pure`, rechecking doesn't shorten paths. If `move`,
active applications are moved to the new list one by one, and otherwise the lists are appended. -/
structure V (υ τ : Type) (pure move : Bool) where
  uf : UF
  fn : Array Nat
  arg : Array Nat
  redundant : Array Bool
  uses : Array υ
  table : τ

namespace V
variable {υ τ : Type} {pure move : Bool} [Uses υ] [Table τ]

instance : Inhabited (V υ τ pure move) := ⟨⟨.empty, #[], #[], #[], #[], default⟩⟩

@[inline] def const (s : V υ τ pure move) : V υ τ pure move × Nat :=
  let (uf, n) := s.uf.push
  ({ s with uf, fn := s.fn.push n, arg := s.arg.push n, redundant := s.redundant.push false,
            uses := s.uses.push default }, n)

@[inline] def app (s : V υ τ pure move) (f a : Nat) : V υ τ pure move × Nat :=
  let (uf, r₁) := s.uf.find! f
  let (uf, r₂) := uf.find! a
  let k := key r₁ r₂
  let n := uf.size
  let m := Table.getD s.table k n
  if m != n then ({ s with uf }, m) else
  let (uf, _) := uf.push
  ({ uf, fn := s.fn.push f, arg := s.arg.push a, redundant := s.redundant.push false,
     uses := ((s.uses.modify r₁ (Uses.cons n)).modify r₂ (Uses.cons n)).push default,
     table := Table.insert s.table k n }, n)

@[inline] def root! (uf : UF) (i : Nat) : Nat :=
  if h : i < uf.size then uf.root i h else i

@[inline] def step {β : Type} (new : Nat) (s : V υ τ pure move) (pending : List (Nat × Nat)) (n : Nat)
    (k : V υ τ pure move → List (Nat × Nat) → β) : β :=
    if s.redundant[n]! then k s pending else
    let (uf, key) :=
      if pure then (s.uf, key (root! s.uf s.fn[n]!) (root! s.uf s.arg[n]!))
      else
        let (uf, r₁) := s.uf.find! s.fn[n]!
        let (uf, r₂) := uf.find! s.arg[n]!
        (uf, key r₁ r₂)
    let m := Table.getD s.table key n
    if m == n then
      let uses := if move then s.uses.modify new (Uses.cons n) else s.uses
      k { s with uf, uses, table := Table.insert s.table key n } pending
    else k { s with uf, redundant := s.redundant.set! n true } ((n, m) :: pending)

@[specialize] partial def propagate (s : V υ τ pure move) : List (Nat × Nat) → V υ τ pure move
  | [] => s
  | (i, j) :: pending =>
    let (uf, r₁) := s.uf.find! i
    let (uf, r₂) := uf.find! j
    if r₁ == r₂ then propagate { s with uf } pending else
    let (uf, _) := uf.union! r₁ r₂
    let new := root! uf r₁
    let old := if new == r₁ then r₂ else r₁
    let todo := s.uses[old]!
    let uses := s.uses.set! old default
    let uses := if move then uses else uses.modify new (Uses.append todo)
    let (s, pending) := Uses.loop (step new) todo { s with uf, uses } pending
    propagate s pending

@[reducible, specialize] def ops : Ops (V υ τ pure move) where
  empty := default
  const := const
  call := curried app
  merge s i j := let k := s.uf.numClasses; let s := s.propagate [(i, j)]; (s, s.uf.numClasses != k)
  same s i j := let (uf, r) := s.uf.same! i j; ({ s with uf }, r)

end V

@[reducible] def ropeOps : Ops (V Rope (HashMap Nat Nat) true false) := V.ops
@[reducible] def arrayOps : Ops (V (Array Nat) (HashMap Nat Nat) true false) := V.ops
@[reducible] def listMoveOps : Ops (V (List Nat) (HashMap Nat Nat) true true) := V.ops
@[reducible] def arrayMoveOps : Ops (V (Array Nat) (HashMap Nat Nat) true true) := V.ops
@[reducible] def arrayFindOps : Ops (V (Array Nat) (HashMap Nat Nat) false true) := V.ops
@[reducible] def arrayFlatOps : Ops (V (Array Nat) Flat true true) := V.ops

/-! ## Linked lists in flat arrays: node `n` owns the cells `2n` and `2n+1` of circular lists -/

structure Linked where
  uf : UF
  fn : Array Nat
  arg : Array Nat
  redundant : Array Bool
  last : Array Nat   -- per representative, its last cell + 1, or 0
  next : Array Nat   -- per cell
  table : HashMap Nat Nat

namespace Linked

instance : Inhabited Linked := ⟨⟨.empty, #[], #[], #[], #[], #[], ∅⟩⟩

def const (s : Linked) : Linked × Nat :=
  let (uf, n) := s.uf.push
  ({ s with uf, fn := s.fn.push n, arg := s.arg.push n, redundant := s.redundant.push false,
            last := s.last.push 0, next := (s.next.push (2 * n)).push (2 * n + 1) }, n)

/-- Joins the lists with the last cells `c₁` and `c₂`, by swapping what follows them. -/
@[inline] def join (next : Array Nat) (c₁ c₂ : Nat) : Array Nat :=
  let x := next[c₁]!
  let y := next[c₂]!
  (next.set! c₁ y).set! c₂ x

@[inline] def addCell (s : Linked) (r c : Nat) : Linked :=
  let l := s.last[r]!
  let next := if l == 0 then s.next else join s.next (l - 1) c
  { s with next, last := s.last.set! r (c + 1) }

def app (s : Linked) (f a : Nat) : Linked × Nat :=
  let (uf, r₁) := s.uf.find! f
  let (uf, r₂) := uf.find! a
  let k := key r₁ r₂
  match s.table[k]? with
  | some m => ({ s with uf }, m)
  | none =>
    let (s, n) := { s with uf }.const
    let s := { s with fn := s.fn.set! n f, arg := s.arg.set! n a, table := s.table.insert k n }
    ((s.addCell r₁ (2 * n)).addCell r₂ (2 * n + 1), n)

partial def recheck (s : Linked) (stop c : Nat) (pending : List (Nat × Nat)) :
    Linked × List (Nat × Nat) :=
  let n := c / 2
  let (s, pending) :=
    if s.redundant[n]! then (s, pending) else
    let k := key (V.root! s.uf s.fn[n]!) (V.root! s.uf s.arg[n]!)
    let m := s.table.getD k n
    if m == n then ({ s with table := s.table.insert k n }, pending)
    else ({ s with redundant := s.redundant.set! n true }, (n, m) :: pending)
  if c == stop then (s, pending) else
  let c := s.next[c]!
  recheck s stop c pending

partial def propagate (s : Linked) : List (Nat × Nat) → Linked
  | [] => s
  | (i, j) :: pending =>
    let (uf, r₁) := s.uf.find! i
    let (uf, r₂) := uf.find! j
    if r₁ == r₂ then propagate { s with uf } pending else
    let (uf, _) := uf.union! r₁ r₂
    let new := V.root! uf r₁
    let old := if new == r₁ then r₂ else r₁
    let l := s.last[old]!
    if l == 0 then propagate { s with uf } pending else
    let first := s.next[l - 1]!
    let (s, pending) := recheck { s with uf } (l - 1) first pending
    let l' := s.last[new]!
    let next := if l' == 0 then s.next else join s.next (l - 1) (l' - 1)
    propagate { s with next, last := s.last.set! new l } pending

@[reducible] def ops : Ops Linked where
  empty := default
  const := const
  call := curried app
  merge s i j := let k := s.uf.numClasses; let s := s.propagate [(i, j)]; (s, s.uf.numClasses != k)
  same s i j := let (uf, r) := s.uf.same! i j; ({ s with uf }, r)

end Linked

/-! ## N-ary: `call[n] = f :: args`. The table maps the representatives of a call to it. -/

structure Nary where
  uf : UF
  call : Array (List Nat)
  redundant : Array Bool
  uses : Array Rope
  table : HashMap (List Nat) Nat

namespace Nary

instance : Inhabited Nary := ⟨⟨.empty, #[], #[], #[], ∅⟩⟩

def const (s : Nary) : Nary × Nat :=
  let (uf, n) := s.uf.push
  ({ s with uf, call := s.call.push [], redundant := s.redundant.push false,
            uses := s.uses.push .nil }, n)

def app (s : Nary) (f : Nat) (args : List Nat) : Nary × Nat :=
  let k := (f :: args).map (V.root! s.uf)
  match s.table[k]? with
  | some m => (s, m)
  | none =>
    let (s, n) := s.const
    ({ s with call := s.call.set! n (f :: args), table := s.table.insert k n
              uses := k.foldl (fun uses r => uses.modify r (.cons n)) s.uses }, n)

@[inline] def step {β : Type} (s : Nary) (pending : List (Nat × Nat)) (n : Nat)
    (k : Nary → List (Nat × Nat) → β) : β :=
  if s.redundant[n]! then k s pending else
  let key := s.call[n]!.map (V.root! s.uf)
  let m := s.table.getD key n
  if m == n then k { s with table := s.table.insert key n } pending
  else k { s with redundant := s.redundant.set! n true } ((n, m) :: pending)

partial def propagate (s : Nary) : List (Nat × Nat) → Nary
  | [] => s
  | (i, j) :: pending =>
    let (uf, r₁) := s.uf.find! i
    let (uf, r₂) := uf.find! j
    if r₁ == r₂ then propagate { s with uf } pending else
    let (uf, _) := uf.union! r₁ r₂
    let new := V.root! uf r₁
    let old := if new == r₁ then r₂ else r₁
    let todo := s.uses[old]!
    let uses := (s.uses.set! old .nil).modify new (.append todo)
    let (s, pending) := Rope.loop step todo { s with uf, uses } pending
    propagate s pending

@[reducible] def ops : Ops Nary where
  empty := default
  const := const
  call := app
  merge s i j := let k := s.uf.numClasses; let s := s.propagate [(i, j)]; (s, s.uf.numClasses != k)
  same s i j := let (uf, r) := s.uf.same! i j; ({ s with uf }, r)

end Nary
