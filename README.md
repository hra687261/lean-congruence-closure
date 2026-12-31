# LeanCongruenceClosure

A congruence closure data structure in Lean 4, proved correct.

It keeps track of which terms are equal.
It extends union-find, which handles equivalence relations (reflexivity, symmetry, transitivity), with one more axiom,
congruence: if `f = g` and `a = b`, then `f a = g b`.

It follows the paper *Fast Congruence Closure and Extensions* [[1]](#references), and is built on top of
[LeanUnionFind](https://github.com/hra687261/lean-union-find).

## Usage

In your `lakefile.toml`:

```toml
[[require]]
name = "LeanCongruenceClosure"
git = "https://github.com/hra687261/lean-congruence-closure"
rev = "main"
```

The simplest way to use it is with terms. A `Term` is a constant, like `a`, or an application, like `f a`.
Given some equalities between terms, `entails` decides whether another one follows:

```lean
import LeanCongruenceClosure
open LeanCongruenceClosure

def f : Term String → Term String := .app (.const "f")
def a : Term String := .const "a"
def b : Term String := .const "b"

#eval entails [(a, b)] (f a) (f b)   -- true
#eval entails [(f a, f b)] a b       -- false
```

Internally, each term is represented by a number, its node.
You can also work with nodes directly, which is faster, and useful if you already have your own type of terms.
Terms and equalities can be added in any order:

```lean
def example₁ : Bool :=
  let (cc, f)  := CC.empty.addConst
  let (cc, a)  := cc.addConst
  let (cc, b)  := cc.addConst
  let (cc, fa) := cc.addApp! f a
  let (cc, fb) := cc.addApp! f b
  let (cc, _)  := cc.merge! a b
  (cc.same! fa fb).2

#eval example₁   -- true
```

| Operation | Returns |
|---|---|
| `CC.empty` | no nodes |
| `cc.addConst` | the updated structure, and a new node, alone in its class |
| `cc.addApp f a` | the updated structure, and a node equal to `f a`: an existing one if there is one, otherwise a new one |
| `cc.addApps f [a, b]` | the same for `f a b`, i.e. `(f a) b` |
| `cc.lookup f a` | a node equal to `f a`, or `none` if there is no such application: it adds no node |
| `cc.merge i j` | the updated structure, and `true` if `i` and `j` were in different classes |
| `cc.same i j` | the updated structure, and `true` if `i` and `j` are in the same class |
| `cc.find i` | the updated structure, and the representative of `i` |
| `cc.classes` | the classes, as lists |

- **Several arguments:** applications are curried: `f a b` is `(f a) b`, and `f a` has its own node. `addApps` applies `f`
  to its arguments one at a time.
- **Range proofs:** nodes must be proved to be in range (`i < cc.size`). `addApp!`, `addApps!`, `merge!`, `same!` and
  `find!` check it at run time instead, and panic if it's wrong.
- **Types:** nodes have none. If your terms do, build and merge only well-typed ones.
- **Speed:** use only the returned structure after each operation. If the old one is still used later, the result is
  correct, but Lean has to copy whole arrays instead of updating them in place.

### Explanations

`ExplainCC` has the same operations as `CC`, and can also say why two nodes are equal.
Each `merge a b` adds the equality `a = b`, with a label of any type to identify it in the explanations
(the name of a hypothesis, a rule, a proof ...).

Here, it's a `String`:

```lean
def example₂ : Option (Explanation String) :=
  let (s, f)  := (ExplainCC.empty : ExplainCC String).addConst
  let (s, a)  := s.addConst
  let (s, b)  := s.addConst
  let (s, fa) := s.addApp! f a
  let (s, fb) := s.addApp! f b
  let (s, _)  := s.merge! a b "h"
  s.explain fa fb

#eval example₂
-- step 0: `a = b`, by the merge `"h"`
-- step 1: `f b = f a`, by congruence, where the arguments are equal by step 0
```

Labels are optional. With just `ExplainCC`, you write `s.merge! a b`, and the explanations only give the nodes of each
equality. If you don't need explanations, use `CC`, which is faster.

Each step uses only earlier ones, so an explanation can be replayed without a congruence closure.
`Explanation.check` does it, and Lean's kernel can run it (see [Examples.lean](Examples.lean)).

`ExplainCC` is a separate type because the log of the merges has a cost, see [bench/](bench/).
`CC` doesn't pay for it.

To explain equalities between terms instead of nodes, use `ExplainTermCC α β`,
where `α` is the type of the names of constants (`"a"`, `"b"` and `"f"` in the definitions above),
and `β` is the type of the labels (`"h"` here), which are optional too:

```lean
def example₃ : Option (Explanation String) :=
  let s : ExplainTermCC String String := {}
  let s := s.merge a b "h"
  (s.explain (f a) (f b)).2
```

`explain` adds the two terms if they aren't there yet, so it also returns the updated structure.
Each term has its own node, even if an equal one is already there: otherwise, explanations could
miss some merges.
It costs more nodes than `TermCC`, which is the same without explanations.

## What is proved

- Every operation terminates and keeps the structure valid.
- `merge i j` merges exactly what follows from the old classes and `i = j`, by equivalence and congruence.
- `same` returns `true` exactly when `i` and `j` are in the same class.
- `addApp f a` returns an application equal to `f a`. It changes no class, like `addConst`, `addApps`, `find`
  and `same`.
- `lookup f a` returns an application equal to `f a` exactly when there is one.
- `entails eqs s t` returns `true` exactly when `s = t` holds in every model of `eqs`.
- `explain i j` returns an explanation exactly when `i` and `j` are equivalent, and `Explanation.check` accepts it.
- What `Explanation.check` accepts is true: it follows from the merges, by equivalence and congruence.
- Once two nodes are equivalent, their explanation never changes.
- With terms, `explain t u` returns an explanation exactly when `t = u` holds in every model of the equalities
  merged, and the merges in the explanation are enough to prove it.

The statements are at the top of [Lemmas.lean](LeanCongruenceClosure/Lemmas.lean),
[ExplainCC.lean](LeanCongruenceClosure/ExplainCC.lean) and
[ExplainTermCC.lean](LeanCongruenceClosure/ExplainTermCC.lean), and at the end of
[Term.lean](LeanCongruenceClosure/Term.lean). Time complexity isn't proved, and neither is `classes`.

## Performance

[bench/](bench/) compares this library with the original algorithm, on synthetic inputs of 10⁵ and 10⁶ nodes. Merging is
1.7-3.5x faster. With mostly queries, it is 1.2x slower at 10⁵ nodes and 1.4x faster at 10⁶.

## TODO

- **Flat hash table** instead of `Std.HashMap`. An unproved prototype, which also stored the lists of uses in arrays, was
  up to 1.6x faster at 10⁶ nodes, and no faster at 10⁵.
- **N-ary applications:** store `f a b` as one node instead of currying it, as many SMT solvers do (e.g. Z3, Yices 2 and
  OpenSMT).
- **Shorter explanations:** after merging `a b`, `b c`, `c d` and then `a d`, `explain a d` uses the first three merges
  instead of the last one (cf. [[2]](#references)). (Currently, explanations found by `explain` never
  change, so either that would have to change or we need a separate function)

## References

1. Robert Nieuwenhuis and Albert Oliveras. *Fast Congruence Closure and Extensions*. Information and Computation 205(4),
   2007. [doi:10.1016/j.ic.2006.08.009](https://doi.org/10.1016/j.ic.2006.08.009),
   [PDF](https://www.cs.upc.edu/~oliveras/IC.pdf)
2. Oliver Flatt, Samuel Coward, Max Willsey, Zachary Tatlock and Pavel Panchekha. *Small Proofs from Congruence
   Closure*. FMCAD 2022. [doi:10.34727/2022/isbn.978-3-85448-053-2_13](https://doi.org/10.34727/2022/isbn.978-3-85448-053-2_13),
   [arXiv:2209.03398](https://arxiv.org/abs/2209.03398)

## License

Apache 2.0, see [LICENSE](LICENSE).
