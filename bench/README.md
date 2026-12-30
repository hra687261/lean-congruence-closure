# `bench/`: benchmark

A separate Lake package that compares this library with the original algorithm of Nieuwenhuis and Oliveras: an array
of representatives, and the list of the nodes of each class.

```sh
taskset -c 2 lake exe bench 1000000 3   # bench [n] [rounds], defaults 10⁵ and 5
```

It also checks that all give the same answers, and the same as a brute-force closure on 200 small random inputs.

| Workload | Merges |
|---|---|
| random | random nodes |
| chain | `a = b`, with the chains `f (… (f a))` and `f (… (f b))` |
| grid | the `x`, then the `f`, with all applications `f x` |
| pairs | two classes of the same size at a time, for one `f` |
| queries | as random, then mostly `same` |
| `k` args | the arguments, for calls with `k` arguments |

## Results

Minimum times over two runs, in ms on one core, to add the nodes + to merge and query. Generating the inputs isn't timed.

- Merging is 1.7-3.5x faster than the original algorithm at n = 10⁵ and 10⁶, on all workloads but `queries`.
- `queries` is 1.2x slower at 10⁵, and 1.4x faster at 10⁶. The original algorithm only reads an array to answer `same`.
- Adding nodes takes 0.4-1x the time.

At n = 10⁶:

| | random | chain | grid | pairs | queries | 1 arg | 2 args | 4 args | 8 args |
|---|---|---|---|---|---|---|---|---|---|
| this library | 230 + 243 | 272 + 186 | 128 + 241 | 120 + 148 | 210 + 528 | 62 + 21 | 164 + 542 | 195 + 939 | 197 + 1047 |
| original | 306 + 574 | 276 + 315 | 268 + 802 | 124 + 414 | 326 + 751 | 150 + 52 | 316 + 1091 | 325 + 1671 | 297 + 1828 |

With explanations (`explain`, for `ExplainCC`), compared with `CC`: adding nodes takes up to 14% longer. Merging takes up to
21% longer at 10⁶, and at 10⁵ 34-47% longer on grid and pairs, 27% on 1 arg, and up to 13% on the others.

Inputs are synthetic. Treat differences under about 15% as ties.
