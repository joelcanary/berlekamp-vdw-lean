# Berlekamp's lower bound for van der Waerden numbers, in Lean 4

`W(k)` is the least `N` such that every two-colouring of `{1, …, N}` has a monochromatic arithmetic progression of `k`
terms. Berlekamp proved in 1968 that

$$W(p+1) > p\cdot 2^p \qquad\text{for every prime } p.$$

This project proves it in Lean 4 with Mathlib.

| Theorem | Statement |
|---|---|
| `Erdos138.mul_two_pow_lt_W` | `p * 2 ^ p < W (p + 1)` for `p` prime, as Berlekamp states it |
| `Erdos138.erdos_138.variants.prime` | the same with `≤`, as [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) states it |
| `Erdos138.monoAP_guarantee_set_nonempty` | van der Waerden's theorem: the numbers `W` exist, for any number of colours |

The three use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

Registered in Palomar as [PALOMAR-2026-12-20-000073](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000073)
(commit `fb66213c`, Lean and Mathlib 4.35.0).

## The proof

Let `α` generate the multiplicative group of the field with `2^p` elements, and let `f` be the linear functional to the
field with two elements that is `1` on `1, α, …, α^(p-1)`. Colour `j` with `f(α^j)`. The sequence has period `2^p - 1`.

Take a progression whose difference `d` is not a multiple of the period. Then `β = α^d` is neither `0` nor `1`, and since
`p` is prime, `1, β, …, β^(p-1)` is a basis. So `p` zeros in a row along the progression would make `f` zero, and `p + 1`
ones in a row would give `p` zeros in a row for the differences, which is again impossible.

That covers `p(2^p - 1)` integers. To reach `p·2^p`, the only new danger is a progression whose difference is exactly the
period, and it starts at one of the first `p` terms, which are ones. Recolouring the first `⌊p/2⌋` terms and the last
`⌈p/2⌉` as zeros breaks all of them, and the ones left next to each end stop any new progression of zeros.

For `p = 2` this gives `01011010`, and `W(3) = 9`.

## What it does not do

The mathematics is Berlekamp's; only the formalization is new, as far as we could find. His Theorem 1, for more colours,
is not here. For large `k` much stronger lower bounds are known.

## Files

| Path | What |
|---|---|
| `Challenge.lean` | the three statements, with the definitions they use |
| `Solution.lean` | the same statements, proved |
| `BerlekampVdW/Defs.lean` | definitions, copied from Formal Conjectures |
| `BerlekampVdW/Coloring.lean` | the colouring and why it has no long progression |
| `BerlekampVdW/VanDerWaerden.lean` | van der Waerden's theorem and the bound for `W` |

## Build

```sh
lake exe cache get
lake build
```

## Credits and license

The definitions and two of the statements come from Formal Conjectures (Apache License 2.0). The rest was written with
Claude Code (Claude Opus 5.5); `formalization.yaml` gives the details. License: Apache 2.0.

E. R. Berlekamp, *A construction for partitions which avoid long arithmetic progressions*, Canad. Math. Bull. 11 (1968),
409–414, [doi:10.4153/CMB-1968-047-7](https://doi.org/10.4153/CMB-1968-047-7).
