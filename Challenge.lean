/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Joel Cruz Cabrera.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib

/-!
# Berlekamp's lower bound for van der Waerden numbers

`W(k)` is the least `N` such that every two-colouring of `{1, ..., N}` has a monochromatic arithmetic
progression of `k` terms. Berlekamp (1968) proved `W(p + 1) > p * 2 ^ p` for `p` prime.

The definitions and the statements `monoAP_guarantee_set_nonempty` and `erdos_138.variants.prime` are copied
from `FormalConjectures/ErdosProblems/138.lean` and `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`
of google-deepmind/formal-conjectures, with their bodies unchanged. `mul_two_pow_lt_W` is the strict inequality
that Berlekamp states.

*References:*
- E. R. Berlekamp, *A construction for partitions which avoid long arithmetic progressions*,
  Canad. Math. Bull. 11 (1968), 409–414, https://doi.org/10.4153/CMB-1968-047-7
- https://www.erdosproblems.com/138
-/

@[expose] public section

/--
A set $S$ is an arithmetic progression of length $l$ with first term $a$ and difference $d$
if $S = \{a, a + d, ..., a + (l - 1)d\}$, if $l$ is finite, else $S = \{a, a + d, a + 2d, ...\}$.
This can be written as `s.IsAPOfLengthWith l a d`, where `l : ℕ∞` may take the infinite
value `⊤`.
-/
def Set.IsAPOfLengthWith {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/--
The predicate that a set `s` is an arithmetic progression of length `l` (possibly infinite).
This predicate does not assert a specific value for the first term or the difference of the
arithmetic progression.
-/
def Set.IsAPOfLength {α : Type*} [AddCommMonoid α] (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- Some colour class of `coloring` contains an arithmetic progression of length `k`. -/
def ContainsMonoAPofLength {α : Type*} [AddCommMonoid α] {κ : Type} [Finite κ] {M : Set α}
    (coloring : M → κ) (k : ℕ) : Prop :=
  ∃ c : κ, ∃ ap : Set M, ((·.1) '' ap).IsAPOfLength k ∧
    ∀ m ∈ ap, coloring m = c

namespace Erdos138

/--
The set of natural numbers that guarantee a monochromatic arithmetic progression.

A number `N` belongs to this set if, for a given number of colors `r` and an arithmetic
progression length `k`, any `r`-coloring of the integers `{1, ..., N}` must contain a
monochromatic arithmetic progression of length `k`.
-/
def monoAP_guarantee_set (r k : ℕ) : Set ℕ :=
  { N | ∀ coloring : Finset.Icc 1 N → Fin r, ContainsMonoAPofLength coloring k}

/--
The **van der Waerden number**, is the smallest integer `N` such that any `r`-coloring of
`{1, ..., N}` is guaranteed to contain a monochromatic arithmetic progression of
length `k`. It is defined as the infimum of the (non-empty) set of all such numbers `N`.
-/
noncomputable def monoAPNumber (r k : ℕ) : ℕ := sInf (monoAP_guarantee_set r k)

/--
An abbreviation for the van der Waerden number for 2 colors, commonly written as `W(k)`.
This represents the smallest integer `N` such that any 2-coloring of `{1, ..., N}`
must contain a monochromatic arithmetic progression of length `k`.
-/
noncomputable abbrev W : ℕ → ℕ := monoAPNumber 2

/-- **Van der Waerden's theorem**: some `N` guarantees a monochromatic progression of length `k` in every
`r`-colouring of `{1, ..., N}`. Without it the infimum in `monoAPNumber` could be the infimum of the empty
set, which is `0` in Lean. -/
theorem monoAP_guarantee_set_nonempty (r k) : (monoAP_guarantee_set r k).Nonempty := by
  sorry

/-- **Berlekamp's theorem** (1968, Theorem 2): `W(p + 1) > p * 2 ^ p` for every prime `p`. -/
theorem mul_two_pow_lt_W (p : ℕ) (hp : p.Prime) : p * 2 ^ p < W (p + 1) := by
  sorry

/-- Berlekamp's bound as Formal Conjectures states it, with `≤`. -/
theorem erdos_138.variants.prime (p : ℕ) (hp : p.Prime) : p * (2 ^ p) ≤ W (p + 1) := by
  sorry

end Erdos138
