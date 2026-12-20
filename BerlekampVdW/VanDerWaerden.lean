/-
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

public import BerlekampVdW.Defs
public import BerlekampVdW.Coloring

/-!
# Van der Waerden's theorem and Berlekamp's lower bound
-/

public section

namespace Erdos138

/-- **Van der Waerden's theorem**: some `N` guarantees a monochromatic progression of length `k` in every
`r`-colouring of `{1, ..., N}`. Without it the infimum in `monoAPNumber` could be the infimum of the empty
set, which is `0` in Lean. Proved from the Hales–Jewett theorem of Mathlib. -/
theorem monoAP_guarantee_set_nonempty (r k) : (monoAP_guarantee_set r k).Nonempty := by
  classical
  obtain ⟨ι, _, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  refine ⟨1 + Fintype.card ι * k, fun col => ?_⟩
  have hmem : ∀ v : ι → Fin k, 1 + ∑ i, (v i : ℕ) ∈ Finset.Icc 1 (1 + Fintype.card ι * k) := by
    intro v
    have : ∑ i, (v i : ℕ) ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ => (v i).2.le
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    simp only [Finset.mem_Icc]
    omega
  obtain ⟨l, c, hl⟩ := hι fun v => col ⟨_, hmem v⟩
  let P : Fin k → Finset.Icc 1 (1 + Fintype.card ι * k) := fun x => ⟨_, hmem (l x)⟩
  let a : ℕ := 1 + ∑ i, (l.idxFun i).elim 0 (fun y => (y : ℕ))
  let d : ℕ := ∑ i, if l.idxFun i = none then 1 else 0
  have hP : ∀ x : Fin k, (P x : ℕ) = a + (x : ℕ) * d := by
    intro x
    change 1 + ∑ i, ((l x i : Fin k) : ℕ) = _
    simp only [a, d, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : l.idxFun i <;> simp [h]
  have hd : 0 < d := by
    obtain ⟨i, hi⟩ := l.proper
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp [hi]⟩
  have hinj : Function.Injective fun x : Fin k => (P x : ℕ) := by
    intro x y hxy
    simp only [hP] at hxy
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hd (by omega))
  refine ⟨c, Set.range P, ⟨a, d, ?_, ?_⟩, ?_⟩
  · rw [← Set.range_comp]
    exact (ENat.card_congr (Equiv.ofInjective _ hinj).symm).trans (by simp)
  · ext n
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, hP, smul_eq_mul,
      Set.mem_ofPred_eq, Nat.cast_lt, exists_prop]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, x.2, hx⟩, fun ⟨m, hm, hx⟩ => ⟨⟨m, hm⟩, hx⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact hl x

/-- **Berlekamp's theorem** (1968, Theorem 2): `W(p + 1) > p * 2 ^ p` for every prime `p`. -/
theorem mul_two_pow_lt_W (p : ℕ) (hp : p.Prime) : p * 2 ^ p < W (p + 1) := by
  by_contra hcon
  have hmem : W (p + 1) ∈ monoAP_guarantee_set 2 (p + 1) :=
    Nat.sInf_mem (monoAP_guarantee_set_nonempty 2 (p + 1))
  obtain ⟨col, hcol⟩ := BerlekampVdW.exists_coloring p hp
  obtain ⟨x, ap, ⟨a, d, hcard, hset⟩, hmono⟩ := hmem fun m => col (m.1 - 1)
  have hterm : ∀ i ≤ p, ∃ m ∈ ap, (m : ℕ) = a + i * d := by
    intro i hi
    have : a + i * d ∈ ((·.1) '' ap : Set ℕ) := by
      rw [hset]
      exact ⟨i, by exact_mod_cast Nat.lt_succ_of_le hi, by simp⟩
    obtain ⟨m, hm, hme⟩ := this
    exact ⟨m, hm, hme⟩
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exfalso
      have hsub : ((·.1) '' ap : Set ℕ) ⊆ {a} := by
        rw [hset]; rintro _ ⟨n, _, rfl⟩; simp
      have h1 : ENat.card ((·.1) '' ap : Set ℕ) ≤ 1 := by
        have := Set.encard_le_encard hsub
        rwa [Set.encard_singleton] at this
      rw [hcard] at h1
      have h2 : p + 1 ≤ 1 := by exact_mod_cast h1
      have := hp.pos
      omega
    · exact h
  obtain ⟨m0, -, hm0⟩ := hterm 0 (Nat.zero_le _)
  obtain ⟨mp, -, hmp⟩ := hterm p le_rfl
  have ha := Finset.mem_Icc.mp m0.2
  have hb := Finset.mem_Icc.mp mp.2
  refine hcol (a - 1) d hd (by omega) ⟨x, fun i hi => ?_⟩
  obtain ⟨m, hm, hme⟩ := hterm i hi
  have h3 := hmono m hm
  have h4 : (m : ℕ) - 1 = a - 1 + i * d := by omega
  rw [← h4]
  exact h3

/-- Berlekamp's bound as Formal Conjectures states it, with `≤`. -/
theorem erdos_138.variants.prime (p : ℕ) (hp : p.Prime) : p * (2 ^ p) ≤ W (p + 1) :=
  (mul_two_pow_lt_W p hp).le

end Erdos138
