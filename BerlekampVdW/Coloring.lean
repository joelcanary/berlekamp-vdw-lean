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

public import Mathlib

/-!
# Berlekamp's two-colouring

For `p` prime, a two-colouring of `p * 2 ^ p` consecutive integers without a monochromatic arithmetic
progression of `p + 1` terms. The colour of `j` is `f (α ^ j)`, where `α` generates the multiplicative group of
the field with `2 ^ p` elements and `f` is a linear functional to the field with two elements, with `p` terms
recoloured at the two ends.

This follows the proof of Theorems 1 and 2 in E. R. Berlekamp, *A construction for partitions which avoid long
arithmetic progressions*, Canad. Math. Bull. 11 (1968), 409–414. His proof of Theorem 2 is written for odd
primes; here `p = 2` is included.
-/

public section

namespace BerlekampVdW

open Module

variable {p : ℕ}

/-- In the field with `2 ^ p` elements, `p` prime, every element other than `0` and `1` has degree `p` over
the field with two elements. This is where the primality of `p` is used. -/
lemma natDegree_minpoly (hp : p.Prime) (β : GaloisField 2 p) (h0 : β ≠ 0) (h1 : β ≠ 1) :
    (minpoly (ZMod 2) β).natDegree = p := by
  have hfin : finrank (ZMod 2) (GaloisField 2 p) = p := GaloisField.finrank 2 hp.ne_zero
  have hdvd : (minpoly (ZMod 2) β).natDegree ∣ p := by
    have := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := ZMod 2) β)
    rwa [hfin] at this
  rcases (Nat.dvd_prime hp).mp hdvd with h | h
  · exfalso
    obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).mp h
    fin_cases c
    · exact h0 (hc.symm.trans (map_zero _))
    · exact h1 (hc.symm.trans (map_one _))
  · exact h

/-- The powers `1, β, …, β ^ (p - 1)` are linearly independent. -/
lemma linInd (hp : p.Prime) (β : GaloisField 2 p) (h0 : β ≠ 0) (h1 : β ≠ 1) :
    LinearIndependent (ZMod 2) (fun i : Fin p => β ^ (i : ℕ)) := by
  have h := linearIndependent_pow (K := ZMod 2) β
  have hd := natDegree_minpoly hp β h0 h1
  exact h.comp (Fin.cast hd.symm) (Fin.cast_injective _)

/-- The powers `1, β, …, β^(p-1)` form a basis of the field with `2^p` elements over the field
with two elements, as soon as `β` is neither `0` nor `1`. -/
noncomputable def powBasis (hp : p.Prime) (β : GaloisField 2 p) (h0 : β ≠ 0) (h1 : β ≠ 1) :
    Basis (Fin p) (ZMod 2) (GaloisField 2 p) :=
  have : Nonempty (Fin p) := ⟨⟨0, hp.pos⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linInd hp β h0 h1)
    (by rw [Fintype.card_fin, GaloisField.finrank 2 hp.ne_zero])

lemma powBasis_apply (hp : p.Prime) (β : GaloisField 2 p) (h0 : β ≠ 0) (h1 : β ≠ 1) (i : Fin p) :
    powBasis hp β h0 h1 i = β ^ (i : ℕ) := by
  simp [powBasis]

/-- A linear functional that vanishes on `p` consecutive terms `γ * β ^ i` is zero. -/
lemma functional_eq_zero (hp : p.Prime) (f : GaloisField 2 p →ₗ[ZMod 2] ZMod 2)
    (β γ : GaloisField 2 p) (h0 : β ≠ 0) (h1 : β ≠ 1) (hγ : γ ≠ 0)
    (h : ∀ i < p, f (γ * β ^ i) = 0) : f = 0 := by
  have key : f ∘ₗ LinearMap.mulLeft (ZMod 2) γ = 0 := by
    refine (powBasis hp β h0 h1).ext fun i => ?_
    simpa [powBasis_apply] using h i i.2
  ext x
  have := LinearMap.congr_fun key (γ⁻¹ * x)
  simpa [mul_inv_cancel_left₀ hγ] using this

/-- The binary sequence behind the colouring: period `2^p - 1`, it starts with `p` ones, and along
a progression whose difference is not a multiple of the period it has neither `p` zeros in a row
nor `p + 1` ones in a row. -/
lemma exists_sequence (p : ℕ) (hp : p.Prime) : ∃ g : ℕ → ZMod 2,
    (∀ j < p, g j = 1) ∧ (∀ j, g (j + (2 ^ p - 1)) = g j) ∧
    (∀ a d, ¬ (2 ^ p - 1) ∣ d → ¬ ∀ i < p, g (a + i * d) = 0) ∧
    (∀ a d, ¬ (2 ^ p - 1) ∣ d → ¬ ∀ i ≤ p, g (a + i * d) = 1) := by
  classical
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 p)ˣ)
  have hord : orderOf u = 2 ^ p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units, GaloisField.card 2 p hp.ne_zero]
  have hM : 1 < 2 ^ p - 1 := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.two_le
    omega
  set α : GaloisField 2 p := (u : GaloisField 2 p) with hα
  have hα0 : α ≠ 0 := u.ne_zero
  have hpow1 : ∀ d, α ^ d = 1 ↔ (2 ^ p - 1) ∣ d := by
    intro d
    rw [← hord, orderOf_dvd_iff_pow_eq_one, hα, ← Units.val_pow_eq_pow_val, Units.val_eq_one]
  have hα1 : α ≠ 1 := by
    intro h
    have := (hpow1 1).mp (by simpa using h)
    have := Nat.le_of_dvd one_pos this
    omega
  let f : GaloisField 2 p →ₗ[ZMod 2] ZMod 2 :=
    (powBasis hp α hα0 hα1).constr (ZMod 2) (fun _ => (1 : ZMod 2))
  have hf : ∀ j < p, f (α ^ j) = 1 := by
    intro j hj
    have := (powBasis hp α hα0 hα1).constr_basis (ZMod 2) (fun _ => (1 : ZMod 2)) ⟨j, hj⟩
    rwa [powBasis_apply] at this
  have hfne : f ≠ 0 := by
    intro h
    have := hf 0 hp.pos
    simp [h] at this
  refine ⟨fun j => f (α ^ j), hf, ?_, ?_, ?_⟩
  · intro j
    simp only [pow_add, (hpow1 _).mpr dvd_rfl, mul_one]
  · intro a d hd h
    refine hfne (functional_eq_zero hp f (α ^ d) (α ^ a) (pow_ne_zero _ hα0)
      (fun h' => hd ((hpow1 d).mp h')) (pow_ne_zero _ hα0) fun i hi => ?_)
    have := h i hi
    simpa [pow_add, pow_mul, mul_comm i d] using this
  · intro a d hd h
    have hβ1 : α ^ d ≠ 1 := fun h' => hd ((hpow1 d).mp h')
    refine hfne (functional_eq_zero hp f (α ^ d) (α ^ a * (α ^ d - 1)) (pow_ne_zero _ hα0)
      hβ1 (mul_ne_zero (pow_ne_zero _ hα0) (sub_ne_zero.mpr hβ1)) fun i hi => ?_)
    have h1 := h i hi.le
    have h2 := h (i + 1) hi
    have : α ^ a * (α ^ d - 1) * (α ^ d) ^ i = α ^ (a + (i + 1) * d) - α ^ (a + i * d) := by
      ring
    simp only at h1 h2
    rw [this, map_sub, h1, h2, sub_self]

/-- **Berlekamp's colouring.** Take the sequence of `exists_sequence` on `0, …, p * 2 ^ p - 1` and recolour
`p` of its ones as zeros: the first `p / 2` terms and the last `p - p / 2`. This breaks the progressions whose
difference is the period, and creates no new one. For `p` prime there is a two-colouring of `0, …, p * 2^p - 1` with
no monochromatic progression of `p + 1` terms. -/
theorem exists_coloring (p : ℕ) (hp : p.Prime) : ∃ c : ℕ → ZMod 2,
    ∀ a d, 0 < d → a + p * d < p * 2 ^ p → ¬ ∃ x, ∀ i ≤ p, c (a + i * d) = x := by
  classical
  obtain ⟨g, g1, gper, gz, go⟩ := exists_sequence p hp
  have hp2 := hp.two_le
  obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ p - 1 := ⟨_, rfl⟩
  have hM1 : 1 < M := by
    have : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp2
    omega
  have hN : p * 2 ^ p = p * M + p := by
    have : 2 ^ p = M + 1 := by have := Nat.one_le_two_pow (n := p); omega
    rw [this]; ring
  rw [← hM] at gper gz go
  have hpM : p ≤ p * M := Nat.le_mul_of_pos_right _ (by omega)
  have gperk : ∀ k j, g (j + k * M) = g j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro j; rw [Nat.succ_mul, ← add_assoc, gper, ih]
  obtain ⟨h, hh⟩ : ∃ h, h = p / 2 := ⟨_, rfl⟩
  have hh1 : 2 * h ≤ p ∧ p ≤ 2 * h + 1 ∧ 1 ≤ h := by omega
  refine ⟨fun j => if j < h ∨ p * M + h ≤ j then 0 else g j, ?_⟩
  rintro a d hd hlt ⟨x, hx⟩
  rw [hN] at hlt
  have hpd : p ≤ p * d := Nat.le_mul_of_pos_right _ hd
  have mono : ∀ i j, i ≤ j → i * d ≤ j * d := fun i j hij => Nat.mul_le_mul_right d hij
  have hdM : d ≤ M := by
    by_contra hcon
    have : p * (M + 1) ≤ p * d := Nat.mul_le_mul_left p (by omega)
    rw [Nat.mul_add] at this
    omega
  have hdvd : M ∣ d → d = M := fun hm => le_antisymm hdM (Nat.le_of_dvd hd hm)
  have hx2 : x = 0 ∨ x = 1 := (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x
  rcases hx2 with rfl | rfl
  · -- colour `0`
    have hval : ∀ i ≤ p, ¬ (a + i * d < h ∨ p * M + h ≤ a + i * d) → g (a + i * d) = 0 := by
      intro i hi hn
      have := hx i hi
      simpa only [ite_eq_right hn] using this
    -- the inner terms are not recoloured
    have hin : ∀ i, 1 ≤ i → i < p → g (a + i * d) = 0 := by
      intro i hi1 hi
      refine hval i hi.le ?_
      have hid : d ≤ i * d := Nat.le_mul_of_pos_left _ hi1
      rintro (hA | hB)
      · have hex : ∃ j, h ≤ a + j * d := ⟨p, by omega⟩
        obtain ⟨j, hj, hjmin⟩ : ∃ j, h ≤ a + j * d ∧ ∀ k < j, a + k * d < h :=
          ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_le.mp (Nat.find_min hex hk)⟩
        have hjp : j ≤ p := by
          by_contra hc
          have := hjmin p (by omega)
          omega
        have hj0 : j ≠ 0 := by rintro rfl; omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have h3 := hjmin k (Nat.lt_succ_self k)
        have h4 : (k + 1) * d = k * d + d := Nat.succ_mul k d
        have h5 := hval (k + 1) hjp (by simp only [Nat.succ_eq_add_one] at *; omega)
        rw [g1 _ (by omega)] at h5
        exact one_ne_zero h5
      · have h6 : i * d + d ≤ p * d := by
          rw [← Nat.succ_mul]; exact mono _ _ hi
        have hex : ∃ j, p * M + h ≤ a + j * d := ⟨i, hB⟩
        obtain ⟨j, hj, hjmin⟩ : ∃ j, p * M + h ≤ a + j * d ∧ ∀ k < j, a + k * d < p * M + h :=
          ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_le.mp (Nat.find_min hex hk)⟩
        have hjp : j ≤ i := by
          by_contra hc
          have := hjmin i (by omega)
          omega
        have hj0 : j ≠ 0 := by rintro rfl; omega
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have h3 := hjmin k (Nat.lt_succ_self k)
        have h4 : (k + 1) * d = k * d + d := Nat.succ_mul k d
        simp only [Nat.succ_eq_add_one] at *
        have h5 := hval k (by omega) (by omega)
        obtain ⟨s, hs⟩ : ∃ s, a + k * d = s + p * M := ⟨a + k * d - p * M, by omega⟩
        rw [hs, gperk, g1 _ (by omega)] at h5
        exact one_ne_zero h5
    by_cases h0 : a < h
    · -- the first term was recoloured, so the last one was not
      have hlast : g (a + p * d) = 0 := by
        refine hval p le_rfl ?_
        rintro (hA | hB)
        · omega
        · have : p * d ≤ p * M := Nat.mul_le_mul_left p hdM
          omega
      by_cases hm : M ∣ d
      · have h7 := hin 1 le_rfl (by omega)
        rw [hdvd hm, gperk, g1 _ (by omega)] at h7
        exact one_ne_zero h7
      · refine gz (a + d) d hm fun i hi => ?_
        have h8 : a + d + i * d = a + (i + 1) * d := by ring
        rw [h8]
        rcases Nat.lt_or_ge (i + 1) p with h9 | h9
        · exact hin _ (by omega) h9
        · have : i + 1 = p := by omega
          rw [this]; exact hlast
    · have hfirst : g (a + 0 * d) = 0 := hval 0 (by omega) (by omega)
      by_cases hm : M ∣ d
      · rw [hdvd hm] at hlt
        rw [g1 _ (by omega)] at hfirst
        exact one_ne_zero hfirst
      · refine gz a d hm fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | h9
        · exact hfirst
        · exact hin i h9 hi
  · -- colour `1`
    have hval : ∀ i ≤ p, ¬ (a + i * d < h ∨ p * M + h ≤ a + i * d) ∧ g (a + i * d) = 1 := by
      intro i hi
      have := hx i hi
      by_cases hn : (a + i * d < h ∨ p * M + h ≤ a + i * d)
      · simp only [ite_eq_left hn] at this
        exact absurd this.symm one_ne_zero
      · exact ⟨hn, by simpa only [ite_eq_right hn] using this⟩
    by_cases hm : M ∣ d
    · have h1 := (hval 0 (by omega)).1
      have h2 := (hval p le_rfl).1
      rw [hdvd hm] at h2
      omega
    · exact go a d hm fun i hi => (hval i hi).2

end BerlekampVdW
