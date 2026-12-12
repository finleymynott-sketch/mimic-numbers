import Solution.Three

/-!
# Sharp percentages at two useful sample sizes

The three highest bins always contain at least 10/11 of the sample.
From one million observations onwards their share is at least 99.9982%.
Both constants are best possible, with unique equality cases.
-/

namespace Mimic.DecimalSeven

open Finset
variable {h N X a c : ℕ}

theorem fraction_bound (hn : 0 < N) (hs : a^9 < 7^4*c^9*N^4) :
    a * outside 3 N < c*N := by
  by_cases hz : outside 3 N = 0
  · have hc : 0 < c := Nat.pos_of_ne_zero (by intro h; simp [h] at hs)
    rw [hz, mul_zero]
    exact Nat.mul_pos hc hn
  have he : (a * outside 3 N)^9 < (c*N)^9 := calc
    _ = a^9 * outside 3 N^9 := by rw [mul_pow]
    _ < 7^4*c^9*N^4 * outside 3 N^9 := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = (c^9*N^4)*(7^4 * outside 3 N^9) := by ring
    _ ≤ (c^9*N^4)*N^5 := Nat.mul_le_mul_left _ (top_three N)
    _ = (c*N)^9 := by ring
  by_contra! h
  exact he.not_ge (Nat.pow_le_pow_left h 9)

theorem outside_le (hh : record 10 7 (7*N) ≤ h+3) (hx : last 10 7 h ≤ X) :
    outside 3 N ≤ ∑ i ∈ range (h+1), count 10 7 i X := by
  unfold outside
  dsimp only
  split
  · rw [sum_count (by decide) (by decide) (by decide),
        sum_count (by decide) (by decide) (by decide)]
    apply card_le_card
    intro n hn
    obtain ⟨_, j, hj, hf⟩ := mem_filter.mp hn
    have hb : By 10 7 h n := ⟨j, by omega, hf⟩
    have hl := le_last_of_hit (by decide : 1 < 10-7) ((by_iff_hit (by decide)).mp hb)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hl.trans hx)), hb⟩
  · exact Nat.zero_le _

theorem record_lower (hn : 0 < N) (hh : h ≤ record 10 7 (7*N)) :
    earliest 10 7 h ≤ 7*N :=
  ((earliest_mono (by decide : 7 < 10) (by decide)).monotone hh).trans
    (record_bounds (by decide) (by decide) (Nat.le_mul_of_pos_right _ hn)).1

theorem record_at (hn : 0 < N) (hl : earliest 10 7 h ≤ 7*N)
    (hu : 7*N < earliest 10 7 (h+1)) : record 10 7 (7*N) = h := by
  have hc := record_support (by decide : 7 < 10) (by decide)
    (Nat.le_mul_of_pos_right _ hn)
  have hs := support_iff (by decide : 7 < 10) (by decide) h (7*N) hl hu
  exact le_antisymm ((hs _).mp ((hc _).mpr le_rfl)) ((hc _).mp ((hs _).mpr le_rfl))

theorem outside_eleven : outside 3 11 = 1 := by
  simp only [outside, record_at (h := 3) (N := 11) (by decide)
    (by decide +kernel) (by decide +kernel), le_refl, if_true, Nat.sub_self]
  rw [sum_range_one, count_zero (by decide), if_pos (by decide)]

theorem share_all (hn : 0 < N) :
    11 * outside 3 N ≤ N ∧ (11 * outside 3 N = N ↔ N = 11) := by
  by_cases hR : 4 ≤ record 10 7 (7*N)
  · have hl := record_lower hn hR
    rw [show earliest 10 7 4 = 588 by decide +kernel] at hl
    have he := fraction_bound (a := 11) (c := 1) hn (lt_of_lt_of_le
      (by decide : 11^9 < 7^4*1^9*32^4) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
    omega
  by_cases hr : 3 ≤ record 10 7 (7*N)
  · have hl := record_lower hn hr
    rw [show earliest 10 7 3 = 77 by decide +kernel] at hl
    have he := outside_le (h := 0) (N := N) (X := 7) (by omega) (by decide)
    rw [sum_range_one, count_zero (by decide), if_pos (by decide)] at he
    by_cases hx : N = 11
    · simp [hx, outside_eleven]
    · omega
  · have he : outside 3 N = 0 := if_neg hr
    have : N ≠ 11 := by intro h; rw [h, outside_eleven] at he; contradiction
    omega

theorem outside_five (hl : 10000 ≤ 7*N) (hr : record 10 7 (7*N) = 5) :
    outside 3 N = 18 := by
  have ht (j : ℕ) (hj : last 10 7 j ≤ 10000) :
      count 10 7 j (7*N) = count 10 7 j 10000 := by
    rw [(saturation_iff (b := 10) (d := 7) (by decide) (by decide) j 10000).mpr hj]
    exact (saturation_iff (by decide) (by decide) j _).mpr (by omega)
  have h₀ := (ht 0 (by decide +kernel)).trans histogram.1
  have h₁ := (ht 1 (by decide +kernel)).trans histogram.2.1
  have h₂ := (ht 2 (by decide +kernel)).trans histogram.2.2.1
  simp only [outside, hr, if_pos (by decide : 3 ≤ 5), show 5-3 = 2 by decide,
    sum_range_succ, sum_range_zero, h₀, h₁, h₂]

theorem outside_million : outside 3 1000000 = 18 :=
  outside_five (by decide) (record_at (by decide) (by decide +kernel) (by decide +kernel))

theorem outside_six (hr : record 10 7 (7*N) ≤ 6) : outside 3 N ≤ 674 := by
  have hu := outside_le (h := 3) (N := N) (X := 70000) hr (by decide +kernel)
  have sums (a : ℕ → ℕ) (e0 : a 0 = 1) (e1 : a 1 = 2) (e2 : a 2 = 15) (e3 : a 3 = 656) :
      (∑ j ∈ range (3+1), a j) = 674 := by
    simp only [sum_range_succ, sum_range_zero, e0, e1, e2, e3]
  obtain ⟨h₀,h₁,h₂,h₃,_⟩ := ten_thousand_multiples
  exact hu.trans_eq (sums (fun j => count 10 7 j 70000) h₀ h₁ h₂ h₃)

theorem outside_small (hr : record 10 7 (7*N) ≤ 5) : outside 3 N ≤ 18 := by
  have hu := outside_le (h := 2) (N := N) (X := 10000) hr (by decide +kernel)
  have sums (a : ℕ → ℕ) (e0 : a 0 = 1) (e1 : a 1 = 2) (e2 : a 2 = 15) :
      (∑ j ∈ range (2+1), a j) = 18 := by
    simp only [sum_range_succ, sum_range_zero, e0, e1, e2]
  obtain ⟨h₀,h₁,h₂,_⟩ := histogram
  exact hu.trans_eq (sums (fun j => count 10 7 j 10000) h₀ h₁ h₂)

theorem after_million (hn : 1000000 < N) : 1000000 * outside 3 N < 18*N := by
  have hp : 0 < N := by omega
  by_cases hr : 7 ≤ record 10 7 (7*N)
  · have hl := record_lower hp hr
    have hk : 7*10000000000000 ≤ earliest 10 7 7 := by decide +kernel
    exact fraction_bound hp (lt_of_lt_of_le
      (by decide : 1000000^9 < 7^4*18^9*10000000000000^4)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
  by_cases hr' : 6 ≤ record 10 7 (7*N)
  · have hl := record_lower hp hr'
    rw [show earliest 10 7 6 = 289789899 by decide +kernel] at hl
    have hu := outside_six (N := N) (by omega)
    omega
  · have hu := outside_small (N := N) (by omega)
    omega

theorem share_million (hn : 1000000 ≤ N) :
    1000000 * outside 3 N ≤ 18*N ∧
      (1000000 * outside 3 N = 18*N ↔ N = 1000000) := by
  rcases hn.eq_or_lt with he | he
  · subst N
    rw [outside_million]
    decide
  · have h := after_million he
    exact ⟨h.le, iff_of_false h.ne he.ne'⟩

end Mimic.DecimalSeven
