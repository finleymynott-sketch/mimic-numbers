import Solution.Population

/-!
# Concentration near the largest height in a prefix

For each r ≥ 1, a fixed number w of bins at the top contain all but at
most N^(1/r) of the first N multiples. This applies even when those bins
move with the cutoff. Throughout this file the new radix is at least two
except in the theorems determining the maximum itself.
-/

namespace Mimic

open Finset Real Filter
open scoped Topology

variable {b d h X : ℕ}

/-- The record height below an inclusive cutoff, or zero for an empty sample. -/
def record (b d X : ℕ) : ℕ := Nat.findGreatest (fun j => earliest b d j ≤ X) X

theorem record_bounds (hd : d < b) (hqd : b - d ≤ d) (hX : d ≤ X) :
    earliest b d (record b d X) ≤ X ∧ X < earliest b d (record b d X + 1) := by
  have hmono := earliest_mono hd hqd
  constructor
  · exact Nat.findGreatest_spec (P := fun j => earliest b d j ≤ X)
      (Nat.zero_le X) (by simpa using hX)
  · by_contra! hx
    have hm : record b d X + 1 ≤ X := (hmono.id_le _).trans hx
    exact Nat.findGreatest_is_greatest (P := fun j => earliest b d j ≤ X)
      (Nat.lt_succ_self _) hm hx

theorem record_support (hd : d < b) (hqd : b - d ≤ d) (hX : d ≤ X) (h : ℕ) :
    0 < count b d h X ↔ h ≤ record b d X :=
  support_iff hd hqd _ _ (record_bounds hd hqd hX).1 (record_bounds hd hqd hX).2 h

theorem record_diverges (hd : d < b) (hqd : b - d ≤ d) :
    Tendsto (record b d) atTop atTop := by
  apply tendsto_atTop.mpr
  intro h
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop (earliest b d h)] with X hX he
  exact (record_support hd hqd hX h).mp ((count_pos_iff hd hqd h X).mpr he)

theorem separation (hq : 1 < b - d) (hqd : b - d ≤ d) (r : ℕ) :
    ∃ w : ℕ, 0 < w ∧ ∀ h j : ℕ, h + w ≤ j → last b d h ^ r ≤ earliest b d j := by
  have hd : 0 < d := by omega
  obtain ⟨A, B, hA, hB, he⟩ := height_envelope hq hqd
  have hr := rate_gt hq hd
  have hr₀ : 0 < rate b d := by linarith
  obtain ⟨w, hw⟩ := pow_unbounded_of_one_lt ((r : ℝ) * B / A) hr
  have hfac : r * B ≤ A * rate b d ^ w := by
    rw [mul_comm A]
    exact ((div_lt_iff₀ hA).mp hw).le
  refine ⟨w + 1, by omega, ?_⟩
  intro h j hj
  have hl := (he h _ (last_first hq hqd h)).2
  have hu := (he j _ (earliest_first (by omega) hqd j)).1
  have hp := hd.trans_le (le_last b d h)
  have hs := (hit_valid hd (by omega) (earliest_first (by omega) hqd j).1).1
  have hi : (last b d h : ℝ) ^ r ≤ earliest b d j := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_pow]
    calc
      _ ≤ (r : ℝ) * (B * rate b d ^ h) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (r : ℝ) * B * rate b d ^ h := (mul_assoc ..).symm
      _ ≤ A * rate b d ^ w * rate b d ^ h := mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = A * rate b d ^ (w + h) := by rw [pow_add, mul_assoc]
      _ ≤ A * rate b d ^ j :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le (by omega)) hA.le
      _ ≤ _ := hu
  exact_mod_cast hi

theorem byCount_le (hq : 1 < b - d) (hd : 0 < d) (X h : ℕ) :
    byCount b d h X ≤ last b d h / d := by
  rw [← multiples_card hd, byCount]
  apply card_le_card
  intro n hn
  have hf := (mem_filter.mp hn).2
  have he := le_last_of_hit hq ((by_iff_hit (by omega)).mp hf)
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr he), by_valid hd (by omega) hf⟩

/-- A moving, distributional tail bound. For a sample of N = floor(X/d)
multiples, any prefix of bins ending w or more below the record has total
mass at most N^(1/r). The conclusion uses only natural number arithmetic. -/
theorem concentration (hq : 1 < b - d) (hqd : b - d ≤ d) {r : ℕ} (hr : 0 < r) :
    ∃ w : ℕ, 0 < w ∧ ∀ X : ℕ, d ≤ X → ∀ h : ℕ, h + w ≤ record b d X →
      (∑ j ∈ range (h + 1), count b d j X) ^ r ≤ X / d := by
  obtain ⟨w, hw, hs⟩ := separation hq hqd r
  have hd : 0 < d := by omega
  refine ⟨w, hw, ?_⟩
  intro X hX h hh
  rw [sum_count (by omega) hd (by omega), Nat.le_div_iff_mul_le hd]
  calc
    _ ≤ byCount b d h X ^ r * d ^ r := Nat.mul_le_mul_left _ (Nat.le_self_pow hr.ne' _)
    _ = (byCount b d h X * d) ^ r := (Nat.mul_pow ..).symm
    _ ≤ last b d h ^ r :=
      Nat.pow_le_pow_left ((Nat.le_div_iff_mul_le hd).mp (byCount_le hq hd X h)) r
    _ ≤ earliest b d (record b d X) := hs _ _ hh
    _ ≤ X := (record_bounds (by omega) hqd hX).1

end Mimic
