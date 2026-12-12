import Solution.Cluster
import Solution.DigitSum.Limits

/-!
# Every intermediate exponent is attained along a subsequence

The count is monotone, so the logarithmic ratio cannot have a large
downward jump at a late index. At height two it follows that the set
of subsequential limits fills a closed interval.
-/

namespace Mimic.DigitSum
open Real Filter Finset
open scoped Topology

variable {d h N : ℕ} {r ε : ℝ}

theorem slow_drop (d h : ℕ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ratio d h n < ratio d h (n+1) + ε := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (log 2)
  filter_upwards [eventually_gt_atTop 1, ht.eventually_lt_const hε] with n hn he
  have h0 : 0 < log (n : ℝ) := log_pos (by exact_mod_cast hn)
  have h1 : 0 < log (↑(n+1) : ℝ) := log_pos (by exact_mod_cast show 1 < n+1 by omega)
  have he' := (div_lt_iff₀ h0).mp he
  have hm := log_nat_mono (count_mono d h (Nat.le_succ n))
  have hl := log_nat_mono (show n+1 ≤ 2*n by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at hl
  have hmul : ratio d h (n+1) * log (↑(n+1) : ℝ) =
      log (count (d+1) d h (n+1) : ℝ) := div_mul_cancel₀ _ h1.ne'
  have h2 := mul_le_mul_of_nonneg_left hl (ratio_nonneg d h (n+1))
  have h3 := mul_le_mul_of_nonneg_right (ratio_le d h (n+1)) (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  apply (div_lt_iff₀ h0).mpr
  linarith only [hm, hmul, h2, h3, he']

theorem spectrum (hd : 0 < d) (r : ℝ) :
    MapClusterPt r atTop (ratio d 2) ↔ exponent d ≤ r ∧ r ≤ 1 := by
  rw [← lower_two_exponent hd, ← upper_exponent hd (show 0 < 1 by decide)]
  exact cluster_interval (lower_bounded d 2) (upper_bounded d 2) (slow_drop d 2) r

theorem subsequence (hd : 0 < d) (hl : exponent d ≤ r) (hu : r ≤ 1) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (ratio d 2 ∘ ψ) atTop (𝓝 r) :=
  ((spectrum hd r).mpr ⟨hl, hu⟩).tendsto_subseq

/-- For binary digits the minimum is attained at z=1/2. -/
theorem binary_exponent : exponent 1 = log (27/4) / (3 * log 2) := by
  have hc (z : ℝ) (hz : 0 < z) : cost 1 z = log ((1+z)^3 / z) := by
    rw [log_div (by positivity) hz.ne', log_pow]
    norm_num [cost, width, target, poly, sum_range_succ]
  have he : slopeRate 1 = log (27/4) := by
    apply le_antisymm
    · refine (rate_le_cost (d := 1) (by decide) (by norm_num : (0:ℝ) < 1/2)).trans_eq ?_
      rw [hc _ (by norm_num)]
      norm_num
    · apply le_csInf
      · exact ⟨cost 1 1, 1, one_pos, rfl⟩
      · rintro _ ⟨z, hz, rfl⟩
        rw [hc z hz]
        apply log_le_log (by norm_num)
        rw [le_div_iff₀ hz]
        nlinarith [mul_nonneg (sq_nonneg (2*z-1)) (show 0 ≤ z+4 by linarith)]
  rw [exponent, he]
  norm_num [width]

end Mimic.DigitSum
