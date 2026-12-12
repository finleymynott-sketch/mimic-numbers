import Solution.Cutoffs

/-!
# Effective concentration for multiples of seven in base ten

For every N the three highest bins miss at most (N^5/7^4)^(1/9)
observations. In contrast, infinitely often the two highest bins miss
more than N^(9/10). Both cardinal estimates use only integer powers.
-/

namespace Mimic.DecimalSeven
open Finset Filter Real
open scoped Topology

variable {h x y N : ℕ}

/-- A fixed separation on the log scale propagates backwards. -/
theorem propagate (hx : 0 < x) (hy : 0 < y)
    (he : 3^56 * readAt 10 3 x ^ 9 ≤ readAt 10 3 y ^ 5) :
    3^56 * x^9 ≤ y^5 := by
  let k := Nat.log 10 x
  let l := Nat.log 10 y
  have hxl : 10^k ≤ x := Nat.pow_log_le_self 10 hx.ne'
  have hxu : x < 10^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hyl : 10^l ≤ y := Nat.pow_log_le_self 10 hy.ne'
  have hyu : y < 10^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hl := read_pow_lower (by decide : 1 < 10) (by decide : 0 < 3) _ hxl
  have hu := read_pow_upper (by decide : 1 < 10) (by decide : 1 < 3) _ hyu
  have ht : readAt 10 3 y ≤ 3^(l+4) := calc
    _ ≤ 10 * 3^(l+1) := by omega
    _ ≤ 3^3 * 3^(l+1) := Nat.mul_le_mul_right _ (by decide)
    _ = _ := by rw [← pow_add, show 3+(l+1) = l+4 by omega]
  have hv : 3^(56+k*9) ≤ (3:ℕ)^((l+4)*5) := calc
    _ = 3^56 * (3^k)^9 := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ ≤ _ := he
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left ht _
  have hi : 56+k*9 ≤ (l+4)*5 := by
    by_contra! h
    exact hv.not_gt (Nat.pow_lt_pow_right (by decide) h)
  calc
    _ ≤ 10^27 * (10^(k+1))^9 :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hxu.le _)
    _ = 10^(27+(k+1)*9) := by rw [← pow_mul, ← pow_add]
    _ ≤ 10^(l*5) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ y^5 := by rw [pow_mul]; exact Nat.pow_le_pow_left hyl _

set_option maxRecDepth 16384 in
theorem initial_separation : 3^56 * last 10 7 10 ^ 9 ≤ earliest 10 7 13 ^ 5 := by
  decide +kernel

theorem separation_from_ten (hh : 10 ≤ h) :
    3^56 * last 10 7 h ^ 9 ≤ earliest 10 7 (h+3) ^ 5 := by
  induction h, hh using Nat.le_induction with
  | base => exact initial_separation
  | succ h _ ih =>
    apply propagate ((by decide : 0 < 7).trans_le (le_last ..))
    · exact (by decide : 0 < 2*7).trans_le
        (two_mul_le_earliest (by decide) (by decide) _)
    · rw [last_succ, earliest_succ]
      change 3^56 * readAt 10 3 (readAt 3 10 (last 10 7 h)) ^ 9 ≤
        readAt 10 3 (smallLift 10 3 (earliest 10 7 (h+3))) ^ 5
      rw [read_upper (by decide) (by decide), read_smallLift (by decide) (by decide)]
      exact ih

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem three_gap (h : ℕ) : last 10 7 h ^ 9 ≤ earliest 10 7 (h+3) ^ 5 := by
  by_cases hh : 10 ≤ h
  · exact (Nat.le_mul_of_pos_left _ (by decide)).trans (separation_from_ten hh)
  · interval_cases h <;> decide +kernel

/-- Number of observations outside the k highest bins. -/
def outside (k N : ℕ) :=
  let R := record 10 7 (7*N)
  if k ≤ R then ∑ j ∈ range (R-k+1), count 10 7 j (7*N) else 0

theorem top_three (N : ℕ) : 7^4 * outside 3 N ^ 9 ≤ N^5 := by
  by_cases hn : 0 < N
  · let R := record 10 7 (7*N)
    have hp : 7 ≤ 7*N := Nat.le_mul_of_pos_right _ hn
    have he : earliest 10 7 R ≤ 7*N := (record_bounds (by decide) (by decide) hp).1
    by_cases hr : 3 ≤ R
    · have hl : outside 3 N * 7 ≤ last 10 7 (R-3) := by
        change (if 3 ≤ R then _ else _) * 7 ≤ _
        rw [if_pos hr, sum_count (by decide) (by decide) (by decide)]
        exact (Nat.le_div_iff_mul_le (by decide : 0 < 7)).mp
          (byCount_le (by decide) (by decide) _ _)
      apply (Nat.mul_le_mul_left_iff (by decide : 0 < 7^5)).mp
      calc
        _ = (outside 3 N * 7)^9 := by ring
        _ ≤ _ := Nat.pow_le_pow_left hl _
        _ ≤ _ := three_gap (R-3)
        _ ≤ _ := by rw [Nat.sub_add_cancel hr, ← mul_pow]; exact Nat.pow_le_pow_left he _
    · have : outside 3 N = 0 := if_neg hr
      simp [this]
  · simp [show N = 0 by omega, outside, record]

theorem overlap (hh : 5 ≤ h) : earliest 10 7 (h+2) ≤ last 10 7 h := by
  induction h, hh using Nat.le_induction with
  | base => decide +kernel
  | succ h _ ih =>
    rw [earliest_succ, last_succ]
    apply smallLift_le (by decide) (by decide)
    rw [read_upper (by decide) (by decide)]
    exact ih

theorem branching_ratio : (9:ℝ)/10 < branchRatio 10 7 := by
  apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 10)
    (log_gap (b := 10) (d := 7) (by decide) (by decide))).mpr
  have hz := log_lt_log (by positivity : (0:ℝ)<10^9)
    (by norm_num : (10:ℝ)^9 < 3^19)
  rw [log_pow, log_pow] at hz
  norm_num at hz ⊢
  linarith

theorem abundant : ∀ᶠ h : ℕ in atTop, last 10 7 h ^ 9 < population 10 7 h ^ 10 := by
  have hq : 1 < 10-7 := by decide
  have hd : 10-7 ≤ 7 := by decide
  obtain ⟨c, hc⟩ := last_law hq hd
  have hr := rate_gt hq (by decide)
  let β := branchRatio 10 7
  have hl : Tendsto (fun h : ℕ =>
      10*(β*c - β*(c+2*radius 10 7)/rate 10 7 ^ (h/2)))
      atTop (𝓝 (10*(β*c))) := by
    simpa using (tendsto_const_nhds (x := (10:ℝ))).mul
      ((tendsto_const_nhds (x := β*c)).sub
        ((tendsto_const_nhds (x := β*(c+2*radius 10 7))).div_atTop (half_pow_atTop hr)))
  have hu := (tendsto_const_nhds (x := (9:ℝ))).mul hc.2.2
  have he : 9*c < 10*(β*c) := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by unfold β; linarith [branching_ratio]) hc.1
  filter_upwards [eventually_gt_atTop 0, hu.eventually_lt hl he] with h hh hg
  have hj := hg.trans_le (mul_le_mul_of_nonneg_left (mass_bounds hq hd hc hh).1
    (by norm_num : (0:ℝ) ≤ 10))
  unfold scaledMass at hj
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right
    (pow_pos (show 0 < rate 10 7 by linarith) _)] at hj
  have hu0 : 0 < last 10 7 h := lt_of_lt_of_le (by decide) (le_last ..)
  have hp0 := population_pos hq hd h
  have he' : (last 10 7 h : ℝ)^9 < (population 10 7 h : ℝ)^10 := by
    rw [← log_lt_log_iff (by positivity) (by positivity), log_pow, log_pow]
    norm_num
    exact hj
  exact_mod_cast he'

theorem top_two : ∃ᶠ N : ℕ in atTop, N^9 < outside 2 N ^ 10 := by
  apply frequently_atTop.mpr
  intro A
  obtain ⟨h, ha, hh⟩ := frequently_atTop.mp abundant.frequently (7*A+5)
  have hl : StrictMono (last 10 7) :=
    strictMono_nat_of_lt_succ fun j => by
      have := last_growth (b := 10) (d := 7) (by decide) (by decide) j
      omega
  have hu : h ≤ last 10 7 h := hl.id_le h
  obtain ⟨hp, N, hN⟩ := hit_valid (by decide : 0 < 7) (by decide)
    (last_first (b := 10) (d := 7) (by decide) (by decide) h).1
  have hX : 7 ≤ 7*N := by omega
  have hR := (record_support (by decide : 7 < 10) (by decide) hX (h+2)).mp
    ((count_pos_iff (by decide) (by decide) _ _).mpr ((overlap (by omega)).trans_eq hN))
  have hs : population 10 7 h ≤ outside 2 N := by
    rw [outside, if_pos (by omega : 2 ≤ record 10 7 (7*N)),
      ← (saturation_iff (by decide) (by decide) h (7*N)).mpr hN.le]
    exact single_le_sum (f := fun j => count 10 7 j (7*N))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  exact ⟨N, by omega, (Nat.pow_le_pow_left (by omega : N ≤ last 10 7 h) 9).trans_lt
    (hh.trans_le (Nat.pow_le_pow_left hs 10))⟩

end Mimic.DecimalSeven
