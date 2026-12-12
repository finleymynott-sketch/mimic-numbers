import Solution.DigitConcentration

/-!
# A uniform exponential tail relative to the record

For every active base and divisor, *including the ordinary digit sum*,
there is a constant C such that at most a fraction 2^(-k) of any N
consecutive multiples have height at most record(dN) − C − 5k.
The reference record is always that of the first N multiples.
-/

namespace Mimic

open Finset Smoothing

variable {b d h N : ℕ}

theorem earliest_exp (hd : d < b) (hqd : b-d ≤ d) (j : ℕ) :
    2^j + (b-1) ≤ earliest b d (j+1) := by
  have hb : 1 < b := by omega
  have hp : 0 < b-d := by omega
  have hstep (n : ℕ) : 2 * step b d n ≤ n + (b-1) := by
    have hx := Nat.mod_add_div n b
    have hm := Nat.mod_lt n (by omega : 0 < b)
    have hw := Nat.mul_le_mul (show 2 * (b-d) ≤ b by omega)
      (read_le (Nat.sub_le b d) (n/b))
    rw [mul_assoc] at hw
    rw [step, read_split hb, mul_add]
    omega
  induction j with
  | zero => simp; omega
  | succ j ih =>
    have hh := hstep (earliest b d (j+2))
    rw [earliest_succ, step, read_smallLift hp (by omega), ← earliest_succ] at hh
    rw [pow_succ', show j+1+1 = j+2 by omega]
    omega

/-- The digit sum needs a different proof because none of its positive
height bins ever saturates. -/
theorem digit_sum_tail (hb : 1 < b) (hq : b-d = 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ h k N : ℕ, earliest b d (h+C+5*k) ≤ N →
      ∀ x, avg N (flag b d h) x ≤ 1/(2:ℝ)^k := by
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (max ((2*b+1)*5*d) 7) (by decide : 1 < (2 : ℕ))
  refine ⟨5*c+1, by omega, ?_⟩
  intro h k N hN x
  let w := 5*(c+k)+1
  have hp : 2^c ≤ 2^(c+k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hs : (2*b+1)*5*d ≤ 2^(c+k) := by omega
  have he : (2^(c+k))^5 ≤ earliest b d w := by
    rw [← pow_mul, mul_comm (c+k) 5]
    exact (Nat.le_add_right ..).trans
      (earliest_exp (show d < b by omega) (by omega) (5*(c+k)))
  rw [show h+(5*c+1)+5*k = h+w by unfold w; omega] at hN
  apply (digit_sum_tight_at hb hq (by unfold w; omega) hs he h N hN x).trans
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact mul_le_mul_of_nonneg_right
    (show (7 : ℝ) ≤ 2^c by exact_mod_cast (show 7 ≤ 2^c by omega)) (by positivity)

theorem finite_sum_tail (hq : 1 < b-d) (h N x : ℕ) :
    ∑ i ∈ range N, flag b d h (x+i) ≤ (last b d h : ℝ) + 1 := by
  let L := last b d h
  calc
    _ ≤ ∑ i ∈ range N, if i < L + 1 then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro i _
      split
      · exact (flag_bounds ..).2
      · rename_i hi
        have hf : ¬ By b d h (x+i) := by
          intro hh
          have ht : x+i ≤ L := le_last_of_hit hq ((by_iff_hit (by omega)).mp hh)
          omega
        exact le_of_eq (if_neg hf)
    _ = ((range N).filter (fun i => i < L + 1)).card := sum_boole _ _
    _ ≤ ((L+1 : ℕ) : ℝ) := by
      apply Nat.cast_le.mpr
      have hs : ((range N).filter (fun i => i < L + 1)) ⊆ range (L+1) :=
        fun _ hi => mem_range.mpr (mem_filter.mp hi).2
      simpa using card_le_card hs
    _ = _ := by simp [L]

/-- The corresponding estimate for all radices at least two. -/
theorem finite_tail (hq : 1 < b-d) (hqd : b-d ≤ d) :
    ∃ C : ℕ, 0 < C ∧ ∀ h k N : ℕ, earliest b d (h+C+5*k) ≤ N →
      ∀ x, avg N (flag b d h) x ≤ 1/(2:ℝ)^k := by
  obtain ⟨w, _, hw⟩ := separation hq hqd 2
  have hd : d < b := by omega
  have hm : StrictMono (last b d) :=
    strictMono_nat_of_lt_succ fun h => by have := last_growth hq hqd h; omega
  refine ⟨w+1, by omega, ?_⟩
  intro h k N hN x
  let j := h+k+1
  have hl : last b d h + 1 ≤ last b d j := hm (by unfold j; omega)
  have hp : 2^k ≤ last b d j := calc
    _ ≤ earliest b d (k+1) :=
      (Nat.le_add_right ..).trans (earliest_exp hd hqd k)
    _ ≤ last b d (k+1) := earliest_le_of_first hd hqd (last_first hq hqd _)
    _ ≤ _ := hm.monotone (by unfold j; omega)
  have hs : (last b d h + 1)*2^k ≤ N := by
    have hh := hw j (h+(w+1)+5*k) (by unfold j; omega)
    rw [sq] at hh
    exact (Nat.mul_le_mul hl hp).trans (hh.trans hN)
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hs)
  rw [avg, div_le_div_iff₀ hn (by positivity), one_mul]
  exact (mul_le_mul_of_nonneg_right (finite_sum_tail hq h N x) (by positivity)).trans
    (by exact_mod_cast hs)

theorem all_tail (hd : d < b) (hqd : b-d ≤ d) :
    ∃ C : ℕ, 0 < C ∧ ∀ h k N : ℕ, earliest b d (h+C+5*k) ≤ N →
      ∀ x, avg N (flag b d h) x ≤ 1/(2:ℝ)^k := by
  by_cases hq : b-d = 1
  · exact digit_sum_tail (by omega) hq
  · exact finite_tail (by omega) hqd

/-- **Exponential tail law**. The offset is independent of the sample
size, the chosen height and even the starting point of the interval. -/
theorem record_tail (hd : d < b) (hqd : b-d ≤ d) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ x h k : ℕ,
      h+C+5*k ≤ record b d (d*N) → 2^k * window b d h x N ≤ N := by
  have hp : 0 < d := by omega
  obtain ⟨C, hC, ht⟩ := all_tail hd hqd
  refine ⟨C+5*d, by omega, ?_⟩
  intro N hN x h k hh
  have hu : earliest b d (h+C+5*(k+d)) ≤ d*N :=
    ((earliest_mono hd hqd).monotone (by omega : h+C+5*(k+d) ≤ record b d (d*N))).trans
      (record_bounds hd hqd (Nat.le_mul_of_pos_right _ hN)).1
  have hf := (avg_bound (Nat.mul_pos hp hN) _).mp (ht h (k+d) (d*N) hu (d*(x+1)))
  have hs : (window b d h x N : ℝ) ≤ 1 / (2:ℝ)^(k+d) * ↑(d*N) := by
    simpa only [window, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, flag]
      using (sum_multiples_le (f := flag b d h) (fun _ => (flag_bounds ..).1) hp N x).trans hf
  rw [div_mul_eq_mul_div, one_mul, Nat.cast_mul, pow_add, le_div_iff₀ (by positivity),
    ← mul_assoc] at hs
  have hg : (d : ℝ) ≤ 2^d := by exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
  have hl := hs.trans (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg N))
  rw [mul_comm ((2:ℝ)^d)] at hl
  have hr := le_of_mul_le_mul_right hl (by positivity : (0:ℝ) < 2^d)
  rw [mul_comm] at hr
  exact_mod_cast hr

/-- The exact empirical CDF of the first N multiples. -/
theorem window_prefix (hd : d < b) (hqd : b-d ≤ d) (N h : ℕ) :
    window b d h 0 N = ∑ j ∈ range (h+1), count b d j (d*N) := by
  have hp : 0 < d := by omega
  rw [sum_count (by omega) hp hd.le, byCount, window]
  apply card_bij (fun i _ => d*(0+1+i))
  · intro i hi
    obtain ⟨hx, hh⟩ := mem_filter.mp hi
    have hl := mem_range.mp hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr
      (Nat.mul_le_mul_left d (by omega))), hh⟩
  · intro i _ j _ he
    exact Nat.add_left_cancel (Nat.mul_left_cancel hp he)
  · intro n hn
    obtain ⟨hx, hh⟩ := mem_filter.mp hn
    obtain ⟨hpos, k, rfl⟩ := by_valid hp hd.le hh
    have hk := (Nat.mul_le_mul_left_iff hp).mp (Nat.le_of_lt_succ (mem_range.mp hx))
    cases k with
    | zero => simp at hpos
    | succ k =>
      have he : 0+1+k = k+1 := by omega
      exact ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, by rwa [he]⟩, by rw [he]⟩

theorem histogram_tail (hd : d < b) (hqd : b-d ≤ d) :
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ h k : ℕ,
      h+C+5*k ≤ record b d (d*N) →
      2^k * (∑ j ∈ range (h+1), count b d j (d*N)) ≤ N := by
  obtain ⟨C, hc, ht⟩ := record_tail hd hqd
  exact ⟨C, hc, fun N hN h k hh => by rw [← window_prefix hd hqd]; exact ht N hN 0 h k hh⟩

end Mimic
