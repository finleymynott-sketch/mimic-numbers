import Solution.Tail

/-!
# The empirical mean

An elementary summation of the moving tail shows that the average height
among the first N multiples stays within a constant of the maximum. The
constant depends on the base and the divisor, never on the sample size.
-/

namespace Mimic
open Finset Real

variable {b d N : ℕ}

theorem tail_sum_identity (a : ℕ → ℕ) (R : ℕ) :
    ∑ j ∈ range (R+1), (R-j) * a j = ∑ h ∈ range R, ∑ j ∈ range (h+1), a j := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ, Nat.sub_self, zero_mul, add_zero,
      sum_range_succ (fun h => ∑ j ∈ range (h+1), a j), ← ih, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hh := mem_range.mp hj
    rw [show R+1-j = R-j+1 by omega, Nat.succ_mul]

/-- Sum consecutive groups of five terms of the distribution function.
The induction is an integer version of summing a geometric series. -/
theorem sum_geometric_tail {F : ℕ → ℕ} {R C : ℕ} (hf : ∀ j, F j ≤ N)
    (ht : ∀ h k : ℕ, h+C+5*k ≤ R → 2^k * F h ≤ N) :
    ∑ j ∈ range R, F j ≤ (C+10)*N := by
  have hsmall (r : ℕ) : r ≤ C → ∑ j ∈ range r, F j ≤ C*N := by
    intro hr
    have hs := sum_le_sum (s := range r) (f := F) (g := fun _ => N) (fun j _ => hf j)
    exact hs.trans (by simpa using Nat.mul_le_mul_right N hr)
  have hi (r : ℕ) : ∀ k, r+C+5*k ≤ R → 2^k * (∑ j ∈ range r, F j) ≤ 10*N := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro k hr
      by_cases he : r = 0
      · simp [he]
      let u := r-5
      have hu : u ≤ r := Nat.sub_le ..
      have hw : 2^k * (∑ j ∈ range u, F j) ≤ 5*N := by
        by_cases hl : r < 5
        · simp [u, show r-5 = 0 by omega]
        have ht' := ih u (by unfold u; omega) (k+1) (by unfold u; omega)
        rw [pow_succ', mul_assoc] at ht'
        omega
      have hs : 2^k * (∑ j ∈ range (r-u), F (u+j)) ≤ 5*N := by
        rw [mul_sum]
        refine le_trans (sum_le_sum (s := range (r-u)) (g := fun _ => N) ?_) ?_
        · intro i hi
          have := mem_range.mp hi
          exact ht _ _ (by omega)
        · rw [sum_const, card_range, smul_eq_mul]
          exact Nat.mul_le_mul_right N (by unfold u; omega)
      have hadd := sum_range_add F u (r-u)
      rw [Nat.add_sub_of_le hu] at hadd
      rw [hadd, mul_add]
      omega
  by_cases hle : R ≤ C
  · exact (hsmall R hle).trans (Nat.mul_le_mul_right _ (by omega))
  have hrem := hi (R-C) 0 (by omega)
  rw [pow_zero, one_mul] at hrem
  have hs : ∑ i ∈ range C, F (R-C+i) ≤ C*N := by
    simpa using sum_le_sum (s := range C) (f := fun i => F (R-C+i)) (g := fun _ => N)
      (fun _ _ => hf _)
  have hadd := sum_range_add F (R-C) C
  rw [Nat.sub_add_cancel (by omega)] at hadd
  rw [hadd, add_mul]
  omega

/-- Total of all heights among the first N multiples. -/
def heightSum (b d N : ℕ) :=
  ∑ j ∈ range (record b d (d*N)+1), j * count b d j (d*N)

noncomputable def mean (b d N : ℕ) : ℝ := (heightSum b d N : ℝ) / N

theorem record_total (hd : d < b) (hqd : b-d ≤ d) (hN : 0 < N) :
    ∑ j ∈ range (record b d (d*N)+1), count b d j (d*N) = N := by
  have hs := (record_bounds hd hqd (Nat.le_mul_of_pos_right _ hN)).2
  rw [(complete_iff hd hqd _ _).mpr hs, Nat.mul_div_cancel_left _ (by omega)]

theorem sum_deficit (hd : d < b) (hqd : b-d ≤ d) (hN : 0 < N) :
    heightSum b d N +
      (∑ h ∈ range (record b d (d*N)), ∑ j ∈ range (h+1), count b d j (d*N)) =
      record b d (d*N)*N := by
  let R := record b d (d*N)
  let a := fun j => count b d j (d*N)
  change (∑ j ∈ range (R+1), j*a j) +
    (∑ h ∈ range R, ∑ j ∈ range (h+1), a j) = R*N
  have hs : ∑ j ∈ range (R+1), a j = N := record_total hd hqd hN
  rw [← tail_sum_identity, ← sum_add_distrib]
  convert congrArg (fun z => R*z) hs using 1
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [← add_mul, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]

/-- **Mean versus record** for all active radices, including the digit sum. -/
theorem mean_record (hd : d < b) (hqd : b-d ≤ d) :
    ∃ K : ℕ, ∀ N : ℕ, 0 < N →
      0 ≤ (record b d (d*N) : ℝ) - mean b d N ∧
      (record b d (d*N) : ℝ) - mean b d N ≤ K := by
  obtain ⟨C, _, ht⟩ := histogram_tail hd hqd
  refine ⟨C+10, ?_⟩
  intro N hN
  let F := fun h => ∑ j ∈ range (h+1), count b d j (d*N)
  have hf (h : ℕ) : F h ≤ N := by
    unfold F
    rw [← window_prefix hd hqd, window]
    exact (card_filter_le ..).trans (card_range N).le
  have hh := sum_geometric_tail hf (ht N hN)
  have he := sum_deficit hd hqd hN
  have hu : heightSum b d N ≤ record b d (d*N) * N := by omega
  have hl : record b d (d*N)*N ≤ heightSum b d N + (C+10)*N := by
    rw [← he]
    exact Nat.add_le_add_left hh _
  have hp : 0 < (N : ℝ) := by positivity
  rw [mean, sub_nonneg, div_le_iff₀ hp, sub_le_comm, le_div_iff₀ hp, sub_mul]
  refine ⟨by exact_mod_cast hu, ?_⟩
  rw [sub_le_iff_le_add]
  exact_mod_cast hl

/-- Average order with a bounded, rather than just a lower-order, error. -/
theorem mean_loglog (hq : 1 < b-d) (hqd : b-d ≤ d) :
    ∃ K : ℝ, ∀ N : ℕ, 0 < N →
      |log (log (↑(d*N) : ℝ)) - mean b d N * log (rate b d)| ≤ K := by
  have hd : d < b := by omega
  obtain ⟨D, hm⟩ := mean_record hd hqd
  obtain ⟨C, hh⟩ := height_loglog hq hqd
  have hl := log_pos (rate_gt hq (by omega))
  refine ⟨C + (D+1)*log (rate b d), ?_⟩
  intro N hN
  let R := record b d (d*N)
  have hs (x y : ℕ) (hx : d ≤ x) (hy : x ≤ y) :
      log (log (x : ℝ)) ≤ log (log (y : ℝ)) := by
    have h₁ : 1 < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
    exact log_le_log (log_pos h₁) (log_le_log (by linarith) (by exact_mod_cast hy))
  obtain ⟨he, he'⟩ := record_bounds hd hqd (Nat.le_mul_of_pos_right _ hN)
  have hlo := hs (earliest b d R) (d*N)
    ((earliest_mono hd hqd).monotone (Nat.zero_le R)) he
  have hhi := hs (d*N) (earliest b d (R+1)) (Nat.le_mul_of_pos_right _ hN) he'.le
  have h₁ := (abs_le.mp (hh R _ (earliest_first hd hqd R))).1
  have h₂ := (abs_le.mp (hh (R+1) _ (earliest_first hd hqd (R+1)))).2
  have ht : 0 ≤ (R : ℝ) - mean b d N ∧ (R : ℝ) - mean b d N ≤ D := hm N hN
  rw [Nat.cast_add, Nat.cast_one] at h₂
  rw [abs_le]
  constructor
  · linarith [mul_nonneg ht.1 hl.le, mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hl.le]
  · linarith [mul_le_mul_of_nonneg_right ht.2 hl.le]

end Mimic
