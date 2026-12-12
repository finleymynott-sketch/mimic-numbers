import Solution.Mean

/-!
# No limiting distribution after translation

Escaping to infinity and concentrating near a moving record need not
produce a limiting profile. No choice of integer centers, even one chosen
from each sample, gives a limiting probability distribution on the integers.
-/

namespace Mimic
open Finset Filter
open scoped Topology

variable {b d N M : ℕ} {s t : ℤ}

/-- Number of the first N multiples with a defined height at most t. -/
def below (b d N : ℕ) (t : ℤ) : ℕ :=
  if 0 ≤ t then window b d t.toNat 0 N else 0

/-- Empirical CDF at an integer threshold, zero for negative thresholds. -/
noncomputable def cdf (b d N : ℕ) (t : ℤ) : ℝ := (below b d N t : ℝ) / N

theorem below_mono (b d : ℕ) (hm : N ≤ M) (ht : s ≤ t) :
    below b d N s ≤ below b d M t := by
  unfold below
  split
  · rw [if_pos (show 0 ≤ t by omega)]
    apply card_le_card
    intro i hi
    obtain ⟨hi, j, hj, hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le hm), j, by omega, hf⟩
  · exact Nat.zero_le _

theorem cdf_mono (b d N : ℕ) (ht : s ≤ t) : cdf b d N s ≤ cdf b d N t :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (below_mono b d le_rfl ht)) (by positivity)

theorem cdf_zero (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) (t : ℤ) :
    Tendsto (fun N => cdf b d N t) atTop (𝓝 0) := by
  by_cases h : 0 ≤ t
  · simpa only [cdf, below, if_pos h] using
      (moving_density_zero hb hd hdb t.toNat (fun _ => 0))
  · simp [cdf, below, h]

theorem cdf_succ (b d : ℕ) (hn : 0 < N) (ht : s ≤ t) :
    (1 - 1 / ((N : ℝ)+1)) * cdf b d N s ≤ cdf b d (N+1) t := by
  have hp : 0 < (N : ℝ) := by positivity
  rw [cdf, cdf, Nat.cast_add, Nat.cast_one]
  calc
    _ = (below b d N s : ℝ) / ((N : ℝ)+1) := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (below_mono b d (Nat.le_succ N) ht)) (by positivity)

/-- If two adjacent thresholds both have limits after arbitrary integer
recentering, these limits agree. Otherwise upward steps of the center
eventually become impossible, in conflict with escape from every fixed bin. -/
theorem adjacent_limits (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b)
    (c : ℕ → ℤ) (j : ℤ) {x y : ℝ}
    (hx : Tendsto (fun N => cdf b d N (c N + j)) atTop (𝓝 x))
    (hy : Tendsto (fun N => cdf b d N (c N + (j+1))) atTop (𝓝 y)) :
    x = y := by
  have hle : x ≤ y := le_of_tendsto_of_tendsto hx hy
    (Eventually.of_forall fun _ => cdf_mono _ _ _ (by omega))
  have hx0 : 0 ≤ x := ge_of_tendsto hx (Eventually.of_forall fun _ => by unfold cdf; positivity)
  by_contra hne
  have hlt : x < y := lt_of_le_of_ne hle hne
  have hlim : Tendsto (fun N : ℕ =>
      (1-1/((N : ℝ)+1)) * cdf b d N (c N + (j+1))) atTop (𝓝 y) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat).mul hy
  have hstep : ∀ᶠ N : ℕ in atTop, c (N+1) ≤ c N := by
    have hnext := hx.comp (tendsto_add_atTop_nat 1)
    filter_upwards [eventually_gt_atTop 0, hnext.eventually_lt hlim hlt] with N hn h
    by_contra hs
    exact (not_le_of_gt h) (cdf_succ _ _ hn (by dsimp; omega))
  obtain ⟨n, hn⟩ := eventually_atTop.mp hstep
  have hbd (m : ℕ) (hm : n ≤ m) : c m ≤ c n := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hn m hm).trans ih
  have hy0 : y ≤ 0 := by
    apply le_of_tendsto_of_tendsto hy (cdf_zero hb hd hdb (c n + (j+1)))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact cdf_mono _ _ _ (add_le_add_left (hbd m hm) _)
  linarith

/-- Every pointwise limit of the centered cumulative frequencies along
the full sequence of sample sizes is constant, hence improper. -/
theorem centered_cdf_constant (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b)
    (c : ℕ → ℤ) (G : ℤ → ℝ)
    (hG : ∀ j, Tendsto (fun N => cdf b d N (c N + j)) atTop (𝓝 (G j))) :
    ∀ i j, G i = G j := by
  have ha (i j : ℤ) (h : i ≤ j) : G i = G j := by
    induction j, h using Int.leInduction with
    | base => rfl
    | succ j hj ih => exact ih.trans (adjacent_limits hb hd hdb c j (hG j) (hG _))
  intro i j
  rcases le_total i j with h | h
  · exact ha i j h
  · exact (ha j i h).symm

/-- Cumulative frequency at and below the top minus a fixed offset. -/
noncomputable def relative (b d k N : ℕ) :=
  cdf b d N ((record b d (d*N) : ℤ) - k)

theorem relative_zero (hd : d < b) (hqd : b-d ≤ d) (hN : 0 < N) :
    relative b d 0 N = 1 := by
  simp only [relative, cdf, below, Nat.cast_zero, sub_zero, Nat.cast_nonneg,
    if_true, Int.toNat_natCast, window_prefix hd hqd, record_total hd hqd hN]
  exact div_self (by positivity)

theorem relative_half (hd : d < b) (hqd : b-d ≤ d) :
    ∃ k : ℕ, ∀ N : ℕ, 0 < N → relative b d k N ≤ 1/2 := by
  obtain ⟨C, _, ht⟩ := record_tail hd hqd
  refine ⟨C+5, ?_⟩
  intro N hN
  rw [relative, cdf, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  unfold below
  split
  · have ha := ht N hN 0 ((record b d (d*N) : ℤ) - (↑(C+5 : ℕ))).toNat 1 (by omega)
    rw [pow_one] at ha
    exact_mod_cast ha
  · simp

/-- The record-centered CDF actually fails to converge at a fixed
positive distance below the record, even though it is uniformly tight. -/
theorem record_oscillation (hd : d < b) (hqd : b-d ≤ d) :
    ∃ k : ℕ, 0 < k ∧ ¬ ∃ L : ℝ, Tendsto (relative b d k) atTop (𝓝 L) := by
  by_contra! h
  have hl (k : ℕ) : Tendsto (relative b d k) atTop (𝓝 1) := by
    induction k with
    | zero =>
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with N hN
      exact (relative_zero hd hqd hN).symm
    | succ k ih =>
      obtain ⟨L, hL⟩ := h (k+1) (Nat.succ_pos k)
      have he : L = 1 := by
        apply adjacent_limits (b := b) (d := d) (by omega) (by omega) hd.le
          (fun n => (record b d (d*n) : ℤ)) (-(↑(k+1 : ℕ)))
        · exact hL
        · rw [show -(↑(k+1 : ℕ) : ℤ) + 1 = -(k : ℤ) by omega]
          exact ih
      rwa [← he]
  obtain ⟨k, hk⟩ := relative_half hd hqd
  have he : (1:ℝ) ≤ 1/2 := le_of_tendsto (hl k)
    (show ∀ᶠ N in atTop, relative b d k N ≤ 1/2 from
      (eventually_gt_atTop 0).mono fun N hn => hk N hn)
  norm_num at he

end Mimic
