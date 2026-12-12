import Solution.DigitSum.Tilt

/-!
# Strictness of both inequalities for the height-two exponent

The derivative of the variational cost at one is positive. The following
elementary estimates give strictness without a differentiation theorem.
-/

namespace Mimic.DigitSum
open Finset Real Filter
open scoped Topology

variable {d n : ℕ} {z : ℝ}

theorem edge_many (hd : 0 < d) : width d ≤ edge d 1 := by
  unfold edge
  rw [mul_one, mul_one]
  have h1 : 1 ≤ target d := Nat.mul_pos hd hd
  have h2 : 1+target d ≤ width d*d := by
    unfold width target
    nlinarith
  have h := central (L := width d) hd (x := (1 : ℕ)) (y := target d) (by omega) (by omega)
  unfold width at *
  rw [ways_binomial hd (2*d) 1 hd, Nat.choose_one_right] at h
  exact h

theorem rate_pos (hd : 0 < d) : 0 < slopeRate d := by
  have he : 1 < (edge d 1 : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (show 1 < width d by unfold width; omega) (edge_many hd)
  simpa using lt_of_lt_of_le (log_pos he) (log_edge_upper hd 1)

theorem pow_line (hz : 0 < z) (hu : z < 1) (hn : n ≤ d) :
    z^n + n*((1-z)*z^d) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hz.le hu.le (show n ≤ d by omega)) (sub_nonneg.mpr hu.le)
    rw [pow_succ, Nat.cast_succ]
    linarith

theorem log_poly_bound (d : ℕ) (hz : 0 < z) (hu : z < 1) :
    2*(log (poly d z) - log (↑(d+1) : ℝ)) ≤ -d*((1-z)*z^d) := by
  have hb : 0 < (↑(d+1) : ℝ) := by positivity
  have hp := poly_pos d hz
  have hs : poly d z + (∑ i ∈ range (d+1), (i : ℝ)) * ((1-z)*z^d) ≤ ↑(d+1) := by
    unfold poly
    rw [sum_mul, ← sum_add_distrib]
    have h := sum_le_sum (s := range (d+1)) (fun i hi =>
      pow_line hz hu (show i ≤ d from Nat.le_of_lt_succ (mem_range.mp hi)))
    simpa using h
  have hdigit : (∑ i ∈ range (d+1), (i : ℝ)) * 2 = (↑(d+1) : ℝ) * d := by
    have h := sum_range_id_mul_two (d+1)
    rw [Nat.add_sub_cancel] at h
    rw [← Nat.cast_sum]
    exact_mod_cast h
  have hlog := log_le_sub_one_of_pos (div_pos hp hb)
  rw [log_div hp.ne' hb.ne'] at hlog
  refine (mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply (mul_le_mul_iff_left₀ hb).mp
  rw [mul_assoc, sub_mul, div_mul_cancel₀ _ hb.ne']
  linarith [congrArg (· * ((1-z)*z^d)) hdigit]

theorem choose_tilt (d : ℕ) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ 2*(d : ℝ) < width d * z^(d+1) := by
  let u := fun n : ℕ => (1:ℝ) - 1 / ((n : ℝ)+1)
  have h : Tendsto u atTop (𝓝 1) := by
    simpa [u] using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hp : Tendsto (fun n => (width d : ℝ) * u n ^ (d+1)) atTop (𝓝 ↑(width d)) := by
    simpa using (tendsto_const_nhds (x := (width d : ℝ))).mul (h.pow (d+1))
  have hlt : 2*(d : ℝ) < width d := by unfold width; push_cast; linarith
  obtain ⟨n, hn, hg⟩ := ((h.eventually_const_lt zero_lt_one).and
    (hp.eventually_const_lt hlt)).exists
  exact ⟨u n, hn, sub_lt_self _ (by positivity : (0:ℝ)<1/((n : ℝ)+1)), hg⟩

theorem rate_lt (hd : 0 < d) :
    slopeRate d < width d * log (↑(d+1) : ℝ) := by
  obtain ⟨z, hz, hu, hgt⟩ := choose_tilt d
  refine (rate_le_cost hd hz).trans_lt ?_
  have hpol := log_poly_bound d hz hu
  have hinv := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv] at hinv
  have hlin := mul_le_mul_of_nonneg_right hinv hz.le
  rw [sub_mul, inv_mul_cancel₀ hz.ne', one_mul] at hlin
  have ht := mul_le_mul_of_nonneg_right hpol
    (show 0 ≤ (width d : ℝ)*z by positivity)
  have hr := mul_le_mul_of_nonneg_right hlin (show 0 ≤ 2*(d : ℝ)*d by positivity)
  rw [pow_succ] at hgt
  have hstrict := mul_lt_mul_of_pos_right hgt
    (mul_pos (Nat.cast_pos.mpr hd) (sub_pos.mpr hu))
  apply (mul_lt_mul_iff_left₀ (show (0:ℝ) < 2*z by positivity)).mp
  unfold cost target
  rw [Nat.cast_mul]
  linarith only [ht, hr, hstrict]

theorem width_pos (d : ℕ) : 0 < width d := by unfold width; omega

theorem log_base_pos (hd : 0 < d) : 0 < log (↑(d+1) : ℝ) := by
  apply log_pos
  exact_mod_cast show 1 < d+1 by omega

theorem exponent_bounds (hd : 0 < d) : 0 < exponent d ∧ exponent d < 1 := by
  have hp := mul_pos (Nat.cast_pos.mpr (width_pos d)) (log_base_pos hd)
  exact ⟨div_pos (rate_pos hd) hp, (div_lt_one hp).mpr (rate_lt hd)⟩

end Mimic.DigitSum
