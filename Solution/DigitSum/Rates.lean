import Solution.DigitSum.Strict

/-!
# Passing from complete digit blocks to arbitrary inclusive cutoffs

The only analytic loss in these transfers is logarithmic in the digit
length. All statements concern genuine ratios log(count) / log(X).
Lean assigns log 0 the value zero. Every fixed bin is eventually
positive, so that convention is immaterial to all the stated limits.
-/

namespace Mimic.DigitSum
open Real Filter
open scoped Topology
noncomputable section

variable {d h X Y w : ℕ} {r x : ℝ}

def ratio (d h X : ℕ) := log (count (d+1) d h X : ℝ) / log (X : ℝ)

theorem log_nat_mono (h : X ≤ Y) : log (X : ℝ) ≤ log (Y : ℝ) := by
  by_cases hx : X = 0
  · simpa [hx] using log_natCast_nonneg Y
  · exact log_le_log (by positivity) (Nat.cast_le.mpr h)

theorem ratio_nonneg (d h X : ℕ) : 0 ≤ ratio d h X :=
  div_nonneg (log_natCast_nonneg _) (log_natCast_nonneg _)

theorem ratio_le (d h X : ℕ) : ratio d h X ≤ 1 := by
  have hc : count (d+1) d h X ≤ X := by
    have hs : {n ∈ Finset.range (X+1) | 0 < n ∧ d ∣ n ∧ First (d+1) d h n} ⊆
        Finset.Icc 1 X := by
      intro n hn
      obtain ⟨ha, hp, _⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨hp, Nat.le_of_lt_succ (Finset.mem_range.mp ha)⟩
    simpa [count] using Finset.card_le_card hs
  by_cases hx : 1 < X
  · exact (div_le_one (log_pos (by exact_mod_cast hx : (1:ℝ) < X))).mpr (log_nat_mono hc)
  · rcases show X = 0 ∨ X = 1 by omega with rfl | rfl <;> simp [ratio]

theorem log_power (d L : ℕ) :
    log (↑((d+1)^L : ℕ) : ℝ) = (L : ℝ)*log (↑(d+1) : ℝ) := by
  rw [Nat.cast_pow, log_pow]

theorem overhead (C : ℕ) (a : ℝ) (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, log (↑(C*k+1) : ℝ) + a < k*r := by
  have ht : Tendsto (fun k : ℕ => log (k : ℝ) / k) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun k : ℕ => (log (k : ℝ) + (log (↑(C+1) : ℝ) + a)) / k)
      atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using ht.add
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop (log (↑(C+1) : ℝ)+a))
  filter_upwards [eventually_gt_atTop 0, hu.eventually_lt_const hr] with k hk h
  have hlt := (div_lt_iff₀ (by positivity : 0 < (k : ℝ))).mp h
  have hh := log_nat_mono (show C*k+1 ≤ (C+1)*k by rw [Nat.succ_mul]; omega)
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hh
  linarith

theorem bracket (hd : 0 < d) (hw : 0 < w) (A : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ k ≥ A, (d+1)^(w*k+1) ≤ X ∧ X < (d+1)^(w*(k+1)+1) := by
  filter_upwards [eventually_ge_atTop ((d+1)^(w*A+1))] with X hX
  let L := Nat.log (d+1) X
  let k := (L-1)/w
  have hb : 1 < d+1 := by omega
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hl : w*A+1 ≤ L := Nat.le_log_of_pow_le hb hX
  have hk : A ≤ k := (Nat.le_div_iff_mul_le hw).mpr (by rw [mul_comm]; omega)
  have hu : L-1 < (k+1)*w := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self k)
  have ht : w*k ≤ L-1 := Nat.mul_div_le _ _
  refine ⟨k, hk, Nat.pow_le_of_le_log hx.ne' (show w*k+1 ≤ L by omega), ?_⟩
  apply (Nat.lt_pow_succ_log_self hb X).trans_le
  apply Nat.pow_le_pow_right (by omega)
  change L.succ ≤ w*(k+1)+1
  rw [mul_comm w]
  omega

/-- Lower block estimate with an arbitrary linear polynomial loss. -/
theorem transfer_lower (hd : 0 < d) (hw : 0 < w) (C : ℕ)
    (hL : ∀ᶠ k : ℕ in atTop, k*r ≤ log (full d h (w*k+1) : ℝ) + log (↑(C*k+1) : ℝ))
    (hx : x*w*log (↑(d+1) : ℝ) < r) : ∀ᶠ X : ℕ in atTop, x < ratio d h X := by
  by_cases hneg : x < 0
  · exact Eventually.of_forall fun X => hneg.trans_le (ratio_nonneg d h X)
  have hn := not_lt.mp hneg
  let B := log (↑(d+1) : ℝ)
  have he := overhead C (x*((w : ℝ)+1)*B) (sub_pos.mpr hx)
  obtain ⟨A, hA⟩ := eventually_atTop.mp (hL.and he)
  filter_upwards [eventually_gt_atTop 1, bracket hd hw A] with X hX hbr
  obtain ⟨k, hk, hlo, hhi⟩ := hbr
  obtain ⟨h1, h2⟩ := hA k hk
  have hl := log_nat_mono (count_mono d h
    (show (d+1)^(w*k+1)-1 ≤ X by omega))
  change log (full d h (w*k+1) : ℝ) ≤ _ at hl
  have hu := log_nat_mono hhi.le
  rw [log_power, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hu
  apply (lt_div_iff₀ (log_pos (by exact_mod_cast hX : (1:ℝ) < X))).mpr
  refine (mul_le_mul_of_nonneg_left hu hn).trans_lt ?_
  unfold B at h2
  linarith only [h1, h2, hl]

theorem transfer_upper (hd : 0 < d) (hw : 0 < w) (C : ℕ)
    (hL : ∀ A : ℕ, ∃ k ≥ A,
      log (full d h (w*k) : ℝ) ≤ (k+1:ℝ)*r + log (↑(C*k+1) : ℝ))
    (hx : 0 ≤ x) (hxr : r < x*w*log (↑(d+1) : ℝ)) :
    ∃ᶠ X : ℕ in atTop, ratio d h X ≤ x := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp
    (overhead C (r + x*log (↑(d+1) : ℝ)) (sub_pos.mpr hxr))
  apply frequently_atTop.mpr
  intro M
  obtain ⟨k, hk, h1⟩ := hL (M+A+2)
  have h2 := hA k (by omega)
  let X := (d+1)^(w*k)-1
  have h3 : k ≤ w*k := Nat.le_mul_of_pos_left k hw
  have h4 : w*k < (d+1)^(w*k) := Nat.lt_pow_self (by omega)
  have hX : 1 < X := by unfold X; omega
  have hh : (d+1)^(w*k-1) ≤ X := by
    have hu := Nat.pow_lt_pow_right (show 1 < d+1 by omega)
      (show w*k-1 < w*k by omega)
    unfold X
    omega
  have hl := log_nat_mono hh
  rw [log_power, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_one] at hl
  refine ⟨X, by unfold X; omega, ?_⟩
  apply (div_le_iff₀ (log_pos (by exact_mod_cast hX : (1:ℝ) < X))).mpr
  change log (full d h (w*k) : ℝ) ≤ _
  exact le_trans (by linarith only [h1, h2]) (mul_le_mul_of_nonneg_left hl hx)

end
end Mimic.DigitSum
