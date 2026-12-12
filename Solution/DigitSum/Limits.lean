import Solution.DigitSum.Rates

/-!
# Complete logarithmic growth classification for iterated digit sums

The first positive class grows only polynomially in the digit length.
For height two the lower exponent is strictly between zero and one,
and the upper exponent is one. At every fixed height at least three
the count has exponent one despite its zero upper Banach density.
-/

namespace Mimic.DigitSum
open Filter Real
open scoped Topology

variable {d h X : ℕ} {x : ℝ}

theorem lower_bounded (d h : ℕ) : IsBoundedUnder (· ≥ ·) atTop (ratio d h) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (ratio_nonneg d h))

theorem upper_bounded (d h : ℕ) : IsBoundedUnder (· ≤ ·) atTop (ratio d h) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (ratio_le d h))

/-- The logarithmic exponent at height one is zero. -/
theorem limit_one (hd : 0 < d) : Tendsto (ratio d 1) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    exact Eventually.of_forall fun n => hx.trans_le (ratio_nonneg _ _ _)
  intro x hx
  let B := log (↑(d+1) : ℝ)
  have hp : 0 < B := log_base_pos hd
  have he := overhead (d+1) 0 (div_pos (mul_pos hx hp) (Nat.cast_pos.mpr hd))
  obtain ⟨A, hA⟩ := eventually_atTop.mp he
  filter_upwards [eventually_ge_atTop ((d+1)^(A+1)), eventually_gt_atTop 1] with X hb hX
  let L := Nat.log (d+1) X
  have hl : A+1 ≤ L := Nat.le_log_of_pow_le (by omega) hb
  have hh : X < (d+1)^(L+1) := Nat.lt_pow_succ_log_self (by omega) _
  have hc : count (d+1) d 1 X ≤ (L+d)^d := calc
    _ ≤ full d 1 (L+1) := count_mono _ _ (by omega)
    _ ≤ _ := (Nat.le_succ _).trans ((full_one hd L).le.trans (Nat.choose_le_pow _ _))
  have h1 := log_nat_mono hc
  rw [Nat.cast_pow, log_pow] at h1
  have h2 := hA L (by omega)
  rw [add_zero, ← mul_div_assoc, lt_div_iff₀ (Nat.cast_pos.mpr hd)] at h2
  have h3 := log_nat_mono (show L+d ≤ (d+1)*L+1 by
    have := Nat.le_mul_of_pos_right d (by omega : 0 < L)
    rw [Nat.succ_mul]
    omega)
  have h4 := log_nat_mono (Nat.pow_log_le_self (d+1) (show X ≠ 0 by omega))
  rw [log_power] at h4
  apply (div_lt_iff₀ (log_pos (by exact_mod_cast hX : (1:ℝ) < X))).mpr
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h4 hx.le)
  change _ < x * (↑L * B)
  linarith only [h1, h2, mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg d)]

/-- All higher bins attain the full exponent infinitely often. -/
theorem upper_exponent (hd : 0 < d) (hh : 0 < h) :
    limsup (ratio d (h+1)) atTop = 1 := by
  apply le_antisymm
  · exact limsup_le_of_le (lower_bounded .. |>.isCoboundedUnder_le)
      (Eventually.of_forall (ratio_le _ _))
  apply le_of_forall_lt_imp_le_of_dense
  intro x hx
  apply le_limsup_of_frequently_le _ (upper_bounded ..)
  apply frequently_atTop.mpr
  intro A
  let B := log (↑(d+1) : ℝ)
  have hp : 0 < B := log_base_pos hd
  obtain ⟨M, hm⟩ := eventually_atTop.mp
    (overhead d 0 (mul_pos (sub_pos.mpr hx) hp))
  obtain ⟨L, hL, hl⟩ := often_central hd hh (A+M+1)
  have hb : L < (d+1)^L := Nat.lt_pow_self (by omega)
  have he : 1 < (d+1)^L := by omega
  have hf : 0 < full d (h+1) L := Nat.pos_of_mul_pos_left ((show 0 < (d+1)^L by positivity).trans_le hl)
  have h1 := log_nat_mono hl
  rw [log_power, Nat.cast_mul, log_mul (by positivity) (by positivity), mul_comm L d] at h1
  have h2 := hm L (by omega)
  have h3 : log (full d (h+1) L : ℝ) ≤ log (count (d+1) d (h+1) ((d+1)^L) : ℝ) :=
    log_nat_mono (count_mono _ _ (Nat.sub_le ..))
  refine ⟨(d+1)^L, by omega, ?_⟩
  apply (le_div_iff₀ (log_pos (by exact_mod_cast he : (1:ℝ) < ((d+1)^L : ℕ)))).mpr
  rw [log_power]
  unfold B at h2
  linarith only [h1, h2, h3]

/-- The exceptional lower exponent is exactly the infimum from the
one-digit generating polynomial. -/
theorem lower_two_exponent (hd : 0 < d) :
    liminf (ratio d 2) atTop = exponent d := by
  have hp := mul_pos (Nat.cast_pos.mpr (width_pos d)) (log_base_pos hd)
  apply le_antisymm
  · by_contra! he
    obtain ⟨x, hx, hx'⟩ := exists_between he
    have h0 := ((exponent_bounds hd).1.trans hx).le
    have ht : slopeRate d < x * width d * log (↑(d+1) : ℝ) := by
      rw [mul_assoc]
      exact (div_lt_iff₀ hp).mp hx
    have hs (A : ℕ) : ∃ k ≥ A, log (full d 2 (width d*k) : ℝ) ≤
        (k+1:ℝ) * slopeRate d + log (↑(width d*d*k+1) : ℝ) := by
      obtain ⟨k, hk, hm⟩ := often_upper_two hd A
      refine ⟨k, hk, ?_⟩
      have hl := log_nat_mono hm
      have hpos := edge_pos hd (k+1)
      rw [Nat.cast_mul, log_mul (by positivity) (by positivity), mul_right_comm (width d) k] at hl
      have hu := log_edge_upper hd (k+1)
      rw [Nat.cast_add, Nat.cast_one] at hu
      linarith
    have hf := transfer_upper hd (width_pos d) (width d*d) hs h0 ht
    exact (not_le_of_gt hx') (liminf_le_of_frequently_le hf (lower_bounded ..))
  · apply (le_liminf_iff (upper_bounded .. |>.isCoboundedUnder_ge) (lower_bounded ..)).mpr
    intro x hx
    have ht : x * width d * log (↑(d+1) : ℝ) < slopeRate d := by
      rw [mul_assoc]
      exact (lt_div_iff₀ hp).mp hx
    apply transfer_lower hd (width_pos d) (width d*d) _ ht
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hl := log_edge_lower hd (show 0 < m by omega)
    rw [mul_right_comm (width d) m] at hl
    exact hl.trans (add_le_add_left (log_nat_mono (lower_two hd hm)) _)

theorem two_no_limit (hd : 0 < d) :
    ¬ ∃ r : ℝ, Tendsto (ratio d 2) atTop (𝓝 r) := by
  rintro ⟨r, hr⟩
  have hlo := lower_two_exponent hd
  have hhi := upper_exponent hd (by decide : 0 < 1)
  rw [hr.liminf_eq] at hlo
  rw [hr.limsup_eq] at hhi
  exact (exponent_bounds hd).2.ne (hlo.symm.trans hhi)

/-- Every fixed height at least three has count X^(1+o(1)). -/
theorem limit_higher (hd : 0 < d) (hh : 0 < h) :
    Tendsto (ratio d (h+2)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨r, hr⟩ := exists_nat_gt (x / (1-x))
    have h1 := (div_lt_iff₀ (sub_pos.mpr hx)).mp hr
    let B := log (↑(d+1) : ℝ)
    have hp : 0 < B := log_base_pos hd
    have ht : x * (↑(2*r+2 : ℕ)) * B < (2*(r:ℝ))*B := by
      apply mul_lt_mul_of_pos_right _ hp
      push_cast
      linarith
    apply transfer_lower hd (show 0 < 2*r+2 by omega) (2*r*d) _ ht
    filter_upwards [bulk hd hh r] with k hk
    have hf := Nat.pos_of_mul_pos_left ((show 0 < (d+1)^(2*r*k) by positivity).trans_le hk)
    have h1 := log_nat_mono hk
    rw [log_power, Nat.cast_mul (2*r*k*d+1), log_mul (by positivity) (by positivity),
      mul_right_comm (2*r) k, Nat.cast_mul (2*r), Nat.cast_mul 2, Nat.cast_ofNat] at h1
    have h2 := log_nat_mono (full_mono d (h+2) (Nat.le_succ ((2*r+2)*k)))
    unfold B
    linarith only [h1, h2]
  · intro x hx
    exact Eventually.of_forall fun X => (ratio_le ..).trans_lt hx

structure Answer (d : ℕ) : Prop where
  edgeFormula : ∀ L, full d 1 (L+1) + 1 = (L+d).choose d
  first : Tendsto (ratio d 1) atTop (𝓝 0)
  bounds : 0 < exponent d ∧ exponent d < 1
  lower : liminf (ratio d 2) atTop = exponent d
  upper : limsup (ratio d 2) atTop = 1
  higher : ∀ h, 0 < h → Tendsto (ratio d (h+2)) atTop (𝓝 1)

theorem main (d : ℕ) (hd : 0 < d) : Answer d where
  edgeFormula := full_one hd
  first := limit_one hd
  bounds := exponent_bounds hd
  lower := lower_two_exponent hd
  upper := upper_exponent hd (by decide : 0 < 1)
  higher := fun _ hh => limit_higher hd hh

end Mimic.DigitSum
