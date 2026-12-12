import Solution.Decimal
import Solution.Tail

/-!
# Two readings of the example cutoff

Figure 1 in the article runs through 10,000 on the input axis. Taking
the first 10,000 positive multiples instead gives a different sample
whose maximum is five. This file checks both the distinction and the
second histogram, using a fast expression for the digit operation.
-/

namespace Mimic.DecimalSeven
open Function Finset

/-- Transformation on the multiplier, for inputs with at most five digits. -/
def reduced (i : ℕ) : ℕ :=
  let n := 7*i
  i - (n/10 + 3*(n/10/10 + 3*(n/10/10/10 + 3*(n/10/10/10/10))))

theorem reduced_spec (i : ℕ) (hi : i ≤ 10000) :
    step 10 7 (7*i) = 7*reduced i := by
  change readAt 10 3 (7*i) = _
  rw [read_split (by decide) 3, read_split (by decide) 3, read_split (by decide) 3,
      read_split (by decide) 3, read_small (by omega)]
  simp only [reduced]
  omega

theorem reduced_iterate (h i : ℕ) (hi : i ≤ 10000) :
    (step 10 7)^[h] (7*i) = 7 * reduced^[h] i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [iterate_succ_apply, reduced_spec i hi, ih _ (by simp only [reduced]; omega), iterate_succ_apply]

def sumBy (h : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sumBy h i + if reduced^[h] (i+1) = 1 then 1 else 0

theorem sumBy_spec (h N : ℕ) (hN : N ≤ 10000) :
    sumBy h N = window 10 7 h 0 N := by
  rw [window, card_filter]
  induction N with
  | zero => simp [sumBy]
  | succ N ih =>
    rw [sumBy, sum_range_succ, ih (by omega)]
    congr 1
    have e : By 10 7 h (7*(0+1+N)) ↔ reduced^[h] (N+1) = 1 := by
      rw [by_iff_hit (by decide), show 0+1+N = N+1 by omega, reduced_iterate h (N+1) hN]
      omega
    simp only [e]

set_option maxRecDepth 24576 in
set_option maxHeartbeats 2000000 in
theorem through_four : sumBy 4 10000 = 8853 := by decide +kernel

theorem ten_thousand_multiples :
    count 10 7 0 70000 = 1 ∧ count 10 7 1 70000 = 2 ∧ count 10 7 2 70000 = 15 ∧
    count 10 7 3 70000 = 656 ∧ count 10 7 4 70000 = 8179 ∧ count 10 7 5 70000 = 1147 ∧
    ∀ h, 5 < h → count 10 7 h 70000 = 0 := by
  have ht (h : ℕ) (hh : last 10 7 h ≤ 10000) :
      count 10 7 h 70000 = count 10 7 h 10000 := by
    rw [(saturation_iff (b := 10) (d := 7) (by decide) (by decide) h 10000).mpr hh]
    exact (saturation_iff (by decide) (by decide) h _).mpr (by omega)
  have h₀ := (ht 0 (by decide +kernel)).trans histogram.1
  have h₁ := (ht 1 (by decide +kernel)).trans histogram.2.1
  have h₂ := (ht 2 (by decide +kernel)).trans histogram.2.2.1
  have h₃ : count 10 7 3 70000 = 656 := by
    rw [← population_three]
    exact (saturation_iff (by decide) (by decide) 3 _).mpr (by decide +kernel)
  have h₄ : (∑ j ∈ range (4+1), count 10 7 j 70000) = 8853 := by
    have h := (sumBy_spec 4 10000 le_rfl).trans
      (window_prefix (b := 10) (d := 7) (by decide) (by decide) 10000 4)
    rw [show 7*10000 = 70000 by decide] at h
    exact h.symm.trans through_four
  have h₅ := (complete_iff (b := 10) (d := 7) (by decide) (by decide) 5 70000).mpr
    (by decide +kernel)
  have sums (a : ℕ → ℕ) (s : (∑ j ∈ range (4+1), a j) = 8853)
      (t : (∑ j ∈ range (5+1), a j) = 10000)
      (e0 : a 0 = 1) (e1 : a 1 = 2) (e2 : a 2 = 15) (e3 : a 3 = 656) :
      a 4 = 8179 ∧ a 5 = 1147 := by
    clear h₀ h₁ h₂ h₃ h₄ h₅
    simp only [sum_range_succ, sum_range_zero, e0, e1, e2, e3] at s t
    omega
  obtain ⟨h4, h5⟩ := sums (fun j => count 10 7 j 70000) h₄ h₅ h₀ h₁ h₂ h₃
  refine ⟨h₀, h₁, h₂, h₃, h4, h5, ?_⟩
  intro h hh
  have hs := support_iff (b := 10) (d := 7) (by decide) (by decide) 5 70000
    (by decide +kernel) (by decide +kernel) h
  exact Nat.eq_zero_of_not_pos (fun hp => (not_le_of_gt hh) (hs.mp hp))

end Mimic.DecimalSeven
