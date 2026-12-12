import Solution.Concentration

/-!
# The example from the 2009 paper

The integer histogram and its cutoff are certified here. We first prove a
reindexing lemma so the kernel has to consider only the multiples. Every
`decide +kernel` below is reduced by Lean's kernel.
-/

namespace Mimic

open Finset

/-- Reindex a histogram by the positive multipliers instead of the inputs. -/
theorem count_multipliers {d : ℕ} (hd : 0 < d) (b h X : ℕ) :
    count b d h X = #{i ∈ range (X / d) | First b d h ((i + 1) * d)} := by
  rw [count, eq_comm]
  apply card_bij (fun i _ => (i + 1) * d)
  · intro i hi
    obtain ⟨hx, hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr
      ((Nat.le_div_iff_mul_le hd).mp (mem_range.mp hx))),
      Nat.mul_pos (Nat.succ_pos _) hd, dvd_mul_left _ _, hf⟩
  · intro i _ j _ he
    exact Nat.succ.inj (Nat.mul_right_cancel hd he)
  · intro n hn
    obtain ⟨hx, hp, ⟨k, rfl⟩, hf⟩ := mem_filter.mp hn
    cases k with
    | zero => simp at hp
    | succ k =>
      rw [mul_comm d] at hx hf
      exact ⟨k, mem_filter.mpr ⟨mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr
        (Nat.lt_succ_iff.mp (mem_range.mp hx))), hf⟩, mul_comm _ _⟩

namespace DecimalSeven

theorem orbit_147 : step 10 7 147 = 28 ∧ step 10 7 28 = 14 ∧
    step 10 7 14 = 7 ∧ First 10 7 3 147 := by decide +kernel

theorem first_appearances :
    [earliest 10 7 0, earliest 10 7 1, earliest 10 7 2, earliest 10 7 3, earliest 10 7 4,
      earliest 10 7 5] = [7, 14, 28, 77, 588, 39879] := by decide +kernel

theorem final_appearances :
    [last 10 7 0, last 10 7 1, last 10 7 2, last 10 7 3, last 10 7 4] =
      [7, 21, 210, 21210, 1002002120] := by decide +kernel

theorem maximum : record 10 7 10000 = 4 := by
  have hs := support_iff (b := 10) (d := 7) (by decide) (by decide) 4 10000
    (by decide +kernel) (by decide +kernel)
  have hr := record_support (b := 10) (d := 7) (X := 10000)
    (by decide) (by decide) (by decide)
  exact le_antisymm ((hs _).mp ((hr _).mpr le_rfl)) ((hr _).mp ((hs _).mpr le_rfl))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem histogram :
    count 10 7 0 10000 = 1 ∧ count 10 7 1 10000 = 2 ∧
    count 10 7 2 10000 = 15 ∧ count 10 7 3 10000 = 441 ∧
    count 10 7 4 10000 = 969 ∧ ∀ h, 4 < h → count 10 7 h 10000 = 0 := by
  have h₀ : count 10 7 0 10000 = 1 := count_zero (by decide : 0 < 7) 10 10000
  have h₁ : count 10 7 1 10000 = 2 := by
    rw [count_multipliers (by decide)]
    decide +kernel
  have h₂ : count 10 7 2 10000 = 15 := by
    rw [count_multipliers (by decide)]
    decide +kernel
  have h₃ : count 10 7 3 10000 = 441 := by
    rw [count_multipliers (by decide)]
    decide +kernel
  refine ⟨h₀, h₁, h₂, h₃, ?_, ?_⟩
  · have hm := (complete_iff (b := 10) (d := 7) (by decide) (by decide) 4 10000).mpr
      (by decide +kernel)
    simp only [sum_range_succ, sum_range_zero, h₀, h₁, h₂, h₃] at hm
    omega
  · intro h hh
    have hf := record_support (b := 10) (d := 7) (X := 10000)
      (by decide) (by decide) (by decide) h
    rw [maximum] at hf
    omega

end DecimalSeven
end Mimic
