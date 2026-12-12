import Solution.DigitSum.Shape

/-!
# From coefficients to height frequencies

For a complete block the second and subsequent height classes count the
strings whose digit sum belongs to the preceding class. Height one has
an additional correction for the fixed point.
-/

namespace Mimic.DigitSum
open Finset

variable {d L M t h X Y : ℕ}

def full (d h L : ℕ) := count (d+1) d h ((d+1)^L - 1)

theorem count_mono (d h : ℕ) (hx : X ≤ Y) :
    count (d+1) d h X ≤ count (d+1) d h Y := by
  apply card_le_card
  intro i hi
  obtain ⟨hi, h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le (Nat.succ_le_succ hx)), h⟩

theorem full_mono (d h : ℕ) (hl : L ≤ M) : full d h L ≤ full d h M :=
  count_mono d h (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hl) 1)

theorem full_le (d h L : ℕ) : full d h L ≤ (d+1)^L := by
  unfold full count
  refine (card_le_card (filter_subset _ _)).trans ?_
  rw [card_range, Nat.sub_add_cancel (show 0 < _ by positivity)]

theorem full_one (hd : 0 < d) (L : ℕ) :
    full d 1 (L+1) + 1 = (L+d).choose d := by
  let X := (d+1)^(L+1) - 1
  have hX : d ≤ X := by
    have ha := Nat.le_self_pow (show L+1 ≠ 0 by omega) (d+1)
    unfold X
    omega
  have h0 : count (d+1) d 0 X = 1 := by rw [count_zero hd, if_pos hX]
  have hs := sum_count (b := d+1) (by omega) hd (by omega) 1 X
  rw [sum_range_succ, sum_range_one, h0, add_comm] at hs
  refine hs.trans ?_
  rw [← ways_binomial hd L d le_rfl]
  unfold ways byCount X
  rw [Nat.sub_add_cancel (show 0 < _ by positivity)]
  congr 1
  apply filter_congr
  intro n _
  simp only [by_iff_hit (show d < d+1 by omega), Function.iterate_one, step_eq, Nat.cast_inj]

theorem first_advance (hh : 0 < h) (n : ℕ) :
    First (d+1) d (h+1) n ↔ First (d+1) d h (readAt (d+1) 1 n) := by
  rw [first_succ_iff, step_eq]
  refine ⟨And.right, fun hf => ⟨?_, hf⟩⟩
  intro hn
  rw [hn, read_small (show d < d+1 by omega)] at hf
  have := first_unique hf (first_zero_iff.mpr rfl)
  omega

theorem full_succ (hd : 0 < d) (hh : 0 < h) (L : ℕ) :
    full d (h+1) L = ∑ t ∈ range (L*d+1),
      if First (d+1) d h t then ways d L t else 0 := by
  have hg := group hd L (fun t => if First (d+1) d h t then (1 : ℕ) else 0)
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero] at hg
  rw [hg, full, count_eq_hits hd (by omega), hits, Nat.sub_add_cancel (show 0 < _ by positivity), card_filter]
  apply sum_congr rfl
  intro n _
  simp only [first_advance hh]

theorem full_lower (hd : 0 < d) (hh : 0 < h) (ht : First (d+1) d h t) (L : ℕ) :
    ways d L t ≤ full d (h+1) L := by
  by_cases hl : t ≤ L*d
  · rw [full_succ hd hh]
    exact (le_of_eq (if_pos ht : (if First (d+1) d h t then ways d L t else 0) = _).symm).trans
      (single_le_sum (f := fun u => if First (d+1) d h u then ways d L u else 0)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_iff.mpr hl)))
  · rw [ways_zero hd (Or.inr (by omega : ↑(L*d) < (t : ℤ)))]
    exact Nat.zero_le _

theorem full_upper (hd : 0 < d) (hh : 0 < h) (L R : ℕ)
    (hb : ∀ t ≤ L*d, First (d+1) d h t → ways d L t ≤ R) :
    full d (h+1) L ≤ (L*d+1)*R := by
  rw [full_succ hd hh]
  refine le_trans (sum_le_sum (g := fun _ => R) ?_) (by simp)
  intro t ht
  split
  · exact hb t (Nat.le_of_lt_succ (mem_range.mp ht)) (by assumption)
  · exact Nat.zero_le _

theorem long_targets (hd : 0 < d) (hh : 0 < h) (A : ℕ) :
    ∃ t : ℕ, A < t ∧ First (d+1) d h t := by
  cases h with
  | zero => omega
  | succ h =>
    have he := earliest_first (b := d+1) (d := d) (by omega) (by omega) (h+1)
    have hp := (hit_valid hd (by omega) he.1).1
    obtain ⟨n, hn, hf⟩ := digit_sum_unbounded (by omega) (by omega) hp he A
    exact ⟨n, hn, hf⟩

/-- A full block of 2m digits has a central row of height h+1
whenever m*d itself has height h. -/
theorem central_block (hd : 0 < d) (hh : 0 < h) (m : ℕ)
    (ht : First (d+1) d h (m*d)) :
    (d+1)^(2*m) ≤ (2*m*d+1) * full d (h+1) (2*m) :=
  (central_lower hd m).trans (Nat.mul_le_mul_left _ (full_lower hd hh ht _))

theorem often_central (hd : 0 < d) (hh : 0 < h) (A : ℕ) :
    ∃ L ≥ A, (d+1)^L ≤ (L*d+1) * full d (h+1) L := by
  obtain ⟨t, ht, hf⟩ := long_targets hd hh (d*A)
  obtain ⟨m, rfl⟩ := (hit_valid hd (by omega) hf.1).2
  have := (Nat.mul_lt_mul_left hd).mp ht
  rw [mul_comm] at hf
  exact ⟨2*m, by omega, central_block hd hh m hf⟩

end Mimic.DigitSum
