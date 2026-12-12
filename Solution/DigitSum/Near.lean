import Solution.DigitSum.Gaps

/-!
# Finding targets near the center of every sufficiently long row

At positive heights ≥ 2 any fixed leading digit string can be prescribed
once the number of remaining positions is sufficiently large. The proof
chooses just one large first image for all the leading strings in a
finite collection.
-/

namespace Mimic.DigitSum
open Filter

variable {d h k m L : ℕ}

theorem near (hd : 0 < d) (hh : 0 < h) (r : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∃ t : ℕ,
      r*k ≤ t ∧ t ≤ r*k + 2*k ∧ First (d+1) d (h+1) t := by
  obtain ⟨y, hy, hf⟩ := long_targets hd hh (r*(d+1)+1)
  filter_upwards [eventually_ge_atTop ((d+1)^y)] with k hk
  let j := Nat.log (d+1) k
  let B := (d+1)^j
  have hb : 1 < d+1 := by omega
  have hp : 0 < B := by unfold B; positivity
  have hk0 : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hlo : B ≤ k := Nat.pow_log_le_self _ hk0.ne'
  have hhi : k < (d+1)*B := by
    have h := Nat.lt_pow_succ_log_self hb k
    rw [pow_succ'] at h
    exact h
  let a := r*k/B+1
  have ha : a ≤ r*(d+1)+1 := by
    have hs : r*k ≤ r*(d+1)*B := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hhi.le
    apply Nat.succ_le_succ
    exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self (r*k) B).trans hs) hp
  have hl : readAt (d+1) 1 a ≤ y := (read_le (by omega) a).trans (ha.trans hy.le)
  have hj : y ≤ j := Nat.le_log_of_pow_le hb hk
  obtain ⟨z, hz, he⟩ := realize hd (t := y - readAt (d+1) 1 a) (L := j)
    ((Nat.sub_le ..).trans (hj.trans (Nat.le_mul_of_pos_right _ hd)))
  have h₁ : r*k < B*a := by
    have h := Nat.mod_lt (r*k) hp
    have := Nat.mod_add_div (r*k) B
    unfold a
    rw [Nat.mul_succ]
    omega
  have h₂ : B*a ≤ r*k+B := by
    unfold a
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  change z < B at hz
  refine ⟨z+B*a, by omega, by omega, ?_⟩
  rw [first_advance hh, low hd (L := j) hz, he, Nat.sub_add_cancel hl]
  exact hf

/-- Uniform lower estimate at regularly spaced digit lengths. The integer
r controls how little of the full exponential rate is lost. -/
theorem bulk (hd : 0 < d) (hh : 0 < h) (r : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (d+1)^(2*r*k) ≤ (2*r*k*d+1) * full d (h+2) ((2*r+2)*k) := by
  filter_upwards [near hd hh (r*d)] with k hk
  obtain ⟨t, hl, hu, hf⟩ := hk
  have hlo : (r*k)*d ≤ t := by rwa [mul_right_comm r k]
  have hhi : t+(r*k)*d ≤ (2*r+2)*k*d := calc
    _ ≤ r*d*k + 2*k + (r*k)*d := Nat.add_le_add_right hu _
    _ ≤ r*d*k + 2*k*d + (r*k)*d :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hd) _) _
    _ = _ := by ring
  have he : 2*(r*k) ≤ (2*r+2)*k := by rw [add_mul, mul_assoc]; omega
  have hs := (ways_mono he d (↑((r*k)*d))).trans
    ((central hd (y := t) (by omega) (by omega)).trans
      (full_lower hd (Nat.succ_pos h) hf _))
  rw [mul_assoc 2 r k]
  exact (central_lower hd _).trans (Nat.mul_le_mul_left _ hs)

/-- The exact gap subsequence is unbounded. -/
theorem often_upper_two (hd : 0 < d) (A : ℕ) :
    ∃ m ≥ A, full d 2 (width d*m) ≤ (width d*m*d+1)*edge d (m+1) := by
  let k := d*A
  have hm : d ∣ (d+1)^k-1 := by
    have he : 1 ≡ d+1 [MOD d] := by
      rw [Nat.modEq_iff_dvd' (by omega), Nat.add_sub_cancel]
    have ht := he.pow k
    rw [one_pow] at ht
    exact (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by omega))).mp ht
  obtain ⟨m, hm⟩ := hm
  have hi : d*A < (d+1)^k := Nat.lt_pow_self (by omega)
  have he : (d+1)^k = d*m+1 := by omega
  exact ⟨m, (Nat.mul_le_mul_left_iff hd).mp (by omega), upper_two hd he⟩

end Mimic.DigitSum
