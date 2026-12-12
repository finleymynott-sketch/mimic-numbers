import Solution.Signed.Formula

/-!
# An exact distribution including negative evaluation arguments

If d > 2b the target has no preimages. For b < d ≤ 2b the nonzero
coefficients at the target already count first arrivals, except in the
single case (b,d) = (2,4). The target is fixed in that case.
-/

namespace Mimic.Signed

open Function Finset

variable {b d s n h X L : ℕ}

theorem neg_base (b s : ℕ) : (b : ℤ) - ↑(b + s) = -(s : ℤ) := by omega

theorem too_large (hb : 1 < b) (hs : b < s) (n : ℕ) :
    step b (b + s) n ≠ b + s := by
  intro he
  rw [step_eq_iff (by omega), neg_base, read_split hb] at he
  have hr := Nat.mod_lt n (by omega : 0 < b)
  let y := readZ b (-(s : ℤ)) (n / b)
  have hs' : 0 ≤ (s : ℤ) := by omega
  change ↑(n % b) + -(s : ℤ) * y = ↑(b + s) at he
  rw [Nat.cast_add] at he
  have hr0 : 0 ≤ (↑(n % b) : ℤ) := by positivity
  have hr1 : (↑(n % b) : ℤ) < ↑b := by omega
  by_cases hy : -1 ≤ y
  · have hw := mul_le_mul_of_nonneg_left hy hs'
    linarith
  · have hw := mul_le_mul_of_nonneg_left (show y ≤ -2 by omega) hs'
    linarith

theorem isolated_large (hb : 1 < b) (hd : 2 * b < d) :
    First b d h n ↔ n = d ∧ h = 0 := by
  cases h with
  | zero => simp
  | succ h =>
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ d)
    constructor
    · rintro ⟨hf, _⟩
      rw [iterate_succ_apply'] at hf
      exact (too_large hb (by omega : b < s) _ hf).elim
    · omega

theorem zero_after_target (hb : 1 < b) (hbd : b < d) (hd : d ≤ 2 * b)
    (hex : b ≠ 2 ∨ d ≠ 4) : step b d d = 0 := by
  by_cases he : d = 2 * b
  · subst d
    have hb' : 2 < b := by omega
    rw [step, show (b : ℤ) - ↑(2 * b) = -(b : ℤ) by omega,
      show 2 * b = 0 + b * 2 by omega, read_add_mul hb _ (by omega), read_small _ hb']
    apply Int.toNat_of_nonpos
    omega
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hbd.le
    have his : b + s = s + b * 1 := by omega
    rw [step, neg_base, his, read_add_mul hb _ (by omega), read_small _ hb]
    simp

theorem first_of_zero_after (hd : 0 < d) (hz : step b d d = 0) :
    First b d h n ↔ (step b d)^[h] n = d := by
  refine ⟨And.left, fun he => ⟨he, ?_⟩⟩
  intro j hj hj'
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
  rw [hk, add_comm, iterate_add_apply, iterate_succ_apply', hj', hz,
    iterate_fixed (step_zero b d)] at he
  omega

/-- Ordinary uniqueness of negative-base representation, proved by removing
equal units digits using reduction modulo b. -/
theorem read_neg_injective (hb : 1 < b) : Injective (readZ b (-(b : ℤ))) := by
  have aux (k : ℕ) : ∀ x y, x + y < k → readZ b (-(b : ℤ)) x = readZ b (-(b : ℤ)) y →
      x = y := by
    induction k with
    | zero => intro x y hk; omega
    | succ k ih =>
      intro x y hxy he
      by_cases hzero : x + y = 0
      · omega
      have hp : 0 < b := by omega
      rw [read_split hb _ x, read_split hb _ y, neg_mul, neg_mul,
        ← sub_eq_add_neg, ← sub_eq_add_neg] at he
      have hmod := congrArg (· % (b : ℤ)) he
      have hx := Nat.mod_lt x hp
      have hy := Nat.mod_lt y hp
      simp only [Int.sub_mul_emod_self_left, Int.emod_eq_of_lt (by omega : 0 ≤ (↑(x%b) : ℤ))
        (by omega : (↑(x%b) : ℤ) < ↑b), Int.emod_eq_of_lt (by omega : 0 ≤ (↑(y%b) : ℤ))
        (by omega : (↑(y%b) : ℤ) < ↑b)] at hmod
      rw [hmod] at he
      have hd : readZ b (-(b : ℤ)) (x / b) = readZ b (-(b : ℤ)) (y / b) :=
        mul_left_cancel₀ (by omega : (b : ℤ) ≠ 0) (sub_right_injective he)
      have hsum : x / b + y / b < k := by
        by_cases hxp : 0 < x
        · have := Nat.div_lt_self hxp hb
          have := Nat.div_le_self y b
          omega
        · have := Nat.div_lt_self (by omega : 0 < y) hb
          have := Nat.div_le_self x b
          omega
      have hg := ih _ _ hsum hd
      have hmod' : x % b = y % b := by omega
      have hx' := Nat.mod_add_div x b
      rw [hmod', hg, Nat.mod_add_div] at hx'
      exact hx'.symm
  intro x y he
  exact aux (x+y+1) x y (by omega) he

theorem step_injective_pos (hb : 1 < b) {x y : ℕ} (ht : 0 < step b (2 * b) x)
    (he : step b (2 * b) x = step b (2 * b) y) : x = y := by
  have hx := (step_eq_iff ht).mp (rfl : step b (2 * b) x = _)
  have hy := (step_eq_iff ht).mp he.symm
  rw [show (b : ℤ) - ↑(2 * b) = -(b : ℤ) by omega] at hx hy
  exact read_neg_injective hb (hx.trans hy.symm)

/-- At the boundary d = 2b, at most one input hits the target at time h. -/
theorem unique_boundary (hb : 1 < b) {x y : ℕ}
    (hx : (step b (2*b))^[h] x = 2*b) (hy : (step b (2*b))^[h] y = 2*b) : x = y := by
  induction h generalizing x y with
  | zero => exact hx.trans hy.symm
  | succ h ih =>
    rw [iterate_succ_apply] at hx hy
    exact step_injective_pos hb (hit_valid (by omega) hx).1 (ih hx hy)

theorem isolated_binary : First 2 4 h n ↔ n = 4 ∧ h = 0 := by
  have hf : step 2 4 4 = 4 := by decide +kernel
  constructor
  · intro hh
    have he := unique_boundary (b := 2) (h := h) (x := n) (y := 4)
      (by decide) hh.1 (iterate_fixed hf h)
    exact ⟨he, by by_contra! h₀; exact hh.2 0 (by omega) he⟩
  · rintro ⟨hn, rfl⟩
    exact first_zero.mpr hn

theorem count_zero (hd : 0 < d) (b X : ℕ) :
    count b d 0 X = if d ≤ X then 1 else 0 := by
  simpa only [count, Mimic.count, first_zero, Mimic.first_zero_iff] using
    Mimic.count_zero hd b X

/-- Integer coefficient formula for an arbitrary positive divisor. -/
noncomputable def bin (b d L h X : ℕ) : ℕ :=
  if d ≤ b then Mimic.bin b d L h X
  else if 2 * b < d ∨ (b = 2 ∧ d = 4) then
    (if h = 0 ∧ d ≤ X then 1 else 0)
  else Formula.mass b ((b : ℤ) - d) L h X d

/-- All inclusive cutoffs, with no imposed relation between b and d. -/
theorem distribution (hb : 1 < b) (hd : 0 < d) (hX : X < b ^ L) (h : ℕ) :
    count b d h X = bin b d L h X := by
  unfold bin
  by_cases hdb : d ≤ b
  · rw [if_pos hdb, count_agrees hdb, Mimic.distribution hb hd hdb hX]
  rw [if_neg hdb]
  by_cases hi : 2 * b < d ∨ (b = 2 ∧ d = 4)
  · rw [if_pos hi]
    cases h with
    | zero => simp [count_zero hd]
    | succ h =>
      rcases hi with h₁ | ⟨rfl, rfl⟩
      · simp [count, isolated_large hb h₁]
      · simp [count, isolated_binary]
  have hz := zero_after_target hb (by omega : b < d) (by omega) (by omega)
  rw [if_neg hi, count, card_filter, Formula.mass_eq hb (by rw [abs_le]; omega) h d hd hX]
  apply sum_congr rfl
  intro n _
  simp only [first_of_zero_after hd hz]
  by_cases hh : (step b d)^[h] n = d
  · obtain ⟨hp, hm⟩ := hit_valid hd hh
    simp [hh, hp, hm]
  · simp [hh]

end Mimic.Signed
