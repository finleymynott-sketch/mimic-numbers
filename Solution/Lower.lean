import Solution.Basic
import Solution.Upper

/-!
# The first occurrence of each height

The least preimage fills the low positions as far as possible.
For t ≥ b its units digit is (b - q) + (t - (b - q)) % q.
The recursive argument is the remaining quotient.
-/

namespace Mimic

open Function

variable {b q d n t h : ℕ}

/-- Greedy least preimage, with the identity outside the active branches. -/
def smallLift (b q t : ℕ) : ℕ :=
  if _hc : 0 < q ∧ q < b ∧ b ≤ t then
    let a := (t - (b - q)) / q
    (b - q + (t - (b - q)) % q) + b * smallLift b q a
  else t
termination_by t
decreasing_by
  exact lt_of_le_of_lt (Nat.div_le_self ..) (by omega)

theorem smallLift_eq (hq : 0 < q) (hqb : q < b) (ht : b ≤ t) :
    smallLift b q t =
      b - q + (t - (b - q)) % q + b * smallLift b q ((t - (b - q)) / q) := by
  rw [smallLift, dif_pos ⟨hq, hqb, ht⟩]

theorem smallLift_base (q : ℕ) (ht : t < b) : smallLift b q t = t := by
  rw [smallLift, dif_neg (by omega)]

theorem read_smallLift (hq : 0 < q) (hqb : q < b) (t : ℕ) :
    readAt b q (smallLift b q t) = t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < b
    · rw [smallLift_base q ht, read_small ht]
    have hrem := Nat.mod_lt (t - (b - q)) hq
    have ha := Nat.div_le_self (t - (b - q)) q
    rw [smallLift_eq hq hqb (by omega), read_add_mul (by omega : 1 < b) q (by omega),
      ih _ (by omega)]
    have := Nat.mod_add_div (t - (b - q)) q
    omega

/-- The greedy inverse dominates every smaller target, even if the
original input overshot the target. -/
theorem smallLift_le (hq : 0 < q) (hqb : q < b) (htn : t ≤ readAt b q n) :
    smallLift b q t ≤ n := by
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    by_cases ht : t < b
    · rw [smallLift_base q ht]
      exact htn.trans (read_le hqb.le n)
    let a := (t - (b - q)) / q
    have ha : a < t := lt_of_le_of_lt (Nat.div_le_self ..) (by omega)
    have hr : n % b < b := Nat.mod_lt _ (by omega)
    rw [read_split (by omega : 1 < b) q n] at htn
    have hw : a ≤ readAt b q (n / b) := by
      have hu : a < readAt b q (n / b) + 1 := by
        apply (Nat.div_lt_iff_lt_mul hq).2
        rw [Nat.succ_mul, mul_comm _ q]
        omega
      omega
    have hi := ih a ha hw
    have he := Nat.mod_add_div n b
    rw [smallLift_eq hq hqb (by omega)]
    change b - q + (t - (b - q)) % q + b * smallLift b q a ≤ n
    rcases hi.eq_or_lt with hsame | hless
    · have hf : readAt b q (n / b) = a := hsame ▸ read_smallLift hq hqb a
      rw [hf] at htn
      rw [hsame]
      have hm : (t - (b - q)) % q + q * a = t - (b - q) := Nat.mod_add_div ..
      omega
    · have hh := Nat.mul_le_mul_left b (show smallLift b q a + 1 ≤ n / b from hless)
      rw [Nat.mul_succ] at hh
      have := Nat.mod_lt (t - (b - q)) hq
      omega

theorem smallLift_fiber (hq : 0 < q) (hqb : q < b) (t : ℕ) :
    IsLeast {n : ℕ | t ≤ readAt b q n} (smallLift b q t) :=
  ⟨(read_smallLift hq hqb t).ge, fun _ hn => smallLift_le hq hqb hn⟩

theorem le_smallLift (hq : 0 < q) (hqb : q < b) (t : ℕ) : t ≤ smallLift b q t := by
  have := read_le hqb.le (smallLift b q t)
  rwa [read_smallLift hq hqb t] at this

theorem smallLift_strict (hq : 0 < q) (hqb : q < b) : StrictMono (smallLift b q) := by
  intro x y hxy
  have hlo := smallLift_le hq hqb (n := smallLift b q y) (t := x)
    (by rw [read_smallLift hq hqb]; exact hxy.le)
  apply lt_of_le_of_ne hlo
  intro he
  have := congrArg (readAt b q) he
  rw [read_smallLift hq hqb, read_smallLift hq hqb] at this
  exact hxy.ne this

theorem smallLift_growth (hq : 0 < q) (hqb : q < b) (ht : b ≤ t) :
    t + (b - q) ≤ smallLift b q t := by
  have hs := Nat.mod_add_div (t - (b - q)) q
  have ha := Nat.div_pos (show q ≤ t - (b - q) by omega) hq
  have hl := Nat.le_mul_of_pos_right (b - q) ha
  rw [Nat.sub_mul] at hl
  have := Nat.mul_le_mul_left b (le_smallLift hq hqb ((t - (b - q)) / q))
  rw [smallLift_eq hq hqb ht]
  omega

/-- The smallest height zero input is d. Start positive heights at 2d
since d is itself fixed. -/
def earliest (b d : ℕ) : ℕ → ℕ
  | 0 => d
  | k + 1 => (smallLift b (b - d))^[k] (2 * d)

@[simp] theorem earliest_zero (b d : ℕ) : earliest b d 0 = d := rfl
@[simp] theorem earliest_one (b d : ℕ) : earliest b d 1 = 2 * d := rfl

theorem earliest_succ (b d h : ℕ) :
    earliest b d (h + 2) = smallLift b (b - d) (earliest b d (h + 1)) :=
  iterate_succ_apply' _ _ _

theorem two_mul_le_earliest (hd : d < b) (hqd : b - d ≤ d) (h : ℕ) :
    2 * d ≤ earliest b d (h + 1) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [earliest_succ]
    exact ih.trans (le_smallLift (by omega) (by omega) _)

theorem earliest_growth (hd : d < b) (hqd : b - d ≤ d) (h : ℕ) :
    earliest b d h + d ≤ earliest b d (h + 1) := by
  cases h with
  | zero => simp; omega
  | succ h =>
    have he := two_mul_le_earliest hd hqd h
    rw [earliest_succ]
    simpa only [Nat.sub_sub_self hd.le] using
      smallLift_growth (show 0 < b - d by omega) (show b - d < b by omega)
        (show b ≤ earliest b d (h + 1) by omega)

theorem earliest_mono (hd : d < b) (hqd : b - d ≤ d) : StrictMono (earliest b d) :=
  strictMono_nat_of_lt_succ fun h => by have := earliest_growth hd hqd h; omega

theorem read_two_mul (hd : d < b) (hqd : b - d ≤ d) : step b d (2 * d) = d := by
  have hb : 1 < b := by omega
  have he : 2 * d = (2 * d - b) + b * 1 := by omega
  rw [step, he, read_add_mul hb _ (by omega), read_small hb, mul_one]
  omega

theorem earliest_first (hd : d < b) (hqd : b - d ≤ d) (h : ℕ) :
    First b d h (earliest b d h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have he := two_mul_le_earliest hd hqd h
    rw [first_succ_iff]
    refine ⟨by omega, ?_⟩
    cases h with
    | zero => rw [earliest_one, read_two_mul hd hqd, first_zero_iff]
    | succ h =>
      rw [earliest_succ, step, read_smallLift (by omega) (by omega)]
      exact ih

theorem earliest_le_of_first (hd : d < b) (hqd : b - d ≤ d) (hf : First b d h n) :
    earliest b d h ≤ n := by
  induction h generalizing n with
  | zero => rw [first_zero_iff] at hf; simp [hf]
  | succ h ih =>
    have hv := hit_valid (by omega) hd.le hf.1
    rw [first_succ_iff] at hf
    have hi := ih hf.2
    cases h with
    | zero =>
      rw [earliest_one]
      obtain ⟨hp, k, rfl⟩ := hv
      have hk : 2 ≤ k := by
        by_contra! hk
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp_all
      rw [mul_comm 2]
      exact Nat.mul_le_mul_left d hk
    | succ h =>
      rw [earliest_succ]
      exact smallLift_le (by omega) (by omega) hi

/-- **Sharp lower endpoint**, valid also for the repeated digit sum. -/
theorem earliest_isLeast (hd : d < b) (hqd : b - d ≤ d) (h : ℕ) :
    IsLeast {n : ℕ | First b d h n} (earliest b d h) :=
  ⟨earliest_first hd hqd h, fun _ hf => earliest_le_of_first hd hqd hf⟩

/-- For the digit sum, the least preimage of kd is k copies of the digit d. -/
theorem digit_sum_lift (hb : 1 < b) (k : ℕ) :
    smallLift b 1 (k * (b - 1)) = b ^ k - 1 := by
  induction k with
  | zero => simp [smallLift_base (b := b) 1 (by omega : 0 < b)]
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simpa using smallLift_base (b := b) 1 (by omega : b - 1 < b)
    have hl := Nat.le_mul_of_pos_left (b - 1) (show 0 < k by omega)
    rw [Nat.succ_mul, smallLift_eq (by decide) hb (by omega), Nat.add_sub_cancel,
      Nat.div_one, Nat.mod_one, add_zero, ih, pow_succ']
    have hpow : 0 < b ^ k := by positivity
    have hw := Nat.mul_le_mul_left b hpow
    rw [Nat.mul_sub, mul_one]
    omega

theorem earliest_digit_sum (hb : 1 < b) (hq : b - d = 1) (h : ℕ) :
    earliest b d (h + 2) = b ^ (earliest b d (h + 1) / d) - 1 := by
  have hd : d < b := by omega
  have hm := (hit_valid (by omega) hd.le (earliest_first hd (by omega) (h + 1)).1).2
  have hw := digit_sum_lift hb (earliest b d (h + 1) / d)
  rw [show b - 1 = d by omega, Nat.div_mul_cancel hm] at hw
  rw [earliest_succ, hq, hw]

end Mimic
