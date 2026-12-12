import Solution.Basic

/-!
# The largest input of each height

For q ≥ 2 the largest preimage of a value t is obtained by taking t's
ordinary base-q digits and reading them in base b. This remains true
even though the forward map need not be monotone.
-/

namespace Mimic

open Function

variable {b q d n t h : ℕ}

/-- Surplus in the value of digits read at a larger base. -/
def gain (b q n : ℕ) := readAt q b n - n

theorem read_eq_add_gain (hqb : q ≤ b) (n : ℕ) :
    readAt q b n = n + gain b q n :=
  (Nat.add_sub_of_le (read_ge hqb n)).symm

theorem gain_eq (hq : 1 < q) (hqb : q ≤ b) (n : ℕ) :
    gain b q n = (b - q) * (n / q) + b * gain b q (n / q) := by
  have ha := Nat.mod_add_div n q
  have he := read_split hq b n
  rw [read_eq_add_gain hqb n, read_eq_add_gain hqb (n / q), mul_add] at he
  have := Nat.mul_le_mul_right (n / q) hqb
  rw [Nat.sub_mul]
  omega

theorem gain_mono (hq : 1 < q) (hqb : q ≤ b) : Monotone (gain b q) := by
  intro x y hxy
  induction y using Nat.strong_induction_on generalizing x with
  | h y ih =>
    by_cases hy : y = 0
    · have : x = 0 := by omega
      simp [this, hy]
    have hdiv := Nat.div_le_div_right (c := q) hxy
    rw [gain_eq hq hqb x, gain_eq hq hqb y]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hdiv)
      (Nat.mul_le_mul_left _ (ih _ (Nat.div_lt_self (by omega) hq) hdiv))

theorem upper_add_le (hq : 1 < q) (hqb : q ≤ b) (x y : ℕ) :
    readAt q b x + y ≤ readAt q b (x + y) := by
  rw [read_eq_add_gain hqb x, read_eq_add_gain hqb (x + y)]
  have := gain_mono hq hqb (Nat.le_add_right x y)
  omega

theorem upper_strict (hq : 1 < q) (hqb : q ≤ b) : StrictMono (readAt q b) := by
  intro x y hxy
  rw [read_eq_add_gain hqb x, read_eq_add_gain hqb y]
  have := gain_mono hq hqb hxy.le
  omega

theorem upper_growth (hq : 1 < q) (hqb : q < b) (ht : q ≤ t) :
    t + (b - q) ≤ readAt q b t := by
  rw [read_eq_add_gain hqb.le t, gain_eq hq hqb.le t]
  have := Nat.le_mul_of_pos_right (b - q) (Nat.div_pos ht (by omega))
  omega

theorem read_upper (hq : 1 < q) (hqb : q ≤ b) (t : ℕ) :
    readAt b q (readAt q b t) = t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 0
    · simp [ht]
    have hs : t % q < b := lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hqb
    rw [read_split hq b, read_add_mul (by omega : 1 < b) q hs,
      ih _ (Nat.div_lt_self (by omega) hq), Nat.mod_add_div]

/-- Even a string with digits ≥ q cannot exceed the ordinary expansion
after carrying those digits in base q. -/
theorem le_upper_read (hq : 1 < q) (hqb : q ≤ b) (n : ℕ) :
    n ≤ readAt q b (readAt b q n) := by
  have hb : 1 < b := by omega
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    have hdiv := ih _ (Nat.div_lt_self (by omega) hb)
    rw [read_split hb q n, add_comm]
    apply le_trans _ (upper_add_le hq hqb _ _)
    have hshift (z : ℕ) : readAt q b (q * z) = b * readAt q b z := by
      simpa using (read_add_mul hq b (by omega : 0 < q) z)
    rw [hshift]
    have := Nat.mul_le_mul_left b hdiv
    have := Nat.div_add_mod n b
    omega

/-- No restriction on the size of the argument relative to the base. -/
theorem upper_fiber (hq : 1 < q) (hqb : q ≤ b) (t : ℕ) :
    IsGreatest {n : ℕ | readAt b q n ≤ t} (readAt q b t) := by
  refine ⟨(read_upper hq hqb t).le, ?_⟩
  intro n hn
  exact (le_upper_read hq hqb n).trans ((upper_strict hq hqb).monotone hn)

/-- Candidate endpoint for the entire height-h fiber. -/
def last (b d h : ℕ) := (readAt (b - d) b)^[h] d

@[simp] theorem last_zero (b d : ℕ) : last b d 0 = d := rfl

theorem last_succ (b d h : ℕ) : last b d (h + 1) = readAt (b - d) b (last b d h) :=
  iterate_succ_apply' _ _ _

theorem le_last (b d h : ℕ) : d ≤ last b d h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [last_succ]
    exact ih.trans (read_ge (Nat.sub_le b d) _)

theorem last_growth (hq : 1 < b - d) (hqd : b - d ≤ d) (h : ℕ) :
    last b d h + d ≤ last b d (h + 1) := by
  rw [last_succ]
  simpa only [Nat.sub_sub_self (show d ≤ b by omega)] using
    upper_growth hq (show b - d < b by omega) (hqd.trans (le_last b d h))

theorem last_first (hq : 1 < b - d) (hqd : b - d ≤ d) (h : ℕ) :
    First b d h (last b d h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [first_succ_iff]
    constructor
    · have := last_growth hq hqd h
      have := le_last b d h
      omega
    · rw [last_succ, step, read_upper hq (Nat.sub_le b d)]
      exact ih

theorem le_last_of_hit (hq : 1 < b - d) (hh : (step b d)^[h] n = d) :
    n ≤ last b d h := by
  induction h generalizing n with
  | zero =>
    rw [iterate_zero_apply] at hh
    exact hh.le
  | succ h ih =>
    rw [iterate_succ_apply] at hh
    rw [last_succ]
    exact (upper_fiber hq (Nat.sub_le b d) _).2 (ih hh)

/-- **Sharp upper endpoint**, in closed digit form. -/
theorem last_isGreatest (hq : 1 < b - d) (hqd : b - d ≤ d) (h : ℕ) :
    IsGreatest {n : ℕ | First b d h n} (last b d h) :=
  ⟨last_first hq hqd h, fun _ h₁ => le_last_of_hit hq h₁.1⟩

/-- The edge case of digit sums. Appending zero digits does not change
the result of the first step. -/
theorem digit_sum_unbounded (hb : 1 < b) (hq : b - d = 1)
    (hn : 0 < n) (hf : First b d (h + 1) n) (K : ℕ) :
    ∃ m > K, First b d (h + 1) m := by
  have hlt : K + d < b ^ (K + d + 1) := by
    have := Nat.lt_two_pow_self (n := K + d + 1)
    exact lt_trans (by omega : K + d < K + d + 1)
      (lt_of_lt_of_le this (Nat.pow_le_pow_left hb _))
  refine ⟨b ^ (K + d + 1) * n, ?_, ?_⟩
  · exact (show K < b ^ (K + d + 1) by omega).trans_le (Nat.le_mul_of_pos_right _ hn)
  · rw [first_succ_iff] at hf ⊢
    have := Nat.le_mul_of_pos_right (b ^ (K + d + 1)) hn
    refine ⟨by omega, ?_⟩
    have hs : step b d (b ^ (K + d + 1) * n) = step b d n := by
      simpa [step, hq] using
        read_block hb 1 (K + d + 1) (by positivity : 0 < b ^ (K + d + 1)) n
    rw [hs]
    exact hf.2

end Mimic
