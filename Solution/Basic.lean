import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Mimic numbers

Read the digits of a natural number in base `b` at the argument `q`.
The mimic transformation for divisor `d` uses `q = b - d`.
Throughout, the zeroth iterate is the identity. There is no assigned
height when the orbit misses its target.
-/

namespace Mimic

open Function Finset

/-- Evaluate the ordinary, least-significant-first base-`b` digits at `q`. -/
def readAt (b q n : ℕ) : ℕ := Nat.ofDigits q (Nat.digits b n)

/-- The paper's transformation, for a base at least two and `1 ≤ d ≤ b`. -/
def step (b d : ℕ) := readAt b (b - d)

/-- The minimum iterate taking `n` to `d` is exactly `h`. -/
def First (b d h n : ℕ) : Prop :=
  (step b d)^[h] n = d ∧ ∀ j < h, (step b d)^[j] n ≠ d

instance instDecidableFirst (b d h n : ℕ) : Decidable (First b d h n) := by
  unfold First
  infer_instance

/-- The empirical frequency count among the positive multiples of `d` at most `X`. -/
def count (b d h X : ℕ) : ℕ :=
  #{n ∈ range (X + 1) | 0 < n ∧ d ∣ n ∧ First b d h n}

variable {b d q n h x y : ℕ}

@[simp] theorem read_zero (b q : ℕ) : readAt b q 0 = 0 := by simp [readAt]

theorem read_small (hn : n < b) : readAt b q n = n := by
  by_cases he : n = 0
  · simp [he]
  · simp [readAt, Nat.digits_of_lt b n he hn]

theorem read_le (hq : q ≤ b) (n : ℕ) : readAt b q n ≤ n := by
  simpa only [readAt, Nat.ofDigits_digits] using Nat.ofDigits_monotone (b.digits n) hq

theorem read_ge (hq : b ≤ q) (n : ℕ) : n ≤ readAt b q n := by
  simpa only [readAt, Nat.ofDigits_digits] using Nat.ofDigits_monotone (b.digits n) hq

/-- Peeling the units digit, also valid with leading zeroes. -/
theorem read_add_mul (hb : 1 < b) (q : ℕ) (hx : x < b) (y : ℕ) :
    readAt b q (x + b * y) = x + q * readAt b q y := by
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · rw [readAt, Nat.digits_add b hb x y hx hxy, Nat.ofDigits_cons]
    rfl
  · push Not at hxy
    simp [hxy.1, hxy.2]

theorem read_split (hb : 1 < b) (q n : ℕ) :
    readAt b q n = n % b + q * readAt b q (n / b) := by
  simpa only [Nat.mod_add_div] using
    (read_add_mul hb q (Nat.mod_lt n (by omega : 0 < b)) (n / b))

/-- Splitting a string of digits into a prefix and a suffix. -/
theorem read_block (hb : 1 < b) (q k : ℕ) (hx : x < b ^ k) (y : ℕ) :
    readAt b q (x + b ^ k * y) = readAt b q x + q ^ k * readAt b q y := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    have hb0 : 0 < b := by omega
    have hx' : x / b < b ^ k := (Nat.div_lt_iff_lt_mul hb0).2 (by rwa [← pow_succ])
    have he : x + b ^ (k + 1) * y = x % b + b * (x / b + b ^ k * y) := by
      rw [pow_succ', Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, mul_assoc]
    rw [he, read_add_mul hb q (Nat.mod_lt x hb0), ih hx', read_split hb q x, pow_succ]
    ring

theorem read_pos (hb : 1 < b) (hq : 0 < q) (hn : 0 < n) : 0 < readAt b q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < b
    · rwa [read_small hlt]
    · rw [read_split hb q]
      exact Nat.add_pos_right _ (Nat.mul_pos hq
        (ih (n / b) (Nat.div_lt_self hn hb) (Nat.div_pos (by omega) (by omega))))

theorem read_lt (hb : 1 < b) (hq : q < b) (hn : b ≤ n) : readAt b q n < n := by
  have hs := Nat.mod_add_div n b
  have hdiv : 0 < n / b := Nat.div_pos hn (by omega)
  have ht := Nat.mul_lt_mul_of_pos_right hq hdiv
  have hw := Nat.mul_le_mul_left q (read_le hq.le (n / b))
  rw [read_split hb q]
  omega

theorem read_ge_base (hb : 1 < b) (hq : 0 < q) (hn : b ≤ n) : q ≤ readAt b q n := by
  have hw := read_pos hb hq (Nat.div_pos hn (by omega))
  rw [read_split hb q]
  exact le_trans (Nat.le_mul_of_pos_right _ hw) (Nat.le_add_left ..)

theorem step_mod (hd : d ≤ b) (n : ℕ) : step b d n ≡ n [MOD d] := by
  have he : b - d ≡ b [MOD d] := by
    show (b - d) % d = b % d
    have h := Nat.add_mod_right (b - d) d
    rwa [Nat.sub_add_cancel hd, eq_comm] at h
  simpa only [step, readAt, Nat.ofDigits_digits] using Nat.ofDigits_modEq' (b - d) b d he (b.digits n)

theorem iter_mod (hd : d ≤ b) (h n : ℕ) : (step b d)^[h] n ≡ n [MOD d] := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [iterate_succ_apply']
    exact (step_mod hd _).trans ih

theorem iter_le (b d h n : ℕ) : (step b d)^[h] n ≤ n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [iterate_succ_apply']
    exact (read_le (Nat.sub_le b d) _).trans ih

theorem hit_valid (hd : 0 < d) (hdb : d ≤ b) (hhit : (step b d)^[h] n = d) :
    0 < n ∧ d ∣ n := by
  have hmod := iter_mod hdb h n
  have hle := iter_le b d h n
  rw [hhit] at hmod hle
  exact ⟨hd.trans_le hle, Nat.dvd_of_mod_eq_zero
    (show n % d = 0 from (show n % d = d % d from hmod.symm).trans (Nat.mod_self d))⟩

theorem step_fixed (hd : d < b) : step b d d = d := read_small hd

theorem hit_persists (hd : d < b) {j : ℕ} (hj : j ≤ h) (h0 : (step b d)^[j] n = d) :
    (step b d)^[h] n = d := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [add_comm, iterate_add_apply, h0]
  exact iterate_fixed (step_fixed hd) r

@[simp] theorem first_zero_iff : First b d 0 n ↔ n = d := by simp [First]

theorem first_succ_iff :
    First b d (h + 1) n ↔ n ≠ d ∧ First b d h (step b d n) := by
  constructor
  · rintro ⟨hf, hv⟩
    exact ⟨hv 0 (by omega), by simpa only [iterate_succ_apply] using hf,
      fun j hj => by simpa only [iterate_succ_apply] using hv (j + 1) (by omega)⟩
  · rintro ⟨hne, hf, hv⟩
    refine ⟨by simpa only [iterate_succ_apply] using hf, ?_⟩
    rintro (_ | j) hj
    · exact hne
    · rw [iterate_succ_apply]
      exact hv j (by omega)

theorem first_succ_iff_hits (hd : d < b) :
    First b d (h + 1) n ↔ (step b d)^[h + 1] n = d ∧ (step b d)^[h] n ≠ d := by
  constructor
  · rintro ⟨hh, hj⟩
    exact ⟨hh, hj h (by omega)⟩
  · rintro ⟨hh, hn⟩
    exact ⟨hh, fun j hj h0 => hn (hit_persists hd (by omega : j ≤ h) h0)⟩

theorem first_unique {j : ℕ} (h₁ : First b d h n) (h₂ : First b d j n) : h = j := by
  rcases lt_trichotomy h j with hlt | he | hgt
  · exact (h₂.2 h hlt h₁.1).elim
  · exact he
  · exact (h₁.2 j hgt h₂.1).elim

theorem first_of_hit (hh : (step b d)^[h] n = d) :
    ∃ j ≤ h, First b d j n := by
  have ex : ∃ j, (step b d)^[j] n = d := ⟨h, hh⟩
  exact ⟨Nat.find ex, Nat.find_min' ex hh, Nat.find_spec ex,
    fun _ hj => Nat.find_min ex hj⟩

/-- When the new radix exceeds the target, a second input cannot hit it. -/
theorem isolated_small (hb : 1 < b) (hs : d < b - d) :
    First b d h n ↔ n = d ∧ h = 0 := by
  have hinv : ∀ x, step b d x = d → x = d := by
    intro x hx
    by_cases hxb : x < b
    · rwa [step, read_small hxb] at hx
    · have hl : b - d ≤ step b d x := read_ge_base hb (by omega) (by omega)
      omega
  have hj : ∀ j : ℕ, (step b d)^[j] n = d → n = d := by
    intro j
    induction j with
    | zero => exact id
    | succ j ih =>
      rw [iterate_succ_apply']
      intro h0
      exact ih (hinv _ h0)
  constructor
  · intro hf
    have he := hj h hf.1
    exact ⟨he, first_unique hf (first_zero_iff.mpr he)⟩
  · rintro ⟨he, rfl⟩
    exact first_zero_iff.mpr he

theorem isolated_equal (hb : 1 < b) :
    First b b h n ↔ n = b ∧ h = 0 := by
  have hlt : ∀ x, step b b x < b := by
    intro x
    rw [step, read_split hb, Nat.sub_self, zero_mul, add_zero]
    exact Nat.mod_lt _ (by omega)
  cases h with
  | zero => simp
  | succ h =>
    constructor
    · rintro ⟨hh, _⟩
      rw [iterate_succ_apply'] at hh
      exact ((hlt _).ne hh).elim
    · omega

/-- All positive multiples terminate in the nondegenerate regime. -/
theorem exists_first (hb : 1 < b) (hdb : d < b) (hqd : b - d ≤ d)
    (hn : 0 < n) (hm : d ∣ n) : ∃ h, First b d h n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n = d
    · exact ⟨0, first_zero_iff.mpr he⟩
    have hs : b ≤ n := by
      obtain ⟨k, rfl⟩ := hm
      by_cases hk : k ≤ 1
      · interval_cases k <;> simp_all
      · have := Nat.mul_le_mul_left d (by omega : 2 ≤ k)
        omega
    have hlt : step b d n < n := read_lt hb (by omega) hs
    have hp : 0 < step b d n := read_pos hb (by omega) hn
    have hm' : d ∣ step b d n := Nat.dvd_of_mod_eq_zero
      ((show step b d n % d = n % d from step_mod hdb.le n).trans (Nat.mod_eq_zero_of_dvd hm))
    obtain ⟨h, hh⟩ := ih _ hlt hp hm'
    exact ⟨h + 1, first_succ_iff.mpr ⟨he, hh⟩⟩

end Mimic
