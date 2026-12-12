import Solution.Distribution

/-!
# The positive-input interpretation for arbitrary divisors

Theorem 1 in the source assumes d ≤ b. The question itself says "positive
integer". For d > b digit evaluation is signed, and may leave the domain
of positive multiples. We treat this as a partial map. A nonpositive
intermediate value stops the path, with no height. The sentinel 0 used
to encode that event is absorbing. `first_iff_path` justifies this encoding.
-/

namespace Mimic.Signed

open Function Finset

variable {b d n t h x : ℕ} {z : ℤ}

/-- Evaluate the digits using integer arithmetic, including negative powers
of the sign when the argument is negative. -/
def readZ (b : ℕ) (z : ℤ) (n : ℕ) : ℤ := Nat.ofDigits z (Nat.digits b n)

/-- Zero means stopped. A valid target is always positive. -/
def step (b d n : ℕ) : ℕ := (readZ b ((b : ℤ) - d) n).toNat

def First (b d h n : ℕ) : Prop :=
  (step b d)^[h] n = d ∧ ∀ j < h, (step b d)^[j] n ≠ d

instance instDecidableFirst (b d h n : ℕ) : Decidable (First b d h n) := by
  unfold First
  infer_instance

def count (b d h X : ℕ) : ℕ :=
  #{n ∈ range (X + 1) | 0 < n ∧ d ∣ n ∧ First b d h n}

/-- An alternative literal definition using only positive intermediate
values, and allowing the transformation only on positive multiples. -/
def Path (b d : ℕ) : ℕ → ℕ → Prop
  | 0, n => n = d
  | h + 1, n => 0 < n ∧ d ∣ n ∧ n ≠ d ∧
      ∃ t : ℕ, 0 < t ∧ readZ b ((b : ℤ) - d) n = t ∧ Path b d h t

@[simp] theorem read_zero (b : ℕ) (z : ℤ) : readZ b z 0 = 0 := by
  simp [readZ, Nat.ofDigits_eq_foldr]

@[simp] theorem step_zero (b d : ℕ) : step b d 0 = 0 := by simp [step]

theorem read_nat (b q n : ℕ) : readZ b (q : ℤ) n = (Mimic.readAt b q n : ℤ) := by
  unfold readZ Mimic.readAt
  rw [Nat.ofDigits_eq_foldr, Nat.ofDigits_eq_foldr]
  induction b.digits n with
  | nil => rfl
  | cons i l ih => simp only [List.foldr_cons, ih, Nat.cast_id, Nat.cast_add, Nat.cast_mul]

theorem step_agrees (hdb : d ≤ b) : step b d = Mimic.step b d := by
  funext n
  rw [step, ← Nat.cast_sub hdb, read_nat, Int.toNat_natCast]
  rfl

theorem first_agrees (hdb : d ≤ b) : First b d h n ↔ Mimic.First b d h n := by
  rw [First, step_agrees hdb]
  rfl

theorem count_agrees (hdb : d ≤ b) (h X : ℕ) : count b d h X = Mimic.count b d h X := by
  simp only [count, Mimic.count, first_agrees hdb]

theorem read_small (z : ℤ) (hn : n < b) : readZ b z n = n := by
  by_cases he : n = 0
  · simp [he]
  · simp [readZ, Nat.digits_of_lt b n he hn, Nat.ofDigits_eq_foldr]

theorem read_add_mul (hb : 1 < b) (z : ℤ) (hx : x < b) (y : ℕ) :
    readZ b z (x + b * y) = x + z * readZ b z y := by
  by_cases hxy : x ≠ 0 ∨ y ≠ 0
  · simp only [readZ, Nat.digits_add b hb x y hx hxy, Nat.ofDigits_eq_foldr, List.foldr_cons]
  · push Not at hxy
    simp [hxy.1, hxy.2]

theorem read_split (hb : 1 < b) (z : ℤ) (n : ℕ) :
    readZ b z n = ↑(n % b) + z * readZ b z (n / b) := by
  simpa only [Nat.mod_add_div] using read_add_mul hb z (Nat.mod_lt n (by omega : 0 < b)) (n / b)

theorem read_block (hb : 1 < b) (z : ℤ) (k : ℕ) (hx : x < b ^ k) (y : ℕ) :
    readZ b z (x + b ^ k * y) = readZ b z x + z ^ k * readZ b z y := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    have hb0 : 0 < b := by omega
    have hx' : x / b < b ^ k := (Nat.div_lt_iff_lt_mul hb0).2 (by rwa [← pow_succ])
    have he : x + b ^ (k + 1) * y = x % b + b * (x / b + b ^ k * y) := by
      rw [pow_succ', Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div, mul_assoc]
    rw [he, read_add_mul hb z (Nat.mod_lt x hb0), ih hx', read_split hb z x, pow_succ]
    ring

theorem read_abs_le (hz : |z| ≤ b) (n : ℕ) : |readZ b z n| ≤ (n : ℤ) := by
  have he : readZ b (b : ℤ) n = n := by simp [read_nat, Mimic.readAt, Nat.ofDigits_digits]
  rw [← he]
  unfold readZ
  simp only [Nat.ofDigits_eq_foldr]
  induction b.digits n with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons]
    apply (abs_add_le ..).trans
    rw [Int.abs_natCast, abs_mul]
    exact add_le_add le_rfl (mul_le_mul hz ih (abs_nonneg _) (by positivity))

theorem read_mod (b d n : ℕ) : readZ b ((b : ℤ) - d) n ≡ (n : ℤ) [ZMOD d] := by
  have he : readZ b (b : ℤ) n = n := by simp [read_nat, Mimic.readAt, Nat.ofDigits_digits]
  rw [← he]
  have hmod : (b : ℤ) - d ≡ (b : ℤ) [ZMOD d] := Int.sub_emod_right _ _
  simp only [readZ, Nat.ofDigits_eq_foldr]
  induction b.digits n with
  | nil => exact Int.ModEq.refl 0
  | cons i l ih => exact (Int.ModEq.refl _).add (hmod.mul ih)

theorem step_eq_iff (ht : 0 < t) :
    step b d n = t ↔ readZ b ((b : ℤ) - d) n = t := by unfold step; omega

@[simp] theorem first_zero : First b d 0 n ↔ n = d := by simp [First]

theorem first_succ : First b d (h + 1) n ↔ n ≠ d ∧ First b d h (step b d n) := by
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

theorem hit_valid (hd : 0 < d) (he : (step b d)^[h] n = d) : 0 < n ∧ d ∣ n := by
  induction h generalizing n with
  | zero => rw [iterate_zero_apply] at he; subst n; exact ⟨hd, dvd_refl _⟩
  | succ h ih =>
    rw [iterate_succ_apply] at he
    obtain ⟨hp, hm⟩ := ih he
    have hmod := read_mod b d n
    rw [(step_eq_iff hp).mp rfl, Int.natCast_modEq_iff] at hmod
    constructor
    · by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn] at hp
    · exact Nat.dvd_of_mod_eq_zero ((show n % d = step b d n % d from hmod.symm).trans
        (Nat.mod_eq_zero_of_dvd hm))

theorem first_iff_path (hd : 0 < d) : First b d h n ↔ Path b d h n := by
  induction h generalizing n with
  | zero => rw [first_zero, Path]
  | succ h ih =>
    rw [Path]
    constructor
    · intro hf
      obtain ⟨hp, hm⟩ := hit_valid hd hf.1
      obtain ⟨hn, hg⟩ := first_succ.mp hf
      have ht := (hit_valid hd hg.1).1
      exact ⟨hp, hm, hn, _, ht, (step_eq_iff ht).mp rfl, ih.mp hg⟩
    · rintro ⟨_, _, hn, t, ht, he, hh⟩
      rw [first_succ, (step_eq_iff ht).mpr he]
      exact ⟨hn, ih.mpr hh⟩

end Mimic.Signed
