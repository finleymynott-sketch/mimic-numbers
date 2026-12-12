import Solution.Mean

/-!
# Digit sums with a fixed digit budget

Throughout the namespace, the base is d+1. The integer index of a row
is deliberate. A coefficient outside the support of the row is zero.
-/

namespace Mimic.DigitSum
open Finset

variable {d L n m t h : ℕ} {x y : ℤ}

def ways (d L : ℕ) (x : ℤ) : ℕ :=
  #{n ∈ range ((d+1)^L) | (readAt (d+1) 1 n : ℤ) = x}

theorem step_eq (d : ℕ) : step (d+1) d = readAt (d+1) 1 := by
  simp [step]

theorem low (hd : 0 < d) (hn : n < (d+1)^L) (a : ℕ) :
    readAt (d+1) 1 (n+(d+1)^L*a) =
      readAt (d+1) 1 n + readAt (d+1) 1 a := by
  rw [read_block (by omega) _ L hn, one_pow, one_mul]

theorem cap (hd : 0 < d) (hn : n < (d+1)^L) :
    readAt (d+1) 1 n ≤ L*d := by
  induction L generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ L ih =>
    rw [pow_succ] at hn
    have h := ih (Nat.div_lt_iff_lt_mul (show 0 < d+1 by omega) |>.mpr hn)
    have := Nat.mod_lt n (show 0 < d+1 by omega)
    rw [read_split (by omega), one_mul, Nat.succ_mul]
    omega

theorem realize (hd : 0 < d) (ht : t ≤ L*d) :
    ∃ n < (d+1)^L, readAt (d+1) 1 n = t := by
  refine ⟨smallLift (d+1) 1 t, ?_, read_smallLift (by decide) (by omega) t⟩
  have hl := (smallLift_strict (b := d+1) (q := 1) (by decide) (by omega)).monotone ht
  have he := digit_sum_lift (show 1 < d+1 by omega) L
  rw [Nat.add_sub_cancel] at he
  have := Nat.pow_pos (show 0 < d+1 by omega) (n := L)
  omega

theorem ways_pos (hd : 0 < d) :
    0 < ways d L x ↔ 0 ≤ x ∧ x ≤ ↑(L*d) := by
  rw [ways, card_pos]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hn₁, rfl⟩ := mem_filter.mp hn
    exact ⟨by omega, Int.ofNat_le.mpr (cap hd (mem_range.mp hn₁))⟩
  · rintro ⟨hx, hu⟩
    obtain ⟨n, hn, he⟩ := realize hd (L := L) (t := x.toNat) (by omega)
    exact ⟨n, mem_filter.mpr ⟨mem_range.mpr hn, by omega⟩⟩

theorem ways_zero (hd : 0 < d) (h : x < 0 ∨ ↑(L*d) < x) : ways d L x = 0 :=
  Nat.eq_zero_of_not_pos (fun hp => by have := (ways_pos hd).mp hp; omega)

theorem ways_le (d L : ℕ) (x : ℤ) : ways d L x ≤ (d+1)^L :=
  (card_le_card (filter_subset _ _)).trans (by rw [card_range])

theorem ways_start (d : ℕ) (x : ℤ) : ways d 0 x = if x = 0 then 1 else 0 := by
  rw [ways, card_filter, pow_zero, sum_range_one, read_zero, Nat.cast_zero]
  by_cases hx : x = 0
  · simp [hx]
  · rw [if_neg (Ne.symm hx), if_neg hx]

theorem ways_succ (hd : 0 < d) (L : ℕ) (x : ℤ) :
    ways d (L+1) x = ∑ i ∈ range (d+1), ways d L (x-i) := by
  simp only [ways, card_filter, pow_succ, sum_blocks]
  refine sum_congr rfl fun i hi => sum_congr rfl fun n hn => ?_
  rw [low hd (mem_range.mp hn), read_small (mem_range.mp hi), Nat.cast_add]
  simp only [eq_sub_iff_add_eq]

theorem difference (hd : 0 < d) (L : ℕ) (x : ℤ) :
    ways d (L+1) (x+1) + ways d L (x-d) = ways d (L+1) x + ways d L (x+1) := by
  rw [ways_succ hd, ways_succ hd, sum_range_succ', sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, Nat.cast_zero, sub_zero]
  omega

theorem symmetry (hd : 0 < d) (L : ℕ) (x : ℤ) :
    ways d L (↑(L*d)-x) = ways d L x := by
  induction L generalizing x with
  | zero => simp [ways_start]
  | succ L ih =>
    rw [ways_succ hd, ways_succ hd]
    apply sum_bij (fun i _ => d-i)
    · exact fun _ _ => mem_range.mpr (by omega)
    · intro i hi j hj he
      have := mem_range.mp hi
      have := mem_range.mp hj
      omega
    · intro j hj
      have := mem_range.mp hj
      exact ⟨d-j, mem_range.mpr (by omega), by omega⟩
    · intro i hi
      have := mem_range.mp hi
      rw [Nat.succ_mul, show (↑(L*d+d) : ℤ) - x - i =
          ↑(L*d) - (x - ↑(d-i : ℕ)) by omega]
      exact ih _

/-- Summing over rows is the same as summing over all strings. -/
theorem group {R : Type*} [AddCommMonoid R] (hd : 0 < d) (L : ℕ) (g : ℕ → R) :
    ∑ t ∈ range (L*d+1), ways d L t • g t =
      ∑ n ∈ range ((d+1)^L), g (readAt (d+1) 1 n) := by
  simp only [ways, card_filter, sum_smul, Nat.cast_inj, ite_smul, one_smul, zero_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  rw [sum_ite_eq, if_pos (mem_range.mpr (Nat.lt_succ_iff.mpr (cap hd (mem_range.mp hn))))]

theorem total (hd : 0 < d) (L : ℕ) :
    ∑ t ∈ range (L*d+1), ways d L t = (d+1)^L := by
  simpa using group hd L (fun _ => (1 : ℕ))

/-- Immediate padding by zeroes. -/
theorem ways_mono {M : ℕ} (hl : L ≤ M) (d : ℕ) (x : ℤ) :
    ways d L x ≤ ways d M x := by
  apply card_le_card
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le
    (Nat.pow_le_pow_right (by omega) hl)), he⟩

theorem concat (hd : 0 < d) (L M : ℕ) (x y : ℤ) :
    ways d L x * ways d M y ≤ ways d (L+M) (x+y) := by
  rw [ways, ways, ways, ← card_product, pow_add]
  apply card_le_card_of_injOn (fun p => p.1 + (d+1)^L * p.2)
  · intro p hp
    obtain ⟨hl, hr⟩ := mem_product.mp hp
    obtain ⟨hn, hx⟩ := mem_filter.mp hl
    obtain ⟨hm, hy⟩ := mem_filter.mp hr
    have hn := mem_range.mp hn
    have hb := Nat.mul_le_mul_left ((d+1)^L) (mem_range.mp hm)
    rw [Nat.mul_succ] at hb
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega), by rw [low hd hn, Nat.cast_add, hx, hy]⟩
  · intro p hp q hq he
    have hp' := mem_range.mp (mem_filter.mp (mem_product.mp hp).1).1
    have hq' := mem_range.mp (mem_filter.mp (mem_product.mp hq).1).1
    dsimp only at he
    have hu := congrArg (· % (d+1)^L) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp', Nat.mod_eq_of_lt hq'] at hu
    rw [hu] at he
    exact Prod.ext hu (Nat.mul_left_cancel (by positivity) (Nat.add_left_cancel he))

theorem concat_pow (hd : 0 < d) (L t k : ℕ) :
    ways d L t ^ k ≤ ways d (k*L) (↑(k*t)) := by
  induction k with
  | zero => simp [ways_start]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul k t, Nat.cast_add]
    exact (Nat.mul_le_mul_right _ ih).trans (concat hd _ _ _ _)

end Mimic.DigitSum
