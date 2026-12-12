import Solution.Signed.Basic

/-!
# Signed coefficient law

Use the same Laurent product, now with integer evaluation weights.
Only positive final targets are extracted. A negative intermediate
exponent cannot match the following row's nonnegative input.
-/

namespace Mimic.Signed.Formula

open Function Finset Mimic.Formula AddMonoidAlgebra

def weight (i x : ℕ) (y : ℤ) : Exp := Pi.single (i + 1) y - axis i x

noncomputable section

/-- One row in the product, made only from bounded geometric sums. -/
def row (b : ℕ) (q : ℤ) (L i : ℕ) : Series :=
  ∏ j ∈ range L, ∑ a ∈ range b, single (weight i (a * b ^ j) (a * q ^ j)) 1

/-- Multiply by the geometric sum corresponding to the inclusive cutoff. -/
def product (b : ℕ) (q : ℤ) (L h X : ℕ) : Series :=
  (∑ r ∈ range (X + 1), single (axis 0 r) 1) * ∏ i ∈ range h, row b q L i

/-- Coefficient with final exponent t and all other exponents zero. -/
def mass (b : ℕ) (q : ℤ) (L h X t : ℕ) : ℕ := (product b q L h X).coeff (axis h t)

variable {b d L X h n : ℕ} {q : ℤ}

/-- Expand one row, identifying each digit string with its ordinary value. -/
theorem row_expansion (hb : 1 < b) (q : ℤ) (L i : ℕ) :
    row b q L i = ∑ x ∈ range (b ^ L), single (weight i x (readZ b q x)) 1 := by
  induction L with
  | zero =>
    simp [row, weight, axis]
    rfl
  | succ L ih =>
    rw [row, prod_range_succ, ← row, ih, mul_comm, sum_mul_sum, pow_succ b L, sum_blocks]
    refine sum_congr rfl ?_
    intro a ha
    refine sum_congr rfl ?_
    intro x hx
    rw [read_block hb q L (mem_range.mp hx), read_small q (mem_range.mp ha),
      single_mul_single, one_mul, mul_comm a (b ^ L), mul_comm (a : ℤ) (q ^ L)]
    congr 1
    simp only [weight, axis_add, Pi.single_add]
    funext u
    simp only [Pi.sub_apply, Pi.add_apply]
    omega

/-- A row cannot create a nonzero exponent beyond its last column. -/
theorem vanishes (hb : 1 < b) (q : ℤ) (L h X : ℕ) (v : Exp) (j : ℕ) (hj : h < j)
    (hv : v j ≠ 0) : (product b q L h X).coeff v = 0 := by
  classical
  induction h generalizing v with
  | zero =>
    rw [product, range_zero, prod_empty, mul_one, coeff_sum, Finsupp.finsetSum_apply]
    refine sum_eq_zero ?_
    intro n _
    have hne : axis 0 n ≠ v := fun he => hv (by
      rw [← he]
      simp [axis, hj.ne'])
    simp [hne]
  | succ h ih =>
    rw [product, prod_range_succ, ← mul_assoc, ← product, row_expansion hb, mul_sum,
      coeff_sum, Finsupp.finsetSum_apply]
    refine sum_eq_zero ?_
    intro n _
    rw [coeff_mul_single_apply, mul_one]
    apply ih _ (by omega)
    simpa [weight, axis, Pi.single_apply, show j ≠ h + 1 by omega, show j ≠ h by omega] using hv

/-- Coefficient extraction eliminates the final row. -/
theorem mass_succ (hb : 1 < b) (q : ℤ) (L h X t : ℕ) :
    mass b q L (h + 1) X t =
      ∑ n ∈ range (b ^ L), if readZ b q n = ↑t then mass b q L h X n else 0 := by
  rw [mass, product, prod_range_succ, ← mul_assoc, ← product, row_expansion hb, mul_sum,
    coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl ?_
  intro n _
  rw [coeff_mul_single_apply, mul_one]
  by_cases he : readZ b q n = ↑t
  · rw [if_pos he, he, weight, neg_sub, ← axis, add_sub_cancel]
    rfl
  · rw [if_neg he]
    apply vanishes hb q L h X _ (h + 1) (by omega)
    simp only [weight, axis, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply]
    simp
    omega

theorem iter_le_abs (hz : |(b : ℤ) - d| ≤ b) (h n : ℕ) : (step b d)^[h] n ≤ n := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [iterate_succ_apply', step, Int.toNat_le]
    exact ((le_abs_self _).trans (read_abs_le hz _)).trans (by exact_mod_cast ih)

/-- A boundary at zero prevents all negative or zero intermediate results
from contributing to a positive final coefficient. -/
theorem mass_eq (hb : 1 < b) (hz : |(b : ℤ) - d| ≤ b) (h t : ℕ) (ht : 0 < t)
    (hX : X < b ^ L) :
    mass b ((b : ℤ) - d) L h X t =
      ∑ n ∈ range (X + 1), if (step b d)^[h] n = t then 1 else 0 := by
  classical
  induction h generalizing t with
  | zero =>
    rw [mass, product, range_zero, prod_empty, mul_one, coeff_sum, Finsupp.finsetSum_apply]
    refine sum_congr rfl ?_
    intro n _
    by_cases he : n = t <;> simp [axis_inj, he]
  | succ h ih =>
    rw [mass_succ hb]
    calc
      _ = ∑ u ∈ range (b ^ L), ∑ n ∈ range (X + 1),
          if (step b d)^[h] n = u then (if step b d u = t then 1 else 0) else 0 := by
        refine sum_congr rfl ?_
        intro u _
        simp only [← step_eq_iff ht]
        by_cases hu : step b d u = t
        · have hp : 0 < u := by
            by_contra! hn
            rw [Nat.eq_zero_of_le_zero hn, step_zero] at hu
            omega
          simp [hu, ih u hp]
        · simp [hu]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro n hn
        have hm : (step b d)^[h] n ∈ range (b ^ L) := mem_range.mpr
          (lt_of_le_of_lt (iter_le_abs hz h n)
            (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hn)) hX))
        rw [sum_ite_eq, if_pos hm, iterate_succ_apply']

end
end Mimic.Signed.Formula
