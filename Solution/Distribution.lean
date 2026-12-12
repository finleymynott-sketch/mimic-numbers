import Solution.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A closed coefficient formula for the entire distribution

Use Laurent monomials in z₀, z₁, ... . In row i the digit a in position j
contributes exponent -a bʲ in column i and +a qʲ in column i+1.
The product depends only on b, q, the digit budget, the cutoff and the height.
It uses neither the digit map nor hitting times. Taking one coefficient
imposes *all* the transitions simultaneously.
-/

namespace Mimic

open Function Finset

/-- Group a sum into consecutive blocks of length m. -/
theorem sum_blocks {R : Type*} [AddCommMonoid R] (m k : ℕ) (g : ℕ → R) :
    ∑ n ∈ range (m * k), g n = ∑ a ∈ range k, ∑ r ∈ range m, g (r + m * a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [Nat.add_comm (m * k)]

namespace Formula

open AddMonoidAlgebra

/-- Integer exponent vectors. All monomials used here have finite support. -/
abbrev Exp := ℕ → ℤ
/-- Natural coefficients and multiplication by convolution of exponents. -/
abbrev Series := AddMonoidAlgebra ℕ Exp

def axis (i t : ℕ) : Exp := Pi.single i (t : ℤ)
def weight (i x y : ℕ) : Exp := axis (i + 1) y - axis i x

noncomputable section

/-- One row in the product, made only from bounded geometric sums. -/
def row (b q L i : ℕ) : Series :=
  ∏ j ∈ range L, ∑ a ∈ range b, single (weight i (a * b ^ j) (a * q ^ j)) 1

/-- Multiply by the geometric sum corresponding to the inclusive cutoff. -/
def product (b q L h X : ℕ) : Series :=
  (∑ r ∈ range (X + 1), single (axis 0 r) 1) * ∏ i ∈ range h, row b q L i

/-- Coefficient with final exponent t and all other exponents zero. -/
def mass (b q L h X t : ℕ) : ℕ := (product b q L h X).coeff (axis h t)

variable {b d q L X h n : ℕ}

theorem axis_add (i x y : ℕ) : axis i (x + y) = axis i x + axis i y := by
  simp only [axis, Nat.cast_add, Pi.single_add]

theorem axis_inj (i : ℕ) {x y : ℕ} : axis i x = axis i y ↔ x = y := by
  constructor
  · intro he
    have := congrFun he i
    simpa [axis] using this
  · exact congrArg (axis i)

/-- Expand one row, identifying each digit string with its ordinary value. -/
theorem row_expansion (hb : 1 < b) (q L i : ℕ) :
    row b q L i = ∑ x ∈ range (b ^ L), single (weight i x (readAt b q x)) 1 := by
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
    rw [read_block hb q L (mem_range.mp hx), read_small (mem_range.mp ha),
      single_mul_single, one_mul, mul_comm a (b ^ L), mul_comm a (q ^ L)]
    congr 1
    simp only [weight, axis_add]
    funext u
    simp only [Pi.sub_apply, Pi.add_apply]
    omega

/-- A row cannot create a nonzero exponent beyond its last column. -/
theorem vanishes (hb : 1 < b) (q L h X : ℕ) (v : Exp) (j : ℕ) (hj : h < j)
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
theorem mass_succ (hb : 1 < b) (q L h X t : ℕ) :
    mass b q L (h + 1) X t =
      ∑ n ∈ range (b ^ L), if readAt b q n = t then mass b q L h X n else 0 := by
  rw [mass, product, prod_range_succ, ← mul_assoc, ← product, row_expansion hb, mul_sum,
    coeff_sum, Finsupp.finsetSum_apply]
  refine sum_congr rfl ?_
  intro n _
  rw [coeff_mul_single_apply, mul_one]
  by_cases he : readAt b q n = t
  · rw [if_pos he, he, weight, neg_sub, add_sub_cancel]
    rfl
  · rw [if_neg he]
    apply vanishes hb q L h X _ (h + 1) (by omega)
    simp only [weight, axis, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.single_apply]
    simp
    omega

/-- The coefficient is the number of inputs mapped to t by exactly h
applications. No assumption about t being a fixed point is needed. -/
theorem mass_eq (hb : 1 < b) (hq : q ≤ b) (h t : ℕ) (hX : X < b ^ L) :
    mass b q L h X t =
      ∑ n ∈ range (X + 1), if (readAt b q)^[h] n = t then 1 else 0 := by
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
          if (readAt b q)^[h] n = u then (if readAt b q u = t then 1 else 0) else 0 := by
        refine sum_congr rfl ?_
        intro u _
        by_cases hu : readAt b q u = t
        · simp [hu, ih u]
        · simp [hu]
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl ?_
        intro n hn
        have hle : (readAt b q)^[h] n ≤ n := by
          have hh := iter_le b (b - q) h n
          simpa only [step, Nat.sub_sub_self hq] using hh
        have hm : (readAt b q)^[h] n ∈ range (b ^ L) := mem_range.mpr
          (lt_of_le_of_lt hle (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hn)) hX))
        rw [sum_ite_eq, if_pos hm, iterate_succ_apply']

end

end Formula

open Formula

variable {b d h X L : ℕ}

/-- One coefficient for a cumulative count. -/
noncomputable def cumulative (b d L h X : ℕ) : ℕ :=
  mass b (b - d) L h X d

theorem cumulative_eq (hb : 1 < b) (hX : X < b ^ L) (d h : ℕ) :
    cumulative b d L h X =
      ∑ n ∈ range (X + 1), if (step b d)^[h] n = d then 1 else 0 :=
  mass_eq hb (Nat.sub_le b d) h d hX

/-- Closed formula for a height bin. The isolated case d=b needs a special
rule because the digit map then sends its target to zero. -/
noncomputable def bin (b d L h X : ℕ) : ℕ :=
  if h = 0 then (if d ≤ X then 1 else 0)
  else if d = b then 0
  else cumulative b d L h X - cumulative b d L (h - 1) X

@[simp] theorem count_zero (hd : 0 < d) (b X : ℕ) :
    count b d 0 X = if d ≤ X then 1 else 0 := by
  rw [count, card_filter]
  have he : ∀ n : ℕ, (0 < n ∧ d ∣ n ∧ First b d 0 n) ↔ n = d := by
    intro n
    rw [first_zero_iff]
    exact ⟨fun h => h.2.2, fun he => by subst n; exact ⟨hd, dvd_refl _, rfl⟩⟩
  simp only [he]
  rw [sum_ite_eq' _ d (fun _ => 1)]
  simp

theorem cumulative_add_count (hb : 1 < b) (hd : 0 < d) (hdb : d < b) (hX : X < b ^ L)
    (h : ℕ) :
    cumulative b d L h X + count b d (h + 1) X = cumulative b d L (h + 1) X := by
  rw [cumulative_eq hb hX, cumulative_eq hb hX, count, card_filter, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro n _
  by_cases hp : (step b d)^[h] n = d
  · have hn := hit_persists hdb (Nat.le_succ h) hp
    simp [first_succ_iff_hits hdb, hp, hn]
  · by_cases hn : (step b d)^[h + 1] n = d
    · obtain ⟨hpos, hdv⟩ := hit_valid hd hdb.le hn
      simp [first_succ_iff_hits hdb, hp, hn, hpos, hdv]
    · simp only [first_succ_iff_hits hdb, hp, hn, false_and, and_false, if_false, add_zero]

/-- **Exact distribution theorem.** This holds for every base and divisor in
the stated domain, every height and every cutoff, including partial blocks. -/
theorem distribution (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) (hX : X < b ^ L) (h : ℕ) :
    count b d h X = bin b d L h X := by
  cases h with
  | zero => simp [bin, count_zero hd]
  | succ h =>
    rcases hdb.eq_or_lt with he | hlt
    · subst d
      simp [count, bin, isolated_equal hb]
    · simp only [bin, Nat.succ_ne_zero, if_false, hlt.ne, Nat.add_sub_cancel]
      have := cumulative_add_count hb hd hlt hX h
      omega

end Mimic
