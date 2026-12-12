import Solution.Thin

/-!
# A uniform sparsity criterion

A subset of the integers has gaps at all scales if every interval of K·w
consecutive integers contains w consecutive missing integers, with the same
K for every w ≥ 1. This implies a quantitative estimate for the number of
points in every interval, hence zero upper Banach density.
-/

namespace Mimic

open Finset Smoothing

variable {P Q : ℤ → Prop} {f : ℕ → ℝ}

/-- The integer version of uniform porosity. -/
def Gaps (P : ℤ → Prop) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ (x : ℤ) (w : ℕ), 0 < w →
    ∃ y : ℤ, x ≤ y ∧ y + w ≤ x + ↑(K*w) ∧ ∀ z : ℤ, y ≤ z → z < y + w → ¬P z

theorem Gaps.mono (hP : Gaps P) (h : ∀ x, Q x → P x) : Gaps Q := by
  obtain ⟨K, hK, hl⟩ := hP
  refine ⟨K, hK, ?_⟩
  intro x w hw
  obtain ⟨y, hy, he, hn⟩ := hl x w hw
  exact ⟨y, hy, he, fun z hz hz' hq => hn z hz hz' (h z hq)⟩

theorem gaps_singleton (a : ℤ) : Gaps (fun z => z = a) := by
  refine ⟨2, by decide, ?_⟩
  intro x w _
  by_cases ha : a < x + w
  · exact ⟨x+w, by omega, by omega, by intros; omega⟩
  · exact ⟨x, le_rfl, by omega, by intros; omega⟩

/-- Finite unions still have gaps, by nesting the two missing intervals. -/
theorem Gaps.union (hP : Gaps P) (hQ : Gaps Q) : Gaps (fun z => P z ∨ Q z) := by
  obtain ⟨K, hK, hl⟩ := hP
  obtain ⟨L, hL, hr⟩ := hQ
  refine ⟨K*L, by positivity, ?_⟩
  intro x w hw
  obtain ⟨y, hy, he, hn⟩ := hl x (L*w) (by positivity)
  obtain ⟨z, hz, hf, hm⟩ := hr y w hw
  refine ⟨z, hy.trans hz, by rw [mul_assoc]; exact hf.trans he, ?_⟩
  intro a ha ha' hp
  exact hp.elim (hn _ (hz.trans ha) (ha'.trans_le hf)) (hm _ ha ha')

/-- Among A = 2K adjacent blocks of any positive equal length, one is
wholly contained in a gap. -/
theorem Gaps.empty_block (hP : Gaps P) :
    ∃ A : ℕ, 1 < A ∧ ∀ x m : ℕ, 0 < m → ∃ j < A, ∀ i < m, ¬P ↑(x + (i + m*j)) := by
  obtain ⟨K, hK, hg⟩ := hP
  refine ⟨2*K, by omega, ?_⟩
  intro x m hm
  obtain ⟨y, hy, he, hn⟩ := hg x (2*m) (by omega)
  let t := y.toNat - x
  have ht : (↑(x + t) : ℤ) = y := by unfold t; omega
  have ht' : t + 2*m ≤ m*(2*K) := by
    rw [show m*(2*K) = K*(2*m) by ring]
    omega
  let j := t / m + 1
  have hj : t ≤ m * j ∧ m * j ≤ t + m := by
    have := Nat.div_add_mod t m
    have := Nat.mod_lt t hm
    unfold j
    rw [Nat.mul_succ]
    omega
  refine ⟨j, (Nat.mul_lt_mul_left hm).mp (by omega), ?_⟩
  intro i hi
  exact hn _ (by omega) (by omega)

/-- At scale A^k the number of points is at most (A−1)^k. -/
theorem Gaps.power_bound (hP : Gaps P) (hf : ∀ n, f n ≤ 1)
    (hs : ∀ n : ℕ, ¬P n → f n = 0) :
    ∃ A : ℕ, 1 < A ∧ ∀ k x : ℕ,
      ∑ i ∈ range (A ^ k), f (x + i) ≤ ((A : ℝ) - 1) ^ k := by
  obtain ⟨A, hA, hh⟩ := hP.empty_block
  refine ⟨A, hA, ?_⟩
  intro k
  induction k with
  | zero => intro x; simpa using hf x
  | succ k ih =>
    intro x
    obtain ⟨j, hj, hg⟩ := hh x (A ^ k) (by positivity)
    rw [pow_succ, sum_blocks]
    calc
      _ ≤ ∑ a ∈ range A, (((A : ℝ) - 1) ^ k -
          if a = j then ((A : ℝ) - 1) ^ k else 0) := by
        apply sum_le_sum
        intro a _
        by_cases he : a = j
        · subst a
          rw [if_pos rfl, sub_self, sum_eq_zero (fun i hi => hs _ (hg i (mem_range.mp hi)))]
        · rw [if_neg he, sub_zero]
          simp only [Nat.add_comm _ (A ^ k * a), ← Nat.add_assoc]
          exact ih _
      _ = _ := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_ite_eq' _ j
          (fun _ => ((A : ℝ) - 1) ^ k), if_pos (mem_range.mpr hj), pow_succ]
        ring

theorem Gaps.thin (hP : Gaps P) (hf : ∀ n, f n ≤ 1) (hs : ∀ n : ℕ, ¬P n → f n = 0) :
    Thin f := by
  obtain ⟨A, hA, hh⟩ := hP.power_bound hf hs
  have hp : 0 < (A : ℝ) := by positivity
  have hr : ((A : ℝ) - 1) / A < 1 := (div_lt_one hp).mpr (by linarith)
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hr
  refine ⟨A ^ k, by positivity, ?_⟩
  intro x
  rw [avg, Nat.cast_pow]
  rw [div_pow] at hk
  exact (div_le_div_of_nonneg_right (hh k x) (by positivity)).trans hk.le

end Mimic
