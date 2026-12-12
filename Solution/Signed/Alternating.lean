import Solution.Thin
import Solution.Signed.Basic

/-!
# Alternating sums of digits

Complementing the digits in the negative positions changes an alternating
digit sum into an ordinary one up to translation. The smoothing estimate
is uniform in this translation, even near the boundary of the positive
half-line.
-/

namespace Mimic.Signed

open Finset Function Smoothing

variable {b w : ℕ} {f : ℕ → ℝ} {ε : ℝ}

/-- Complement precisely the odd-position digits. Instead of constructing a
permutation of all strings, reverse the corresponding one-digit sums. -/
theorem reflect_odd_digits (hb : 1 < b) (k : ℕ) (g : ℤ → ℝ) :
    ∃ c : ℤ, ∀ z : ℤ,
      ∑ i ∈ range (b ^ k), g (z + readZ b (-1) i) =
      ∑ i ∈ range (b ^ k), g (z + c + (Mimic.readAt b 1 i : ℤ)) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    have he (z : ℤ) :
        ∑ i ∈ range (b ^ (k+1)), g (z + readZ b (-1) i) =
        ∑ a ∈ range b, ∑ i ∈ range (b ^ k),
          g (z + (-1 : ℤ)^k * a + c + (Mimic.readAt b 1 i : ℤ)) := by
      rw [pow_succ, sum_blocks]
      apply sum_congr rfl
      intro a ha
      rw [← hc]
      apply sum_congr rfl
      intro i hi
      rw [read_block hb _ k (mem_range.mp hi), read_small _ (mem_range.mp ha)]
      congr 1
      ring
    have hpos (z : ℤ) :
        ∑ i ∈ range (b ^ (k+1)), g (z + (Mimic.readAt b 1 i : ℤ)) =
        ∑ a ∈ range b, ∑ i ∈ range (b ^ k),
          g (z + a + (Mimic.readAt b 1 i : ℤ)) := by
      rw [pow_succ, sum_blocks]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro i hi
      rw [Mimic.read_block hb 1 k (mem_range.mp hi), Mimic.read_small (mem_range.mp ha),
        one_pow, one_mul, Nat.cast_add]
      congr 1
      ring
    rcases neg_one_pow_eq_or ℤ k with hp | hn
    · refine ⟨c, ?_⟩
      intro z
      rw [he, hpos]
      apply sum_congr rfl
      intro a _
      rw [hp, one_mul, add_right_comm z _ c]
    · refine ⟨c - ((b : ℤ) - 1), ?_⟩
      intro z
      rw [he, hpos, ← sum_range_reflect
        (fun a => ∑ i ∈ range (b ^ k),
          g (z + (c - ((b : ℤ) - 1)) + a + (Mimic.readAt b 1 i : ℤ))) b]
      apply sum_congr rfl
      intro a ha
      have hl := mem_range.mp ha
      rw [hn, show z + -1 * (a : ℤ) + c =
        z + (c - ((b : ℤ) - 1)) + ↑(b-1-a) by omega]

theorem shift_half_line (hf : ∀ n, 0 ≤ f n) (hz : f 0 = 0) (w : ℕ) (u : ℤ) (x : ℕ) :
    avg w (fun n => f (u + n).toNat) x ≤ avg w f (u + x).toNat := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hu : 0 ≤ u + x
  · apply sum_le_sum
    intro i _
    exact le_of_eq (congrArg f (by omega : (u + ↑(x+i)).toNat = (u + x).toNat + i))
  let t := (-(u + x)).toNat
  rw [Int.toNat_of_nonpos (by omega : u + x ≤ 0)]
  simp only [zero_add]
  by_cases ht : w ≤ t
  · apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    have he : (u + ↑(x+i)).toNat = 0 := by unfold t at ht; omega
    rw [he, hz]
    exact hf _
  calc
    _ = ∑ i ∈ range (w-t), f i := by
      conv_lhs => rw [← Nat.add_sub_of_le (by omega : t ≤ w), sum_range_add]
      rw [sum_eq_zero, zero_add]
      · apply sum_congr rfl
        intro i _
        exact congrArg f (by unfold t; omega : (u + ↑(x + (t+i))).toNat = i)
      · intro i hi
        have := mem_range.mp hi
        have he : (u + ↑(x+i)).toNat = 0 := by unfold t at this; omega
        rw [he, hz]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le ..)) (fun i _ _ => hf i)

/-- One value of k works for all translations of the same sparse set. -/
theorem smooth_signed_shifts (hb : 1 < b) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hz : f 0 = 0) (ht : Thin f) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ u : ℤ, (avg b)^[k] (fun n => f (u+n).toNat) 0 ≤ ε := by
  obtain ⟨w, hw, hc⟩ := ht (ε / 2) (by positivity)
  let δ : ℝ := (ε / 2) / w
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * b : ℝ) / δ ^ 2)
  have hh : 2 * b ≤ ((k : ℝ) + 1) * δ ^ 2 := by
    have ha := (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp hk
    linarith [sq_nonneg δ]
  refine ⟨k, ?_⟩
  intro u
  have hg (x : ℕ) : avg w (fun n => f (u + n).toNat) x ≤ ε/2 :=
    (shift_half_line (fun n => (hf n).1) hz w u x).trans (hc _)
  have hfg (n : ℕ) : 0 ≤ f (u + n).toNat ∧ f (u + n).toNat ≤ 1 := hf _
  have hm : w * δ = ε / 2 := mul_div_cancel₀ _ (by positivity : (w : ℝ) ≠ 0)
  exact (avg_smooth hb hfg hw hg hδ.le hh 0).trans (by linarith)

theorem alternating_preimage (hb : 1 < b) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hz : f 0 = 0) (ht : Thin f) :
    Thin (fun n => f (readZ b (-1) n).toNat) := by
  intro ε hε
  obtain ⟨k, hk⟩ := smooth_signed_shifts hb hf hz ht (show 0 < ε / 2 by positivity)
  obtain ⟨c, hc⟩ := reflect_odd_digits hb k (fun z => f z.toNat)
  have hw : 0 < b^k := by positivity
  refine ⟨b^k, hw, ?_⟩
  have ha (a : ℕ) :
      avg (b^k) (fun n => f (readZ b (-1) n).toNat) (b^k*a) ≤ ε / 2 := by
    let z := (-1 : ℤ)^k * readZ b (-1) a
    apply (avg_bound hw _).mpr
    calc
      _ = ∑ i ∈ range (b^k), f (z + readZ b (-1) i).toNat := by
        apply sum_congr rfl
        intro i hi
        rw [add_comm (b^k*a), read_block hb _ k (mem_range.mp hi), add_comm]
      _ = ∑ i ∈ range (b^k), f (z + c + (Mimic.readAt b 1 i : ℤ)).toNat := hc z
      _ = (b : ℝ)^k * (avg b)^[k] (fun n => f (z+c+n).toNat) 0 := by
        simpa only [zero_add] using digit_convolution hb k (fun n => f (z+c+n).toNat) 0
      _ ≤ _ := by
        rw [Nat.cast_pow, mul_comm (ε/2)]
        exact mul_le_mul_of_nonneg_left (hk (z+c)) (by positivity)
  intro x
  exact (shift_aligned hw (fun _ => (hf _).1) ha x).trans (by linarith)

end Mimic.Signed
