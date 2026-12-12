import Solution.Lower
import Solution.Thin

/-!
# Limiting distribution on bounded height intervals

In every sufficiently long interval of consecutive multiples of d, the
fraction of inputs of height at most any fixed H is arbitrarily small,
uniformly in where the interval starts. In the terminating regime the
height thus escapes to infinity in probability.
-/

namespace Mimic

open Function Finset Smoothing Filter
open scoped Topology

variable {b d h n : ℕ}

/-- A height no greater than h exists. This is false for an undefined height. -/
def By (b d h n : ℕ) : Prop := ∃ j ≤ h, First b d j n

instance instDecidableBy (b d h n : ℕ) : Decidable (By b d h n) := by
  unfold By
  infer_instance

theorem by_iff_hit (hd : d < b) : By b d h n ↔ (step b d)^[h] n = d := by
  constructor
  · rintro ⟨j, hj, hf⟩
    exact hit_persists hd hj hf.1
  · exact first_of_hit

theorem by_equal_iff (hb : 1 < b) : By b b h n ↔ n = b := by
  constructor
  · rintro ⟨j, _, hf⟩
    exact ((isolated_equal hb).mp hf).1
  · intro hn
    exact ⟨0, Nat.zero_le _, first_zero_iff.mpr hn⟩

theorem by_valid (hd : 0 < d) (hdb : d ≤ b) (hh : By b d h n) : 0 < n ∧ d ∣ n := by
  obtain ⟨j, _, hf⟩ := hh
  exact hit_valid hd hdb hf.1

/-- Count all inputs up to X whose height exists and is at most h. -/
def byCount (b d h X : ℕ) := #{n ∈ range (X + 1) | By b d h n}

/-- Count such inputs among the N multiples d(x+1),...,d(x+N). -/
def window (b d h x N : ℕ) :=
  #{i ∈ range N | By b d h (d * (x + 1 + i))}

theorem byCount_eq (hb : 1 < b) (hdb : d < b) {X L : ℕ} (hX : X < b ^ L) (h : ℕ) :
    byCount b d h X = cumulative b d L h X := by
  rw [byCount, card_filter, cumulative_eq hb hX]
  refine sum_congr rfl ?_
  intro n _
  by_cases he : (step b d)^[h] n = d <;> simp only [by_iff_hit hdb, he, if_true, if_false]

theorem byCount_add_count (hb : 1 < b) (hd : 0 < d) (hdb : d < b) (X h : ℕ) :
    byCount b d h X + count b d (h + 1) X = byCount b d (h + 1) X := by
  have hX := Nat.lt_base_pow_length_digits (m := X) hb
  rw [byCount_eq hb hdb hX, byCount_eq hb hdb hX]
  exact cumulative_add_count hb hd hdb hX h

noncomputable section

def flag (b d h n : ℕ) : ℝ := if By b d h n then 1 else 0

theorem flag_bounds (b d h n : ℕ) : 0 ≤ flag b d h n ∧ flag b d h n ≤ 1 := by
  unfold flag
  split <;> simp

theorem digit_thin (hb : 1 < b) (hq : b - d = 1) (h : ℕ) : Thin (flag b d h) := by
  have hd : d < b := by omega
  induction h with
  | zero =>
    apply thin_bounded_support (m := d) (fun n => (flag_bounds b d 0 n).2)
    intro n hn
    simp [flag, by_iff_hit hd, hn.ne']
  | succ h ih =>
    have hi : flag b d (h + 1) = fun n => flag b d h (readAt b 1 n) := by
      funext n
      simp only [flag, by_iff_hit hd, iterate_succ_apply, step, hq]
    rw [hi]
    exact ih.digit_preimage hb (flag_bounds b d h)

theorem heights_thin (hb : 1 < b) (hdb : d ≤ b) (h : ℕ) : Thin (flag b d h) := by
  rcases hdb.eq_or_lt with he | hd
  · subst d
    apply thin_bounded_support (m := b) (fun n => (flag_bounds b b h n).2)
    intro n hn
    simp [flag, by_equal_iff hb, hn.ne']
  by_cases hq : b - d = 1
  · exact digit_thin hb hq h
  have hq' : 1 < b - d := by omega
  apply thin_bounded_support (m := last b d h) (fun n => (flag_bounds b d h n).2)
  intro n hn
  have hn' : ¬ By b d h n := fun hh => hn.not_ge
    (le_last_of_hit hq' ((by_iff_hit hd).mp hh))
  exact if_neg hn'

/-- **Uniform escape from every bounded height range**, even when
each individual positive-height fiber is infinite (digit sums). -/
theorem uniform_density_zero (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ℕ, 0 < W ∧ ∀ N ≥ W, ∀ x, (window b d h x N : ℝ) ≤ ε * N := by
  simpa only [window, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, flag]
    using (heights_thin hb hdb h).on_multiples (fun _ => (flag_bounds ..).1) hd hε

/-- In particular the empirical cumulative distribution tends to zero
at every fixed height, for any choice of moving origin. -/
theorem moving_density_zero (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b)
    (h : ℕ) (x : ℕ → ℕ) :
    Tendsto (fun N : ℕ => (window b d h (x N) N : ℝ) / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨W, hW, hu⟩ := uniform_density_zero hb hd hdb h (show 0 < ε / 2 by positivity)
  refine ⟨W, ?_⟩
  intro N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (hW.trans_le hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ hp).mpr (hu N hN (x N))).trans_lt (by linarith)

end
end Mimic
