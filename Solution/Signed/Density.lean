import Solution.Signed.Alternating
import Solution.Signed.Gaps

/-!
# Uniform escape from every bounded range of defined heights

This version includes arbitrary positive divisors and stops an orbit
on its first nonpositive value. It does not assert that most inputs have
a height in regimes where the map may leave its domain.
-/

namespace Mimic.Signed

open Smoothing Filter Finset
open scoped Topology

variable {b d h n s : ℕ}

def By (b d h n : ℕ) : Prop := ∃ j ≤ h, First b d j n

instance instDecidableBy (b d h n : ℕ) : Decidable (By b d h n) := by
  unfold By
  infer_instance

def window (b d h x N : ℕ) :=
  #{i ∈ range N | By b d h (d * (x + 1 + i))}

theorem by_valid (hd : 0 < d) (hh : By b d h n) : 0 < n ∧ d ∣ n := by
  obtain ⟨j, _, hj⟩ := hh
  exact hit_valid hd hj.1

theorem by_zero : By b d 0 n ↔ n = d := by simp [By]

theorem by_succ (he : By b d (h+1) n) : n = d ∨ By b d h (step b d n) := by
  obtain ⟨j, hj, hf⟩ := he
  cases j with
  | zero => exact Or.inl (first_zero.mp hf)
  | succ j => exact Or.inr ⟨j, by omega, (first_succ.mp hf).2⟩

theorem gaps_by (hb : 1 < b) (hs : 1 < s) (hsb : s ≤ b) (h : ℕ) :
    Gaps (fun z => By b (b+s) h z.toNat) := by
  induction h with
  | zero =>
    apply (gaps_first hb hs hsb 0).mono
    intro z hz
    exact first_zero.mpr (by_zero.mp hz)
  | succ h ih =>
    apply (ih.union (gaps_first hb hs hsb (h+1))).mono
    rintro z ⟨j, hj, hh⟩
    by_cases he : j = h+1
    · exact Or.inr (he ▸ hh)
    · exact Or.inl ⟨j, by omega, hh⟩

noncomputable section

def flag (b d h n : ℕ) : ℝ := if By b d h n then 1 else 0

theorem flag_bounds (b d h n : ℕ) : 0 ≤ flag b d h n ∧ flag b d h n ≤ 1 := by
  unfold flag
  split <;> simp

theorem height_zero_thin (b d : ℕ) : Thin (flag b d 0) := by
  apply thin_bounded_support (m := d) (fun _ => (flag_bounds ..).2)
  intro n hn
  exact if_neg (fun h => hn.ne' (by_zero.mp h))

theorem alternating_thin (hb : 1 < b) (h : ℕ) : Thin (flag b (b+1) h) := by
  induction h with
  | zero => exact height_zero_thin b (b+1)
  | succ h ih =>
    have hz : flag b (b+1) h 0 = 0 := if_neg
      (fun hh => (Nat.lt_irrefl 0) (by_valid (by omega) hh).1)
    have ht := alternating_preimage hb (flag_bounds b (b+1) h) hz ih
    apply ((height_zero_thin b (b+1)).add ht (fun _ => (flag_bounds ..).1)
      (fun _ => (flag_bounds ..).1)).mono
    intro n
    by_cases hh : By b (b+1) (h+1) n
    · rcases by_succ hh with he | he
      · have hh' : flag b (b+1) 0 n = 1 := if_pos (by_zero.mpr he)
        rw [hh']
        exact (flag_bounds ..).2.trans (le_add_of_nonneg_right (flag_bounds ..).1)
      · rw [step, neg_base, Nat.cast_one] at he
        have hh' : flag b (b+1) h (readZ b (-1) n).toNat = 1 := if_pos he
        rw [hh']
        exact (flag_bounds ..).2.trans (le_add_of_nonneg_left (flag_bounds ..).1)
    · have hh' : flag b (b+1) (h+1) n = 0 := if_neg hh
      rw [hh']
      exact add_nonneg (flag_bounds ..).1 (flag_bounds ..).1

theorem heights_thin (hb : 1 < b) (hd : 0 < d) (h : ℕ) : Thin (flag b d h) := by
  by_cases hdb : d ≤ b
  · have he : flag b d h = Mimic.flag b d h := by
      funext n
      simp only [flag, Mimic.flag, By, Mimic.By, first_agrees hdb]
    rw [he]
    exact Mimic.heights_thin hb hdb h
  by_cases hbig : 2*b < d
  · apply thin_bounded_support (m := d) (fun _ => (flag_bounds ..).2)
    intro n hn
    apply if_neg
    rintro ⟨j, _, hf⟩
    exact hn.ne' ((isolated_large hb hbig).mp hf).1
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le (by omega : b ≤ d)
  by_cases hs : s = 1
  · subst s
    exact alternating_thin hb h
  · apply (gaps_by hb (by omega : 1 < s) (by omega) h).thin (fun _ => (flag_bounds ..).2)
    intro n hn
    rw [Int.toNat_natCast] at hn
    exact if_neg hn

theorem uniform_density_zero (hb : 1 < b) (hd : 0 < d) (h : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ℕ, 0 < W ∧ ∀ N ≥ W, ∀ x, (window b d h x N : ℝ) ≤ ε * N := by
  simpa only [window, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, flag]
    using (heights_thin hb hd h).on_multiples (fun _ => (flag_bounds ..).1) hd hε

theorem moving_density_zero (hb : 1 < b) (hd : 0 < d) (h : ℕ) (x : ℕ → ℕ) :
    Tendsto (fun N : ℕ => (window b d h (x N) N : ℝ) / N) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨W, hW, hu⟩ := uniform_density_zero hb hd h (show 0 < ε / 2 by positivity)
  refine ⟨W, ?_⟩
  intro N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr (hW.trans_le hN)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ hp).mpr (hu N hN (x N))).trans_lt (by linarith)

end

end Mimic.Signed
