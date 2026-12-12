import Solution.Profile
import Solution.Share

/-!
# All limiting percentages from just two choices of width

For decimal multiples of seven, the top three bins have limiting share
one. The top bin alone and the top two together have overlapping closed
intervals of limiting shares, with union the whole unit interval.
-/

namespace Mimic.DecimalSeven

open Filter
open scoped Topology

theorem relative_eq (k N : ℕ) : relative 10 7 k N = (outside k N : ℝ) / N := by
  rw [relative, cdf, below, outside]
  split
  · rw [if_pos (by omega), window_prefix (by decide) (by decide),
      show ((↑(record 10 7 (7*N)) : ℤ) - k).toNat = record 10 7 (7*N) - k by omega]
  · rw [if_neg (by omega)]

theorem relative_three : Tendsto (relative 10 7 3) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun N => ha.trans_le (relative_nonneg ..)
  intro a ha
  obtain ⟨t,ht⟩ := exists_nat_gt (1/a)
  have hp : (0 : ℝ) < t := (one_div_pos.mpr ha).trans ht
  have hu : 1/(t:ℝ) < a := by
    rw [div_lt_iff₀ hp, mul_comm]
    exact (div_lt_iff₀ ha).mp ht
  filter_upwards [eventually_gt_atTop (t^9)] with N hn
  have hn' : 0 < N := by omega
  have hs : t^9 < 7^4*1^9*N^4 :=
    hn.trans_le ((Nat.le_self_pow (by decide : 4 ≠ 0) N).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have hf := fraction_bound hn' hs
  rw [one_mul] at hf
  refine lt_trans ?_ hu
  rw [relative_eq, div_lt_div_iff₀ (by positivity) hp, one_mul, mul_comm]
  exact_mod_cast hf

theorem two_intervals : ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ 1 ∧
    (∀ r : ℝ, MapClusterPt r atTop (relative 10 7 1) ↔ a ≤ r ∧ r ≤ 1) ∧
    (∀ r : ℝ, MapClusterPt r atTop (relative 10 7 2) ↔ 0 ≤ r ∧ r ≤ b) := by
  have hu := relative_limsup_one (b := 10) (d := 7) (by decide) (by decide)
  have hl : liminf (relative 10 7 2) atTop = 0 := le_antisymm
    ((relative_overlap (by decide : 7 < 10) (by decide) 2).trans_eq relative_three.limsup_eq)
    (le_liminf_of_le (relative_upper .. |>.isCoboundedUnder_ge)
      (Eventually.of_forall (relative_nonneg 10 7 2)))
  refine ⟨liminf (relative 10 7 1) atTop, limsup (relative 10 7 2) atTop,
    le_liminf_of_le (relative_upper .. |>.isCoboundedUnder_ge)
      (Eventually.of_forall (relative_nonneg 10 7 1)),
    relative_overlap (by decide) (by decide) 1,
    limsup_le_of_le (relative_lower .. |>.isCoboundedUnder_le)
      (Eventually.of_forall (relative_le_one 10 7 2)), ?_, ?_⟩
  · intro r
    rw [relative_spectrum (by decide) (by decide), hu]
  · intro r
    rw [relative_spectrum (by decide) (by decide), hl]

/-- For every p in [0,1] the share covered by the highest k bins
approaches p along a subsequence, with k fixed at either 1 or 2. -/
theorem any_percentage (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n => 1 - (outside k (ψ n) : ℝ) / ψ n) atTop (𝓝 p) := by
  obtain ⟨a,b,_,hab,_,ha,hb⟩ := two_intervals
  obtain ⟨k,hk,hl⟩ : ∃ k : ℕ, (k = 1 ∨ k = 2) ∧
      MapClusterPt (1-p) atTop (relative 10 7 k) := by
    rcases le_total a (1-p) with he | he
    · exact ⟨1, Or.inl rfl, (ha _).mpr ⟨he, by linarith⟩⟩
    · exact ⟨2, Or.inr rfl, (hb _).mpr ⟨by linarith, he.trans hab⟩⟩
  obtain ⟨ψ,hψ,ht⟩ := hl.tendsto_subseq
  refine ⟨k,hk,ψ,hψ,?_⟩
  simpa only [Function.comp_def, relative_eq, sub_sub_cancel] using
    (tendsto_const_nhds (x := (1:ℝ))).sub ht

end Mimic.DecimalSeven
