import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith

/-!
# Intervals of subsequential limits

A bounded sequence with vanishing downward jumps cannot skip any point
between its lower and upper limits. Upward jumps may be arbitrarily large.
-/

namespace Mimic
open Filter
open scoped Topology

theorem cluster_interval {f : ℕ → ℝ}
    (hmin : IsBoundedUnder (· ≥ ·) atTop f) (hmax : IsBoundedUnder (· ≤ ·) atTop f)
    (hdrop : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ n : ℕ in atTop, f n < f (n+1) + ε) (r : ℝ) :
    MapClusterPt r atTop f ↔ liminf f atTop ≤ r ∧ r ≤ limsup f atTop := by
  constructor
  · exact fun h => ⟨h.liminf_le hmin, h.le_limsup hmax⟩
  rintro ⟨hl, hu⟩
  apply mapClusterPt_iff_frequently.mpr
  intro s hs
  obtain ⟨ε, he, he'⟩ := Metric.mem_nhds_iff.mp hs
  have hhigh := frequently_lt_of_lt_limsup (hmin |>.isCoboundedUnder_le)
    ((sub_lt_self _ he).trans_le hu)
  have hlow := frequently_lt_of_liminf_lt (hmax |>.isCoboundedUnder_ge)
    (hl.trans_lt (lt_add_of_pos_right _ he))
  apply frequently_atTop.mpr
  intro A
  obtain ⟨B, hb⟩ := eventually_atTop.mp (hdrop he)
  obtain ⟨n, hn, hh⟩ := frequently_atTop.mp hhigh (A+B)
  have p : ∃ m ≥ n, f m < r+ε := frequently_atTop.mp hlow n
  let m := Nat.find p
  obtain ⟨hm, hm'⟩ := Nat.find_spec p
  change n ≤ m at hm
  change f m < r+ε at hm'
  refine ⟨m, by omega, he' ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  by_cases heq : n = m
  · rw [heq] at hh
    constructor <;> linarith
  · have hprev : r+ε ≤ f (m-1) := by
      by_contra! h
      exact Nat.find_min p (m := m-1) (show m-1 < m by omega) ⟨by omega, h⟩
    have hj := hb (m-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hj
    constructor <;> linarith

end Mimic
