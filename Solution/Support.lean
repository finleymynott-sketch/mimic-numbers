import Solution.Density

/-!
# Support, exhaustion, and total sizes

The lower and upper endpoints are exact thresholds on the finite
histograms. In particular one knows when to stop expanding the formula.
-/

namespace Mimic

open Finset

variable {b d h n X : ℕ}

/-- The inputs of exact height h up to X. -/
def hits (b d h X : ℕ) := {n ∈ range (X + 1) | First b d h n}

@[simp] theorem mem_hits : n ∈ hits b d h X ↔ n ≤ X ∧ First b d h n := by
  simp [hits]

theorem count_eq_hits (hd : 0 < d) (hdb : d ≤ b) (h X : ℕ) :
    count b d h X = #(hits b d h X) := by
  unfold count hits
  congr 1
  ext n
  simp only [mem_filter]
  exact and_congr_right fun _ => ⟨fun hx => hx.2.2, fun hf =>
    ⟨(hit_valid hd hdb hf.1).1, (hit_valid hd hdb hf.1).2, hf⟩⟩

/-- A bin first becomes nonempty exactly at its lower endpoint. -/
theorem count_pos_iff (hd : d < b) (hqd : b - d ≤ d) (h X : ℕ) :
    0 < count b d h X ↔ earliest b d h ≤ X := by
  rw [count_eq_hits (by omega) hd.le, card_pos]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hle, hf⟩ := mem_hits.mp hn
    exact (earliest_le_of_first hd hqd hf).trans hle
  · exact fun he => ⟨_, mem_hits.mpr ⟨he, earliest_first hd hqd h⟩⟩

/-- The nonempty bins of a prefix have no gaps. -/
theorem support_iff (hd : d < b) (hqd : b - d ≤ d) (h X : ℕ)
    (hlo : earliest b d h ≤ X) (hhi : X < earliest b d (h + 1)) (k : ℕ) :
    0 < count b d k X ↔ k ≤ h := by
  rw [count_pos_iff hd hqd]
  constructor
  · intro hk
    by_contra! hc
    exact hhi.not_ge (((earliest_mono hd hqd).monotone hc).trans hk)
  · exact fun hk => ((earliest_mono hd hqd).monotone hk).trans hlo

/-- Even with no cutoff there is no finite height bound in the active regime. -/
theorem unbounded (hd : d < b) (hqd : b - d ≤ d) (H : ℕ) :
    ∃ n, 0 < n ∧ d ∣ n ∧ First b d (H + 1) n := by
  have he := earliest_first hd hqd (H + 1)
  have hv := hit_valid (by omega) hd.le he.1
  exact ⟨_, hv.1, hv.2, he⟩

/-- Cardinality of the population sampled at a cutoff, including non-hits. -/
theorem multiples_card (hd : 0 < d) (X : ℕ) :
    #{n ∈ range (X + 1) | 0 < n ∧ d ∣ n} = X / d := by
  rw [← card_range (X / d), eq_comm]
  apply card_bij (fun i _ => (i + 1) * d)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr
      ((Nat.le_div_iff_mul_le hd).mp (mem_range.mp hi))),
      Nat.mul_pos (Nat.succ_pos _) hd, dvd_mul_left _ _⟩
  · intro i _ j _ he
    exact Nat.succ.inj (Nat.mul_right_cancel hd he)
  · intro n hn
    obtain ⟨hx, hp, k, rfl⟩ := mem_filter.mp hn
    cases k with
    | zero => simp at hp
    | succ k =>
      rw [mul_comm] at hx
      exact ⟨k, mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr
        (Nat.lt_succ_iff.mp (mem_range.mp hx))), mul_comm _ _⟩

theorem sum_count (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) (h X : ℕ) :
    ∑ j ∈ range (h + 1), count b d j X = byCount b d h X := by
  induction h with
  | zero =>
    rw [sum_range_one, count_eq_hits hd hdb, byCount, hits]
    simp [By]
  | succ h ih =>
    rw [sum_range_succ, ih]
    rcases hdb.eq_or_lt with he | hlt
    · subst d
      simp [byCount, by_equal_iff hb, count, isolated_equal hb]
    · exact byCount_add_count hb hd hlt X h

/-- Exact stopping criterion for a histogram. The right side only needs
the greedy, one-dimensional sequence of first appearances. -/
theorem complete_iff (hd : d < b) (hqd : b - d ≤ d) (h X : ℕ) :
    (∑ j ∈ range (h + 1), count b d j X) = X / d ↔ X < earliest b d (h + 1) := by
  have hb : 1 < b := by omega
  have hd0 : 0 < d := by omega
  rw [sum_count hb hd0 hd.le, ← multiples_card hd0 X, byCount]
  have hs : {n ∈ range (X + 1) | By b d h n} ⊆
      {n ∈ range (X + 1) | 0 < n ∧ d ∣ n} := by
    intro n hn
    exact mem_filter.mpr ⟨(mem_filter.mp hn).1, by_valid hd0 hd.le (mem_filter.mp hn).2⟩
  constructor
  · intro he
    have heq := eq_of_subset_of_card_le hs he.ge
    by_contra! hc
    have he' := earliest_first hd hqd (h + 1)
    have hm : earliest b d (h + 1) ∈ {n ∈ range (X + 1) | 0 < n ∧ d ∣ n} :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hc), hit_valid hd0 hd.le he'.1⟩
    rw [← heq] at hm
    obtain ⟨j, hj, hf⟩ := (mem_filter.mp hm).2
    have := first_unique hf he'
    omega
  · intro he
    apply congrArg Finset.card
    apply Subset.antisymm hs
    intro n hn
    obtain ⟨hx, hp, hm⟩ := mem_filter.mp hn
    obtain ⟨j, hf⟩ := exists_first hb hd hqd hp hm
    have hu := (earliest_le_of_first hd hqd hf).trans (Nat.lt_succ_iff.mp (mem_range.mp hx))
    have hj := (earliest_mono hd hqd).lt_iff_lt.mp (hu.trans_lt he)
    exact mem_filter.mpr ⟨hx, j, Nat.lt_succ_iff.mp hj, hf⟩

/-- In the inactive regimes only d itself has a height. -/
theorem isolated_distribution (hb : 1 < b) (hd : 0 < d) (hi : d = b ∨ d < b - d)
    (h X : ℕ) :
    count b d h X = if h = 0 ∧ d ≤ X then 1 else 0 := by
  cases h with
  | zero => simp [count_zero hd]
  | succ h =>
    rcases hi with rfl | hi
    · simp [count, isolated_equal hb]
    · simp [count, isolated_small hb hi]

/-- An exact finite realization of a whole height class in the q ≥ 2 case. -/
def layer (b d h : ℕ) := hits b d h (last b d h)

theorem mem_layer (hq : 1 < b - d) : n ∈ layer b d h ↔ First b d h n := by
  rw [layer, mem_hits]
  exact ⟨And.right, fun hf => ⟨le_last_of_hit hq hf.1, hf⟩⟩

theorem layer_set (hq : 1 < b - d) (h : ℕ) :
    (↑(layer b d h) : Set ℕ) = {n | First b d h n} := by
  ext n
  exact mem_layer hq

theorem finite_layer (hq : 1 < b - d) (h : ℕ) : {n | First b d h n}.Finite := by
  rw [← layer_set hq]
  exact Finset.finite_toSet _

/-- Cardinality over all inputs. Used only with a finite class. -/
noncomputable def population (b d h : ℕ) := {n | First b d h n}.ncard

theorem population_eq (hq : 1 < b - d) (h : ℕ) :
    population b d h = #(layer b d h) := by
  rw [population, ← layer_set hq, Set.ncard_coe_finset]

theorem population_pos (hq : 1 < b - d) (hqd : b - d ≤ d) (h : ℕ) :
    0 < population b d h := by
  rw [population_eq hq, card_pos]
  exact ⟨_, (mem_layer hq).mpr (last_first hq hqd h)⟩

/-- A bin reaches its total size exactly at its upper endpoint. -/
theorem saturation_iff (hq : 1 < b - d) (hqd : b - d ≤ d) (h X : ℕ) :
    count b d h X = population b d h ↔ last b d h ≤ X := by
  rw [count_eq_hits (by omega) (by omega : d ≤ b), population_eq hq]
  have hs : hits b d h X ⊆ layer b d h :=
    fun _ hn => (mem_layer hq).mpr (mem_hits.mp hn).2
  constructor
  · intro hc
    have hm := (mem_layer hq).mpr (last_first hq hqd h)
    rw [← eq_of_subset_of_card_le hs hc.ge] at hm
    exact (mem_hits.mp hm).1
  · intro hl
    apply congrArg Finset.card
    exact Subset.antisymm hs fun _ hn =>
      mem_hits.mpr ⟨(mem_hits.mp hn).1.trans hl, (mem_hits.mp hn).2⟩

theorem population_formula (hq : 1 < b - d) (hqd : b - d ≤ d) {L : ℕ}
    (hL : last b d h < b ^ L) :
    population b d h = bin b d L h (last b d h) := by
  rw [← (saturation_iff hq hqd h _).mpr le_rfl]
  exact distribution (by omega) (by omega) (by omega) hL h

theorem infinite_layer (hb : 1 < b) (hq : b - d = 1) (h : ℕ) :
    {n | First b d (h + 1) n}.Infinite := by
  have hf := earliest_first (show d < b by omega) (by omega) (h + 1)
  have hp := (hit_valid (by omega) (by omega) hf.1).1
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨n, hn, he⟩ := digit_sum_unbounded hb hq hp hf K
  exact ⟨n, he, hn⟩

end Mimic
