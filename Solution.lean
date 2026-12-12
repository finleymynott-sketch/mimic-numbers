import Solution.DecimalProfile
import Solution.DigitSum.Spectrum
import Solution.Report

/-!
# Distribution and upper bound of mimic numbers

This is the entry point. `Mimic.main` collects the exact prefix law,
the classification of heights and non-hits, and the limiting laws.
The proofs of the individual statements are in the imported modules.
For ordinary digit sums, `Mimic.DigitSum.main` and `Mimic.DigitSum.spectrum`
classify the logarithmic growth of every fixed class.
The decimal example starts with `Mimic.DecimalSeven.histogram`.
See also `Mimic.DecimalSeven.share_million` and `Mimic.DecimalSeven.any_percentage`.
`Mimic.Signed.main` gives a companion answer for any positive divisor
when a nonpositive intermediate result ends the positive-input path.
-/

namespace Mimic

open Filter Finset Real
open scoped Topology

/-- A finite upper bound on the heights that are defined. -/
def Bounded (b d : ℕ) : Prop :=
  ∃ H : ℕ, ∀ n h : ℕ, 0 < n → d ∣ n → First b d h n → h ≤ H

theorem bounded_iff {b d : ℕ} (hb : 1 < b) (hdb : d ≤ b) :
    Bounded b d ↔ d = b ∨ d < b - d := by
  constructor
  · rintro ⟨H, hH⟩
    by_contra! hn
    obtain ⟨n, hp, hm, hf⟩ := unbounded (show d < b by omega) hn.2 H
    exact (Nat.lt_succ_self H).not_ge (hH n _ hp hm hf)
  · intro hi
    refine ⟨0, ?_⟩
    intro n h _ _ hf
    rcases hi with rfl | hs
    · exact ((isolated_equal hb).mp hf).2.le
    · exact ((isolated_small hb hs).mp hf).2.le

/-- The distribution uses inclusive cutoffs X. When floor(X/d) is nonzero,
dividing the histogram by that number gives empirical probabilities.
In an inactive regime, every sampled multiple other than d is a non-hit. -/
structure Answer (b d : ℕ) : Prop where
  formula : ∀ X L : ℕ, X < b ^ L → ∀ h : ℕ, count b d h X = bin b d L h X
  bounded : Bounded b d ↔ d = b ∨ d < b - d
  inactive : d = b ∨ d < b - d → ∀ h n, First b d h n ↔ n = d ∧ h = 0
  terminates : d < b → b - d ≤ d → ∀ n, 0 < n → d ∣ n → ∃! h, First b d h n
  support : d < b → b - d ≤ d → ∀ X, d ≤ X → ∀ h,
    0 < count b d h X ↔ h ≤ record b d X
  exhaustive : d < b → b - d ≤ d → ∀ h X,
    (∑ j ∈ range (h + 1), count b d j X) = X / d ↔ X < earliest b d (h + 1)
  minimum : d < b → b - d ≤ d → ∀ h, IsLeast {n | First b d h n} (earliest b d h)
  maximum : 1 < b - d → b - d ≤ d → ∀ h, IsGreatest {n | First b d h n} (last b d h)
  finiteMass : 1 < b - d → b - d ≤ d → ∀ h,
    {n | First b d h n}.Finite ∧ ∀ X, count b d h X = population b d h ↔ last b d h ≤ X
  infiniteMass : b - d = 1 → ∀ h, {n | First b d (h + 1) n}.Infinite
  uniform : ∀ h : ℕ, ∀ ε : ℝ, 0 < ε → ∃ W : ℕ, 0 < W ∧ ∀ N ≥ W, ∀ x,
    (window b d h x N : ℝ) ≤ ε * N
  moving : 1 < b - d → b - d ≤ d → ∀ r : ℕ, 0 < r → ∃ w : ℕ, 0 < w ∧
    ∀ X : ℕ, d ≤ X → ∀ h : ℕ, h + w ≤ record b d X →
      (∑ j ∈ range (h + 1), count b d j X) ^ r ≤ X / d
  tail : d < b → b-d ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ h k : ℕ,
    h+C+5*k ≤ record b d (d*N) →
    2^k * (∑ j ∈ range (h+1), count b d j (d*N)) ≤ N
  average : d < b → b-d ≤ d → ∃ K : ℕ, ∀ N : ℕ, 0 < N →
    0 ≤ (record b d (d*N) : ℝ) - mean b d N ∧ (record b d (d*N) : ℝ) - mean b d N ≤ K
  noLimit : ∀ c : ℕ → ℤ, ∀ G : ℤ → ℝ,
    (∀ j, Tendsto (fun N => cdf b d N (c N + j)) atTop (𝓝 (G j))) → ∀ i j, G i = G j
  oscillation : d < b → b-d ≤ d →
    ∃ k : ℕ, 0 < k ∧ ¬ ∃ L : ℝ, Tendsto (relative b d k) atTop (𝓝 L)
  intervals : d < b → b-d ≤ d → ∀ k : ℕ, ∀ r : ℝ,
    MapClusterPt r atTop (relative b d k) ↔
      liminf (relative b d k) atTop ≤ r ∧ r ≤ limsup (relative b d k) atTop
  overlap : d < b → b-d ≤ d → ∀ k,
    liminf (relative b d k) atTop ≤ limsup (relative b d (k+1)) atTop
  fullRange : d < b → b-d ≤ d → ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ k : ℕ, 0 < k ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (relative b d k ∘ ψ) atTop (𝓝 r)
  digitSum : b = d+1 → DigitSum.Answer d
  spectrum : b = d+1 → ∀ r : ℝ, MapClusterPt r atTop (DigitSum.ratio d 2) ↔
    DigitSum.exponent d ≤ r ∧ r ≤ 1
  growth : 1 < b - d → b - d ≤ d →
    Tendsto (fun h : ℕ => log (log (population b d h : ℝ)) / h) atTop (𝓝 (log (rate b d)))
  sharp : 1 < b - d → b - d ≤ d → ∃ c, EndpointLaw b d (last b d) c ∧
    (b - d ∣ b → Tendsto (scaledMass b d) atTop (𝓝 c))

/-- The joint answer in the domain of Theorem 1 of the original paper. -/
theorem main (b d : ℕ) (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) : Answer b d where
  formula := fun _ _ hX => distribution hb hd hdb hX
  bounded := bounded_iff hb hdb
  inactive := by
    rintro (rfl | hs) h n
    · exact isolated_equal hb
    · exact isolated_small hb hs
  terminates := by
    intro hlt hqd n hp hm
    obtain ⟨h, hf⟩ := exists_first hb hlt hqd hp hm
    exact ⟨h, hf, fun _ he => first_unique he hf⟩
  support := fun hlt hqd _ hx => record_support hlt hqd hx
  exhaustive := complete_iff
  minimum := earliest_isLeast
  maximum := last_isGreatest
  finiteMass := fun hq hqd h => ⟨finite_layer hq h, saturation_iff hq hqd h⟩
  infiniteMass := infinite_layer hb
  uniform := fun h _ he => uniform_density_zero hb hd hdb h he
  moving := fun hq hqd _ hr => concentration hq hqd hr
  tail := histogram_tail
  average := mean_record
  noLimit := centered_cdf_constant hb hd hdb
  oscillation := record_oscillation
  intervals := relative_spectrum
  overlap := relative_overlap
  fullRange := fun hlt hqd _ => every_share hlt hqd
  digitSum := fun _ => DigitSum.main d hd
  spectrum := fun _ => DigitSum.spectrum hd
  growth := population_loglog_limit
  sharp := by
    intro hq hqd
    obtain ⟨c, hc⟩ := last_law hq hqd
    exact ⟨c, hc, fun hm => mass_limit_of_dvd hq hqd hm hc⟩

end Mimic
