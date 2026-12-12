import Solution.Cluster
import Solution.Oscillation

/-!
# The range of possible limiting shares

For each fixed k the fraction outside the top k bins has a closed
interval of subsequential limits. These intervals overlap in order and
together realize every proportion strictly above zero and at most one.
-/

namespace Mimic
open Filter Finset
open scoped Topology

variable {b d k j N : ℕ} {r : ℝ}

theorem record_next (hd : d < b) (hqd : b-d ≤ d) (hn : 0 < N) :
    record b d (d*N) ≤ record b d (d*(N+1)) := by
  apply (record_support hd hqd (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _).mp
  apply (count_pos_iff hd hqd ..).mpr
  exact (record_bounds hd hqd (Nat.le_mul_of_pos_right _ hn)).1.trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem record_jumps (hd : d < b) (hqd : b-d ≤ d) :
    ∃ᶠ N : ℕ in atTop, record b d (d*N) < record b d (d*(N+1)) := by
  by_contra! h
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((record_diverges hd hqd).eventually
    (eventually_gt_atTop (record b d (d*A))))
  have hu (m : ℕ) (hm : A ≤ m) : record b d (d*m) ≤ record b d (d*A) := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (hA m hm).trans ih
  exact (hu (A+B) (by omega)).not_gt (hB _ (le_trans (by omega : B ≤ A+B)
    (Nat.le_mul_of_pos_left _ (by omega))))

theorem relative_nonneg (b d k N : ℕ) : 0 ≤ relative b d k N := by
  unfold relative cdf
  positivity

theorem relative_le_one (b d k N : ℕ) : relative b d k N ≤ 1 := by
  by_cases hp : 0 < N
  · rw [relative, cdf, div_le_iff₀ (by positivity), one_mul]
    apply Nat.cast_le.mpr
    unfold below
    split
    · exact (card_filter_le ..).trans (card_range N).le
    · exact Nat.zero_le _
  · simp [relative, cdf, show N = 0 by omega]

theorem relative_lower (b d k : ℕ) : IsBoundedUnder (· ≥ ·) atTop (relative b d k) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall (relative_nonneg b d k))

theorem relative_upper (b d k : ℕ) : IsBoundedUnder (· ≤ ·) atTop (relative b d k) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall (relative_le_one b d k))

/-- If the integer threshold does not decrease, adding one observation can lower the share by at most 1/(N+1). -/
theorem relative_step (hn : 0 < N)
    (hle : record b d (d*N) + j ≤ record b d (d*(N+1)) + k) :
    relative b d k N ≤ relative b d j (N+1) + 1 / ((N : ℝ)+1) := by
  have he : (1-1/((N : ℝ)+1))*relative b d k N ≤ relative b d j (N+1) :=
    cdf_succ _ _ hn (by omega)
  have ha := mul_le_mul_of_nonneg_left (relative_le_one b d k N)
    (show 0 ≤ 1 / ((N : ℝ)+1) by positivity)
  linarith

theorem relative_spectrum (hd : d < b) (hqd : b-d ≤ d) (k : ℕ) (r : ℝ) :
    MapClusterPt r atTop (relative b d k) ↔
      liminf (relative b d k) atTop ≤ r ∧ r ≤ limsup (relative b d k) atTop := by
  apply cluster_interval (relative_lower ..) (relative_upper ..)
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε]
    with N hn he
  have hs := relative_step (b := b) (d := d) (j := k) (k := k) hn
    (Nat.add_le_add_right (record_next hd hqd hn) _)
  exact hs.trans_lt (by linarith)

/-- At a new record the threshold R−(k+1) is at least the previous
threshold R−k. The corresponding limiting intervals must overlap. -/
theorem relative_overlap (hd : d < b) (hqd : b-d ≤ d) (k : ℕ) :
    liminf (relative b d k) atTop ≤ limsup (relative b d (k+1)) atTop := by
  by_contra! h
  obtain ⟨a,ha,ha'⟩ := exists_between h
  have hu := eventually_lt_of_limsup_lt ha (relative_upper ..)
  obtain ⟨c,hc,hc'⟩ := exists_between ha'
  have he := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (sub_pos.mpr hc)
  have hlt := eventually_lt_of_lt_liminf hc' (relative_lower ..)
  obtain ⟨N,hj,hn,h₁,h₂,h₃⟩ := ((record_jumps hd hqd).and_eventually
    ((eventually_gt_atTop 0).and (((tendsto_add_atTop_nat 1).eventually hu).and
      (hlt.and he)))).exists
  change relative b d (k+1) (N+1) < a at h₁
  have hs := relative_step (b := b) (d := d) (j := k+1) (k := k) hn (by omega)
  linarith


theorem relative_limsup_one (hd : d < b) (hqd : b-d ≤ d) :
    limsup (relative b d 1) atTop = 1 := by
  have h0 : Tendsto (relative b d 0) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (relative_zero hd hqd hn).symm
  exact le_antisymm (limsup_le_of_le (relative_lower .. |>.isCoboundedUnder_le)
    (Eventually.of_forall (relative_le_one b d 1))) (h0.liminf_eq ▸ relative_overlap hd hqd 0)

theorem relative_small (hd : d < b) (hqd : b-d ≤ d) (hr : 0 < r) :
    ∃ k : ℕ, liminf (relative b d (k+1)) atTop ≤ r := by
  obtain ⟨C,hC,ht⟩ := record_tail hd hqd
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
  refine ⟨C+5*j-1, (liminf_le_limsup (relative_upper ..) (relative_lower ..)).trans
    (limsup_le_of_le (relative_lower .. |>.isCoboundedUnder_le) ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with N hn
  rw [Nat.sub_add_cancel (by omega)]
  refine le_trans ?_ (show 1/(2:ℝ)^j ≤ r by
    rw [div_le_iff₀ (by positivity), mul_comm]; exact ((div_lt_iff₀ hr).mp hj).le)
  rw [relative, cdf, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  unfold below
  split
  · have ha := ht N hn 0 ((record b d (d*N) : ℤ) - (↑(C+5*j : ℕ))).toNat j (by omega)
    exact_mod_cast ha
  · simp

/-- Each prescribed nonzero share is a limiting fraction outside a
fixed number of leading bins along a strictly increasing subsequence. -/
theorem every_share (hd : d < b) (hqd : b-d ≤ d) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (relative b d k ∘ ψ) atTop (𝓝 r) := by
  have h := relative_small hd hqd hr
  let j := Nat.find h
  have hu : r ≤ limsup (relative b d (j+1)) atTop := by
    by_cases hj : j = 0
    · simpa only [hj, zero_add, relative_limsup_one hd hqd] using hr'
    have hprev : r < liminf (relative b d j) atTop := by
      by_contra! ht
      exact Nat.find_min h (m := j-1) (show j-1 < j by omega)
        (by rwa [Nat.sub_add_cancel (by omega)])
    exact hprev.le.trans (relative_overlap hd hqd j)
  exact ⟨j+1, by omega, ((relative_spectrum hd hqd (j+1) r).mpr
    ⟨Nat.find_spec h, hu⟩).tendsto_subseq⟩

end Mimic
