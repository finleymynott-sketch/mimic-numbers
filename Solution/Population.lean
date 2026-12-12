import Solution.Branching

/-!
# Asymptotics for the size of an entire height class

These statements concern the number of inputs of a specified height, as
the height varies. They are stronger than growth estimates for the height
of one input. In particular the leading constant for the logarithm is
identified when the smaller radix divides the original base.
-/

namespace Mimic
noncomputable section

open Real Filter Finset
open scoped Topology

variable {b d q t : ℕ} {c : ℝ}

/-- Fraction of the full logarithmic exponent supplied by uniform branching.
The numerator uses integer division, the denominator is log(b/q). -/
def branchRatio (b d : ℕ) : ℝ :=
  log (↑(b / (b - d) : ℕ) : ℝ) / (log b - log (↑(b - d : ℕ) : ℝ))

theorem branch_base (hq : 1 < b - d) (hqd : b - d ≤ d) : 1 < b / (b - d) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by change 2 * (b - d) ≤ b; omega)

theorem log_gap (hq : 1 < b - d) (hd : 0 < d) :
    0 < log (b : ℝ) - log (↑(b - d : ℕ) : ℝ) :=
  sub_pos.mpr (log_lt_log (by positivity)
    (by exact_mod_cast (show b - d < b by omega)))

theorem branchRatio_pos (hq : 1 < b - d) (hqd : b - d ≤ d) :
    0 < branchRatio b d :=
  div_pos (log_pos (by exact_mod_cast branch_base hq hqd)) (log_gap hq (by omega))

theorem branchRatio_mul (hq : 1 < b - d) (hd : 0 < d) :
    branchRatio b d * (rate b d - 1) * log (↑(b - d : ℕ) : ℝ) =
      log (↑(b / (b - d) : ℕ) : ℝ) := by
  rw [mul_assoc, sub_mul, one_mul, rate_mul hq]
  exact div_mul_cancel₀ _ (log_gap hq hd).ne'

theorem branchRatio_one (hq : 1 < b - d) (hd : 0 < d) (hm : b - d ∣ b) :
    branchRatio b d = 1 := by
  have he : (b : ℝ) = (↑(b / (b - d) : ℕ) : ℝ) * (↑(b - d : ℕ) : ℝ) :=
    by exact_mod_cast (Nat.div_mul_cancel hm).symm
  have ha : 0 < b / (b - d) := Nat.div_pos (Nat.sub_le ..) (by omega)
  unfold branchRatio
  rw [div_eq_iff (log_gap hq hd).ne', one_mul, he, log_mul (by positivity) (by positivity),
    add_sub_cancel_right]

theorem radius_ge_logs (hq : 1 < b - d) (hd : 0 < d) :
    log b + log (↑(b - d : ℕ) : ℝ) ≤ radius b d := by
  have hp : 0 < log (↑(b - d : ℕ) : ℝ) := log_pos (by exact_mod_cast hq)
  have hl : 0 < log (b : ℝ) := log_pos (by exact_mod_cast (show 1 < b by omega))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (rate_gt hq hd))
  rw [radius_mul hq hd]
  linarith [rate_mul hq]

/-- A logarithmic lower bound valid at *every* positive target. -/
theorem parents_log (hq : 1 < b - d) (hqd : b - d ≤ d) (ht : 0 < t) :
    branchRatio b d * (rate b d - 1) * (log t - radius b d) ≤
      log (#(parents b (b - d) t) : ℝ) := by
  have hb : 0 < b := by omega
  have hd : 0 < d := by omega
  let q := b - d
  let a := b / q
  let k := Nat.log q (t / b + 1)
  have ha : 1 < a := branch_base hq hqd
  have hq₀ : 0 < q := by unfold q; omega
  have hlo : b * q ^ k ≤ t + b := by
    have hl := Nat.mul_le_mul_right b (Nat.pow_log_le_self q
      (Nat.succ_ne_zero (t / b)))
    rw [Nat.succ_mul] at hl
    rw [mul_comm]
    exact hl.trans (Nat.add_le_add_right (Nat.div_mul_le_self ..) b)
  have hhi : t < b * q ^ (k + 1) := by
    rw [mul_comm]
    apply Nat.lt_mul_of_div_lt _ hb
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_succ_log_self hq _)
  have hpa : a ^ k ≤ #(parents b q t) :=
    parents_lower hq (Nat.sub_le b d) (Nat.div_mul_le_self ..) hlo
  have ht' := log_lt_log (show 0 < (t : ℝ) by positivity)
    (show (t : ℝ) < (b : ℝ) * q ^ (k + 1) by exact_mod_cast hhi)
  have hpa' := log_le_log (show 0 < (a : ℝ) ^ k by positivity)
    (show (a : ℝ) ^ k ≤ (#(parents b q t) : ℝ) by exact_mod_cast hpa)
  rw [log_mul (by positivity) (by positivity), log_pow] at ht'
  push_cast at ht'
  rw [log_pow] at hpa'
  have hr : log b + log q ≤ radius b d := radius_ge_logs hq hd
  have hle : log t - radius b d ≤ (k : ℝ) * log q := by linarith
  have hp := mul_pos (branchRatio_pos hq hqd) (sub_pos.mpr (rate_gt hq hd))
  calc
    _ ≤ branchRatio b d * (rate b d - 1) * (k * log q) :=
      mul_le_mul_of_nonneg_left hle hp.le
    _ = (k : ℝ) * log a := by rw [mul_left_comm, branchRatio_mul hq hd]
    _ ≤ _ := hpa'

/-- Iterating a whole inverse tree multiplies the lower bound at each level.
The offsets telescope with the *same* radius as in the endpoint law. -/
theorem tree_log (hq : 1 < b - d) (hqd : b - d ≤ d) (ht : 0 < t) (k : ℕ) :
    branchRatio b d * (log t - radius b d) * (rate b d ^ k - 1) ≤
      log (#(tree b d t k) : ℝ) := by
  have hd : 0 < d := by omega
  have hr := rate_gt hq hd
  have hr₀ : 0 < rate b d := by linarith
  induction k generalizing t with
  | zero => simp [tree]
  | succ k ih =>
    obtain ⟨u, he, hcard⟩ := tree_min_card hq t k
    have hu : 0 < u := by
      have hw : t ≤ u := he ▸ (show step b d u ≤ u from read_le (Nat.sub_le _ _) _)
      omega
    have hp := card_pos.mpr (parents_nonempty hq (Nat.sub_le b d) t)
    have ht' := card_pos.mpr (tree_nonempty hq u k)
    have hc := log_le_log
      (show 0 < (#(parents b (b - d) t) : ℝ) * (#(tree b d u k) : ℝ) by positivity)
      (show (#(parents b (b - d) t) : ℝ) * (#(tree b d u k) : ℝ) ≤
        (#(tree b d t (k + 1)) : ℝ) by exact_mod_cast hcard)
    rw [log_mul (by positivity) (by positivity)] at hc
    have hh := (abs_le.mp (step_log_bound hq hd hu)).1
    rw [he] at hh
    have hs : rate b d * (log t - radius b d) ≤ log u - radius b d := by linarith
    have hst := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (branchRatio_pos hq hqd).le)
      (sub_nonneg.mpr (one_le_pow₀ hr.le (n := k)))
    refine le_trans ?_ ((add_le_add (parents_log hq hqd ht) (hst.trans (ih hu))).trans hc)
    rw [pow_succ]
    exact le_of_eq (by ring)

/-- Start at the last point of a positive height, then take *all* its
k-fold inverse images. They all have height exactly m+k. -/
theorem population_lower (hq : 1 < b - d) (hqd : b - d ≤ d) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    branchRatio b d * (log (last b d m : ℝ) - radius b d) * (rate b d ^ k - 1) ≤
      log (population b d (m + k) : ℝ) := by
  have ht := (show 0 < d by omega).trans_le (le_last b d m)
  have hh := tree_le_population hq hm (last_first hq hqd m) k
  exact (tree_log hq hqd ht k).trans (log_le_log
    (Nat.cast_pos.mpr (card_pos.mpr (tree_nonempty hq _ _))) (by exact_mod_cast hh))

theorem population_upper (hq : 1 < b - d) (hqd : b - d ≤ d)
    (hc : EndpointLaw b d (last b d) c) (h : ℕ) :
    log (population b d h : ℝ) ≤ c * rate b d ^ h + radius b d := by
  have hu := log_le_log (Nat.cast_pos.mpr (population_pos hq hqd h) :
    0 < (population b d h : ℝ)) (show (population b d h : ℝ) ≤ last b d h by
      exact_mod_cast population_le_last hq (by omega) h)
  linarith [(abs_le.mp (hc.2.1 h)).2]

/-- Logarithm of the total mass at height h divided by the natural scale. -/
def scaledMass (b d h : ℕ) : ℝ := log (population b d h : ℝ) / rate b d ^ h

/-- An effective two-sided bound. In the lower bound we grow the entire
inverse tree above the last point at height ceil(h/2). -/
theorem mass_bounds (hq : 1 < b - d) (hqd : b - d ≤ d)
    (hc : EndpointLaw b d (last b d) c) {h : ℕ} (hh : 0 < h) :
    branchRatio b d * c -
      branchRatio b d * (c + 2 * radius b d) / rate b d ^ (h / 2) ≤ scaledMass b d h ∧
    scaledMass b d h ≤ c + radius b d / rate b d ^ h := by
  have hd : 0 < d := by omega
  have hr := rate_gt hq hd
  have hr₀ : 0 < rate b d := by linarith
  have hβ := branchRatio_pos hq hqd
  have hR := radius_pos hq hd
  have hp : 0 < rate b d ^ h := by positivity
  unfold scaledMass
  constructor
  · let k := h / 2
    let m := h - k
    have hm : 0 < m := by unfold m k; omega
    have hkm : k ≤ m := by unfold m k; omega
    have he : m + k = h := by unfold m k; omega
    have hx := population_lower hq hqd hm k
    rw [he] at hx
    have hlow := (abs_le.mp (hc.2.1 m)).1
    have hl : c * rate b d ^ m - 2 * radius b d ≤ log (last b d m : ℝ) - radius b d :=
      by linarith
    have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hβ.le)
      (sub_nonneg.mpr (one_le_pow₀ hr.le (n := k)))
    have hw := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr.le hkm)
      (mul_pos hβ hR).le
    apply (le_div_iff₀ hp).mpr
    refine le_trans ?_ (hn.trans hx)
    rw [← he, pow_add, sub_mul, mul_comm (rate b d ^ m),
      show (m + k) / 2 = k by rw [he], ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]
    linarith [mul_pos hβ hR]
  · rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    exact population_upper hq hqd hc h

theorem half_pow_atTop {r : ℝ} (hr : 1 < r) :
    Tendsto (fun h : ℕ => r ^ (h / 2)) atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt hr).comp
    (show Tendsto (fun h : ℕ => h / 2) atTop atTop from ?_)
  exact tendsto_atTop.2 fun n => (eventually_ge_atTop (n * 2)).mono fun h hh =>
    (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hh

/-- With a complete number of digit choices in each residue class, the
mass and the upper endpoint have exactly the same log asymptotic. -/
theorem mass_limit_of_dvd (hq : 1 < b - d) (hqd : b - d ≤ d) (hm : b - d ∣ b)
    (hc : EndpointLaw b d (last b d) c) :
    Tendsto (scaledMass b d) atTop (𝓝 c) := by
  have hr := rate_gt hq (by omega)
  have hβ := branchRatio_one hq (by omega) hm
  have hl : Tendsto (fun h : ℕ => c - (c + 2 * radius b d) / rate b d ^ (h / 2))
      atTop (𝓝 c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub
      ((tendsto_const_nhds (x := c + 2 * radius b d)).div_atTop (half_pow_atTop hr))
  have hu : Tendsto (fun h : ℕ => c + radius b d / rate b d ^ h) atTop (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := radius b d)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0] with h hh
    simpa only [hβ, one_mul] using (mass_bounds hq hqd hc hh).1
  · filter_upwards [eventually_gt_atTop 0] with h hh
    exact (mass_bounds hq hqd hc hh).2

/-- In all active q ≥ 2 cases the rescaled mass stays between two fixed
positive constants from some height onward. -/
theorem mass_envelope (hq : 1 < b - d) (hqd : b - d ≤ d) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ h : ℕ in atTop,
      A * rate b d ^ h ≤ log (population b d h : ℝ) ∧
      log (population b d h : ℝ) ≤ B * rate b d ^ h := by
  obtain ⟨c, hc⟩ := last_law hq hqd
  have hc₀ := hc.1
  have hβ := branchRatio_pos hq hqd
  have hr := rate_gt hq (by omega)
  have hr₀ : 0 < rate b d := by linarith
  have hR := radius_pos hq (by omega)
  have hp : 0 < branchRatio b d * c / 2 := by positivity
  refine ⟨_, c + radius b d, hp, by positivity, ?_⟩
  have ht := (tendsto_const_nhds (x := branchRatio b d * (c + 2 * radius b d))).div_atTop
    (half_pow_atTop hr)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const hp] with h hh he
  have hl := (mass_bounds hq hqd hc hh).1
  have hu := population_upper hq hqd hc h
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < rate b d ^ h)).mp
    exact le_trans (by linarith) hl
  · linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hr.le (n := h)) hR.le]

/-- Growth law for the total number of inputs at height h, for all
2 ≤ q ≤ d. In particular the class sizes grow doubly exponentially. -/
theorem population_loglog_limit (hq : 1 < b - d) (hqd : b - d ≤ d) :
    Tendsto (fun h : ℕ => log (log (population b d h : ℝ)) / h)
      atTop (𝓝 (log (rate b d))) := by
  obtain ⟨A, B, hA, hB, he⟩ := mass_envelope hq hqd
  have hr : 0 < rate b d := by linarith [rate_gt hq (by omega)]
  have ht (u : ℝ) : Tendsto (fun h : ℕ => log u / h + log (rate b d))
      atTop (𝓝 (log (rate b d))) := by
    simpa only [zero_add] using
      ((tendsto_const_nhds (x := log u)).div_atTop tendsto_natCast_atTop_atTop).add
        (tendsto_const_nhds (x := log (rate b d)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht A) (ht B)
  · filter_upwards [he, eventually_gt_atTop 0] with h hh hp
    have h₁ := log_le_log (by positivity) hh.1
    have h₂ := div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (h : ℝ))
    rwa [log_mul hA.ne' (by positivity), log_pow, add_div,
      mul_div_cancel_left₀ _ (by positivity)] at h₂
  · filter_upwards [he, eventually_gt_atTop 0] with h hh hp
    have h₁ := log_le_log ((show 0 < A * rate b d ^ h by positivity).trans_le hh.1) hh.2
    have h₂ := div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (h : ℝ))
    rwa [log_mul hB.ne' (by positivity), log_pow, add_div,
      mul_div_cancel_left₀ _ (by positivity)] at h₂

end
end Mimic
