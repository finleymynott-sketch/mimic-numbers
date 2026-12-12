import Solution.Lower
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Growth on the logarithmic scale

Both sharp endpoints follow the same expanding recurrence up to bounded
additive error on the log scale. A pair of nested bounds extracts a
positive limiting constant for each endpoint, with a certified error
at every height.
-/

namespace Mimic

open Real Function Filter
open scoped Topology

variable {b q d n t h : ℕ}

/-- A high nonzero digit cannot be lost by evaluation at a positive radix. -/
theorem read_pow_lower (hb : 1 < b) (hq : 0 < q) (k : ℕ) (hn : b ^ k ≤ n) :
    q ^ k ≤ readAt b q n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn ⊢
    exact read_pos hb hq hn
  | succ k ih =>
    have hd : b ^ k ≤ n / b := (Nat.le_div_iff_mul_le (by omega)).mpr
      (by rwa [← pow_succ])
    rw [read_split hb q, pow_succ']
    exact (Nat.mul_le_mul_left q (ih hd)).trans (Nat.le_add_left ..)

theorem read_pow_upper (hb : 1 < b) (hq : 1 < q) (k : ℕ) (hn : n < b ^ k) :
    readAt b q n + b ≤ b * q ^ k := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ k ih =>
    have hd : n / b < b ^ k := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (by rwa [← pow_succ])
    have h := Nat.mul_le_mul_left q (ih hd)
    have hr := Nat.mod_lt n (by omega : 0 < b)
    have := Nat.mul_le_mul_right b hq
    rw [read_split hb q, pow_succ', mul_left_comm b q]
    rw [mul_add] at h
    omega

noncomputable section

/-- Expansion ratio for logarithms of inverse images. -/
def rate (b d : ℕ) : ℝ := log b / log (↑(b - d : ℕ) : ℝ)

/-- An explicit bound on the log-scale deviation of an endpoint from the
limiting exponential. -/
def radius (b d : ℕ) : ℝ := (rate b d + 1) * log b / (rate b d - 1)

theorem rate_gt (hq : 1 < b - d) (hd : 0 < d) : 1 < rate b d := by
  have hp : 0 < log (↑(b - d : ℕ) : ℝ) := log_pos (by exact_mod_cast hq)
  apply (one_lt_div hp).mpr
  exact log_lt_log (by positivity) (by exact_mod_cast (show b - d < b by omega))

theorem rate_mul (hq : 1 < b - d) : rate b d * log (↑(b - d : ℕ) : ℝ) = log b :=
  div_mul_cancel₀ _ (log_pos (by exact_mod_cast hq)).ne'

theorem radius_pos (hq : 1 < b - d) (hd : 0 < d) : 0 < radius b d := by
  have h := rate_gt hq hd
  have hl : 0 < log (b : ℝ) := log_pos (by exact_mod_cast (show 1 < b by omega))
  unfold radius
  exact div_pos (mul_pos (by linarith) hl) (by linarith)

theorem radius_mul (hq : 1 < b - d) (hd : 0 < d) :
    radius b d * (rate b d - 1) = (rate b d + 1) * log b :=
  div_mul_cancel₀ _ (sub_pos.mpr (rate_gt hq hd)).ne'

/-- Uniform error for every inverse branch. -/
theorem step_log_bound (hq : 1 < b - d) (hd : 0 < d) (hn : 0 < n) :
    |log (n : ℝ) - rate b d * log (step b d n : ℝ)| ≤ radius b d * (rate b d - 1) := by
  have hb : 1 < b := by omega
  have hp : 0 < b - d := by omega
  let k := Nat.log b n
  let q := b - d
  have hl : b ^ k ≤ n := Nat.pow_log_le_self b hn.ne'
  have hu : n < b ^ (k + 1) := Nat.lt_pow_succ_log_self hb n
  have hfl : q ^ k ≤ step b d n := read_pow_lower hb hp k hl
  have hfu : step b d n ≤ b * q ^ (k + 1) :=
    (Nat.le_add_right ..).trans (read_pow_upper hb hq _ hu)
  have hn' : 0 < (n : ℝ) := by positivity
  have hf : 0 < (step b d n : ℝ) := Nat.cast_pos.mpr (read_pos hb hp hn)
  have hq' : 0 < (q : ℝ) := by unfold q; positivity
  have h₁ := log_le_log (show 0 < (b : ℝ) ^ k by positivity)
    (show (b : ℝ) ^ k ≤ n by exact_mod_cast hl)
  have h₂ := log_lt_log hn' (show (n : ℝ) < (b : ℝ) ^ (k + 1) by exact_mod_cast hu)
  have h₃ := log_le_log (show 0 < (q : ℝ) ^ k by positivity)
    (show (q : ℝ) ^ k ≤ (step b d n : ℝ) by exact_mod_cast hfl)
  have h₄ := log_le_log hf (show (step b d n : ℝ) ≤ (b : ℝ) * q ^ (k + 1)
    by exact_mod_cast hfu)
  rw [log_mul (by positivity) (by positivity)] at h₄
  rw [log_pow] at h₁ h₂ h₃ h₄
  push_cast at h₂ h₄
  have hr : 0 < rate b d := by linarith [rate_gt hq hd]
  have hb' : 0 < log (b : ℝ) := log_pos (by exact_mod_cast hb)
  have he : rate b d * log q = log b := rate_mul hq
  rw [radius_mul hq hd, abs_le]
  constructor
  · have := mul_le_mul_of_nonneg_left h₄ hr.le
    linarith [congrArg (fun z : ℝ => ((k : ℝ) + 1) * z) he]
  · have := mul_le_mul_of_nonneg_left h₃ hr.le
    linarith [congrArg (fun z : ℝ => (k : ℝ) * z) he, mul_pos hr hb']

/-- A purely real recurrence lemma. An orbit with bounded additive error
tracks a single expanding geometric progression to bounded distance. -/
theorem geometric_shadow {r R : ℝ} (hr : 1 < r) (hR : 0 ≤ R) (u : ℕ → ℝ)
    (hstep : ∀ k, |u (k + 1) - r * u k| ≤ R * (r - 1)) (hl : ∃ k, R < u k) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, |u k - c * r ^ k| ≤ R := by
  have hr0 : 0 < r := by linarith
  let low := fun k : ℕ => (u k - R) / r ^ k
  let high := fun k : ℕ => (u k + R) / r ^ k
  have hlow : Monotone low := by
    apply monotone_nat_of_le_succ
    intro k
    unfold low
    rw [pow_succ', ← div_div]
    have hp := (abs_le.mp (hstep k)).1
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [le_div_iff₀ hr0]
    linarith
  have hhigh : Antitone high := by
    apply antitone_nat_of_succ_le
    intro k
    unfold high
    rw [pow_succ', ← div_div]
    have hp := (abs_le.mp (hstep k)).2
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_le_iff₀ hr0]
    linarith
  have hcross : ∀ i j, low i ≤ high j := by
    intro i j
    have hle : low (max i j) ≤ high (max i j) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (hlow (le_max_left i j)).trans (hle.trans (hhigh (le_max_right i j)))
  have hbounded : BddAbove (Set.range low) := by
    refine ⟨high 0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hcross k 0
  let c := sSup (Set.range low)
  have hlc (k : ℕ) : low k ≤ c := le_csSup hbounded ⟨k, rfl⟩
  have hch (k : ℕ) : c ≤ high k := by
    refine csSup_le (Set.range_nonempty low) ?_
    rintro _ ⟨j, rfl⟩
    exact hcross j k
  obtain ⟨j, hj⟩ := hl
  refine ⟨c, (div_pos (sub_pos.mpr hj) (by positivity : 0 < r ^ j)).trans_le (hlc j), ?_⟩
  intro k
  have hp : 0 < r ^ k := by positivity
  have ha := (div_le_iff₀ hp).mp (hlc k)
  have hb := (le_div_iff₀ hp).mp (hch k)
  rw [abs_le]
  constructor <;> linarith

/-- A fixed absolute error disappears on division by the geometric scale. -/
theorem normalized_limit {r R c : ℝ} (hr : 1 < r) (u : ℕ → ℝ)
    (h : ∀ k : ℕ, |u k - c * r ^ k| ≤ R) :
    Tendsto (fun k : ℕ => u k / r ^ k) atTop (𝓝 c) := by
  have hr0 : 0 < r := by linarith
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun k => norm_nonneg _) (g := fun k => R / r ^ k) ?_
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hr))
  intro k
  have hp : 0 < r ^ k := by positivity
  have he : (u k - c * r ^ k) / r ^ k = u k / r ^ k - c := by
    rw [sub_div, mul_div_cancel_right₀ _ hp.ne']
  rw [Real.norm_eq_abs, ← he, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h k) hp.le

/-- Both a limit and an effective error bar, so finite iterations give
rigorously enclosing intervals for the otherwise implicit constant. -/
def EndpointLaw (b d : ℕ) (e : ℕ → ℕ) (c : ℝ) : Prop :=
  0 < c ∧ (∀ k : ℕ, |log (e k : ℝ) - c * rate b d ^ k| ≤ radius b d) ∧
  Tendsto (fun k : ℕ => log (e k : ℝ) / rate b d ^ k) atTop (𝓝 c)

theorem endpoint_law (hq : 1 < b - d) (hd : 0 < d) (e : ℕ → ℕ)
    (hp : ∀ k, 0 < e k) (hmono : StrictMono e)
    (hstep : ∀ k, step b d (e (k + 1)) = e k) : ∃ c, EndpointLaw b d e c := by
  have hr := rate_gt hq hd
  have hs (k : ℕ) : |log (e (k + 1) : ℝ) - rate b d * log (e k : ℝ)| ≤
      radius b d * (rate b d - 1) := by
    simpa only [hstep] using step_log_bound hq hd (hp (k + 1))
  obtain ⟨j, hj⟩ := exists_nat_gt (exp (radius b d))
  have hl : exp (radius b d) < (e j : ℝ) :=
    hj.trans_le (by exact_mod_cast (show j ≤ e j from hmono.id_le j))
  have hh := log_lt_log (exp_pos _) hl
  rw [log_exp] at hh
  obtain ⟨c, hc, hc'⟩ := geometric_shadow hr (radius_pos hq hd).le
    (fun k => log (e k : ℝ)) hs ⟨j, hh⟩
  exact ⟨c, hc, hc', normalized_limit hr _ hc'⟩

theorem earliest_law (hq : 1 < b - d) (hqd : b - d ≤ d) :
    ∃ c, EndpointLaw b d (earliest b d) c := by
  have hd : d < b := by omega
  refine endpoint_law hq (by omega) _ (fun k =>
    (hit_valid (by omega) hd.le (earliest_first hd hqd k).1).1) (earliest_mono hd hqd) ?_
  rintro (_ | k)
  · exact read_two_mul hd hqd
  · rw [earliest_succ, step, read_smallLift (by omega) (by omega)]

theorem last_law (hq : 1 < b - d) (hqd : b - d ≤ d) :
    ∃ c, EndpointLaw b d (last b d) c := by
  refine endpoint_law hq (by omega) _
    (fun k => (show 0 < d by omega).trans_le (le_last b d k))
    (strictMono_nat_of_lt_succ fun k => by have := last_growth hq hqd k; omega) ?_
  intro k
  rw [last_succ, step, read_upper hq (Nat.sub_le b d)]

/-- Every representative of a height lies on this double exponential
scale, with constants independent of both the input and the height. -/
theorem height_envelope (hq : 1 < b - d) (hqd : b - d ≤ d) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ h n : ℕ, First b d h n →
      A * rate b d ^ h ≤ log (n : ℝ) ∧ log (n : ℝ) ≤ B * rate b d ^ h := by
  have hd : 0 < d := by omega
  have hr := rate_gt hq hd
  have hR := radius_pos hq hd
  have hl : 0 < log (d : ℝ) := log_pos (by exact_mod_cast (show 1 < d by omega))
  obtain ⟨a, ha, hlow, _⟩ := earliest_law hq hqd
  obtain ⟨c, hc, hhigh, _⟩ := last_law hq hqd
  refine ⟨a * log d / (log d + radius b d), c + radius b d,
    by positivity, by positivity, ?_⟩
  intro h n hf
  have he := earliest_le_of_first (by omega) hqd hf
  have hd' : d ≤ earliest b d h :=
    (earliest_mono (by omega) hqd).monotone (Nat.zero_le h)
  have hp : 0 < (earliest b d h : ℝ) := by exact_mod_cast (hd.trans_le hd')
  have hn : 0 < (n : ℝ) := by exact_mod_cast (hd.trans_le (hd'.trans he))
  have hl' := log_le_log hp (by exact_mod_cast he : (earliest b d h : ℝ) ≤ n)
  have hu := log_le_log hn (by exact_mod_cast le_last_of_hit hq hf.1 :
    (n : ℝ) ≤ last b d h)
  have hdn := log_le_log (show 0 < (d : ℝ) by positivity)
    (show (d : ℝ) ≤ n by exact_mod_cast hd'.trans he)
  constructor
  · have h₁ := (abs_le.mp (hlow h)).1
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h₂ : a * rate b d ^ h ≤ log n + radius b d := by linarith
    linarith [mul_le_mul_of_nonneg_right h₂ hl.le, mul_le_mul_of_nonneg_right hdn hR.le]
  · have h₁ := (abs_le.mp (hhigh h)).2
    have h₂ := mul_le_mul_of_nonneg_left (one_le_pow₀ hr.le (n := h)) hR.le
    linarith

/-- The error in predicting the height from the double logarithm is bounded
uniformly over every positive multiple. -/
theorem height_loglog (hq : 1 < b - d) (hqd : b - d ≤ d) :
    ∃ C : ℝ, ∀ h n : ℕ, First b d h n →
      |log (log (n : ℝ)) - h * log (rate b d)| ≤ C := by
  obtain ⟨A, B, hA, hB, he⟩ := height_envelope hq hqd
  have hr : 0 < rate b d := by linarith [rate_gt hq (by omega)]
  refine ⟨max (-log A) (log B), ?_⟩
  intro h n hf
  obtain ⟨hl, hu⟩ := he h n hf
  have hp : 0 < A * rate b d ^ h := by positivity
  have h₁ := log_le_log hp hl
  have h₂ := log_le_log (hp.trans_le hl) hu
  rw [log_mul (by positivity) (by positivity), log_pow] at h₁ h₂
  rw [abs_le]
  constructor
  · linarith [le_max_left (-log A) (log B)]
  · linarith [le_max_right (-log A) (log B)]

end
end Mimic
