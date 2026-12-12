import Solution.Distribution
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform smoothing by digital convolution

For the average P over shifts by 0,...,b-1 we prove the discrete energy bound
(k+1) (Pᵏf(x+1) - Pᵏf(x))² + 2b (Pᵏ⁺¹f(x))² ≤ 2b for functions valued in [0,1].
No distributional independence is assumed about the target set.
-/

namespace Mimic.Smoothing

open Function Finset

noncomputable section

/-- Average of w consecutive values, starting at x. -/
def avg (w : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := (∑ i ∈ range w, f (x + i)) / w

/-- Forward difference. -/
def diff (f : ℕ → ℝ) (x : ℕ) : ℝ := f (x + 1) - f x

/-- Local energy at time k. -/
def energy (b k : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  ((k : ℝ) + 1) * (diff f x) ^ 2 + 2 * b * (avg b f x) ^ 2

variable {w b k : ℕ} {f g : ℕ → ℝ} {x : ℕ} {c : ℝ}

theorem avg_const (hw : 0 < w) (c : ℝ) (x : ℕ) : avg w (fun _ => c) x = c := by
  have hn : (w : ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀ _ hn]

theorem avg_mono (h : ∀ n, f n ≤ g n) (w x : ℕ) : avg w f x ≤ avg w g x :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h (x + i)) (Nat.cast_nonneg _)

theorem avg_le (hw : 0 < w) (h : ∀ n, f n ≤ c) (x : ℕ) : avg w f x ≤ c :=
  (avg_mono (g := fun _ => c) h w x).trans_eq (avg_const hw c x)

theorem avg_add (w : ℕ) (f g : ℕ → ℝ) (x : ℕ) :
    avg w (fun i => f i + g i) x = avg w f x + avg w g x := by
  simp [avg, sum_add_distrib, add_div]

theorem avg_mul (w : ℕ) (c : ℝ) (f : ℕ → ℝ) (x : ℕ) :
    avg w (fun i => c * f i) x = c * avg w f x := by
  simp [avg, ← mul_sum, mul_div_assoc]

theorem avg_diff (w : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    avg w (diff f) x = diff (avg w f) x := by
  simp only [avg, diff, ← sub_div, sum_sub_distrib, Nat.add_right_comm x _ 1]

theorem avg_commute (w b : ℕ) : Function.Commute (avg w) (avg b) := by
  intro f
  funext x
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm, mul_right_comm]
  simp only [Nat.add_right_comm x]

theorem avg_iter_le (hb : 0 < b) (h : ∀ n, f n ≤ c) (k x : ℕ) :
    (avg b)^[k] f x ≤ c := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    rw [iterate_succ_apply']
    exact avg_le hb ih x

theorem variance (hw : 0 < w) (f : ℕ → ℝ) (x : ℕ) :
    ∑ i ∈ range w, (f (x + i) - avg w f x) ^ 2 =
      w * (avg w (fun j => (f j) ^ 2) x - (avg w f x) ^ 2) := by
  have hw' : (w : ℝ) ≠ 0 := by positivity
  have hs (g : ℕ → ℝ) : (∑ i ∈ range w, g (x + i)) = w * avg w g x := by
    rw [avg, mul_div_cancel₀ _ hw']
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [hs (fun i => f i ^ 2), hs f]
  ring

theorem jensen (hw : 0 < w) (f : ℕ → ℝ) (x : ℕ) :
    avg w (fun j => (f j) ^ 2) x ≥ (avg w f x) ^ 2 := by
  have hv := variance hw f x
  have hp : 0 ≤ (w : ℝ) * (avg w (fun j => (f j) ^ 2) x - (avg w f x) ^ 2) :=
    hv ▸ (show 0 ≤ ∑ i ∈ range w, (f (x + i) - avg w f x) ^ 2 from
      sum_nonneg (fun _ _ => sq_nonneg _))
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hp (by positivity : (0 : ℝ) < w))

theorem local_energy (hb : 1 < b) (f : ℕ → ℝ) (x : ℕ) :
    (diff f x) ^ 2 + 2 * b * (avg b f x) ^ 2 ≤
      2 * b * avg b (fun i => f i ^ 2) x := by
  have hsub : range 2 ⊆ range b := range_mono hb
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun i => (f (x + i) - avg b f x) ^ 2)
    hsub (fun _ _ _ => sq_nonneg _)
  rw [variance (by omega) f x] at hl
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.add_zero] at hl
  unfold diff
  linarith [sq_nonneg (f (x + 1) + f x - 2 * avg b f x)]

theorem energy_step (hb : 1 < b) (k : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    energy b (k + 1) (avg b f) x ≤ avg b (energy b k f) x := by
  have hj := jensen (show 0 < b by omega) (diff f) x
  rw [avg_diff] at hj
  have hl := local_energy hb (avg b f) x
  unfold energy
  rw [avg_add, avg_mul, avg_mul]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hj (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]

/-- The extra time step on the last term is essential. -/
theorem energy_bound (hb : 1 < b) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (k x : ℕ) :
    energy b k ((avg b)^[k] f) x ≤ 2 * b := by
  have h0 : 0 < b := by omega
  induction k generalizing x with
  | zero =>
    have hs : ∀ i, f i ^ 2 ≤ 1 := by
      intro i
      nlinarith [(hf i).1, (hf i).2]
    have hi := mul_le_mul_of_nonneg_left (avg_le h0 hs x) (by positivity : (0 : ℝ) ≤ 2 * b)
    simp only [iterate_zero_apply, energy, Nat.cast_zero, zero_add, one_mul]
    linarith [local_energy hb f x]
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (energy_step hb k _ x).trans (avg_le h0 ih x)

theorem gradient_bound (hb : 1 < b) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (k x : ℕ) :
    ((k : ℝ) + 1) * diff ((avg b)^[k] f) x ^ 2 ≤ 2 * b := by
  apply le_trans _ (energy_bound hb hf k x)
  unfold energy
  exact le_add_of_nonneg_right (by positivity)

theorem avg_close {δ : ℝ} (hδ : 0 ≤ δ) (hw : 0 < w)
    (hgrad : ∀ n, -δ ≤ diff f n) (x : ℕ) :
    f x ≤ avg w f x + w * δ := by
  have hdist (i : ℕ) : f x ≤ f (x + i) + i * δ := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hd := hgrad (x + i)
      unfold diff at hd
      rw [← Nat.add_assoc, Nat.cast_succ]
      linarith
  have hs : (∑ i ∈ range w, (f x - w * δ)) ≤ ∑ i ∈ range w, f (x + i) := by
    refine sum_le_sum ?_
    intro i hi
    have hiw : (i : ℝ) ≤ w := Nat.cast_le.mpr (mem_range.mp hi).le
    linarith [hdist i, mul_le_mul_of_nonneg_right hiw hδ]
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm] at hs
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (by positivity : (0 : ℝ) < w)).mpr hs)

/-- Finite estimate. A small average on every width-w interval gives a
uniform pointwise bound after enough independent digit shifts. -/
theorem avg_smooth (hb : 1 < b) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hw : 0 < w) (hc : ∀ x, avg w f x ≤ c) {δ : ℝ} (hδ : 0 ≤ δ)
    (hk : 2 * b ≤ ((k : ℝ) + 1) * δ ^ 2) (x : ℕ) :
    (avg b)^[k] f x ≤ c + w * δ := by
  have hg : ∀ n, -δ ≤ diff ((avg b)^[k] f) n := by
    intro n
    have hh := (gradient_bound hb hf k n).trans hk
    have hs := le_of_mul_le_mul_left hh (by positivity : (0 : ℝ) < k + 1)
    exact (abs_le_of_sq_le_sq' hs hδ).1
  refine (avg_close hδ hw hg x).trans (add_le_add_left ?_ _)
  rw [(avg_commute w b).iterate_right k f]
  exact avg_iter_le (by omega) hc k x

/-- A nonnegative function can be made uniformly sparse on some fixed
window, at each scale ε. For indicators this is zero upper Banach density. -/
def Thin (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ w : ℕ, 0 < w ∧ ∀ x, avg w f x ≤ ε

theorem smooth_thin (hb : 1 < b) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) (ht : Thin f)
    {ε : ℝ} (hε : 0 < ε) : ∃ k : ℕ, ∀ x, (avg b)^[k] f x ≤ ε := by
  obtain ⟨w, hw, hc⟩ := ht (ε / 2) (by positivity)
  let δ : ℝ := (ε / 2) / w
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((2 * b : ℝ) / δ ^ 2)
  have hh : 2 * b ≤ ((k : ℝ) + 1) * δ ^ 2 := by
    have ha := (div_lt_iff₀ (by positivity : 0 < δ ^ 2)).mp hk
    linarith [sq_nonneg δ]
  refine ⟨k, fun x => (avg_smooth hb hf hw hc hδ.le hh x).trans ?_⟩
  have hc' : w * δ = ε / 2 := mul_div_cancel₀ _ (by positivity : (w : ℝ) ≠ 0)
  linarith

end

end Mimic.Smoothing
