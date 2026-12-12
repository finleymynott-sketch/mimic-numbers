import Solution.Concentration
import Mathlib.Tactic.FieldSimp

/-!
# Concentration for the repeated digit sum

Uniform density zero at each fixed height does not automatically give
concentration near the current record. Here the height is allowed to
increase with the cutoff. We propagate a summable error and compare the
required window sizes with the tower of first appearances.
-/

namespace Mimic

open Finset Smoothing Function

variable {b d W L N : ℕ}

namespace Smoothing

/-- Use at most two extra blocks to move from aligned to arbitrary intervals.
Unlike a factor-of-two estimate, the additive cost can be summed over levels. -/
theorem extend_aligned {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1)
    (hL : 0 < L) (hW : 0 < W) {c : ℝ} (hc : ∀ a, avg L f (L*a) ≤ c)
    (hN : L*W ≤ N) (x : ℕ) : avg N f x ≤ c + 2 / W := by
  have hp := (Nat.mul_pos hL hW).trans_le hN
  have hp' : 0 < (W : ℝ) := by positivity
  have h0 : 0 ≤ c := le_trans (div_nonneg (sum_nonneg (fun _ _ => (hf _).1))
    (Nat.cast_nonneg _)) (hc 0)
  by_cases hc' : 1 ≤ c
  · exact (avg_le hp (fun n => (hf n).2) x).trans
      (hc'.trans (le_add_of_nonneg_right (by positivity)))
  let y := L*(x / L)
  let t := N / L + 2
  have hy : y + x % L = x := Nat.div_add_mod ..
  have hh : x+N ≤ y+L*t ∧ L*t ≤ N+2*L := by
    have := Nat.div_add_mod N L
    have := Nat.mod_lt N hL
    have := Nat.mod_lt x hL
    have := Nat.mul_div_le N L
    unfold t
    rw [mul_add, mul_two]
    omega
  apply (avg_bound hp _).mpr
  apply (sum_on_subinterval (fun n => (hf n).1) (y := y) (by unfold y; exact Nat.mul_div_le ..)
    hh.1).trans
  rw [sum_blocks]
  calc
    _ ≤ ∑ _a ∈ range t, c * L := by
      apply sum_le_sum
      intro a _
      simp only [Nat.add_comm _ (L*a), ← Nat.add_assoc, y, ← Nat.mul_add]
      exact (avg_bound hL _).mp (hc _)
    _ = c * ↑(L*t) := by simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]; ring
    _ ≤ c * ((N : ℝ)+2*L) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hh.2) h0
    _ ≤ _ := by
      have hle : (L : ℝ)*W ≤ N := by exact_mod_cast hN
      have hw := mul_le_mul_of_nonneg_right (le_of_not_ge hc') (Nat.cast_nonneg (α := ℝ) L)
      have ha : 2 * (L : ℝ) ≤ 2 / W * N := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp']
        linarith
      linarith

/-- One smoothing step takes W to this window length. -/
def bigger (b W : ℕ) := b ^ (2*b*W^4) * W

theorem bigger_double (hb : 1 < b) (hW : 0 < W) : 2*W ≤ bigger b W := by
  apply Nat.mul_le_mul_right
  exact le_trans hb (Nat.le_self_pow (by positivity : 2*b*W^4 ≠ 0) b)

/-- An invariant with error reserve 6/W. The smoothing consumes 1/W,
the boundary consumes at most 2/W, and the next W is at least twice as big. -/
theorem bigger_avg (hb : 1 < b) (hW : 0 < W) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) {ε : ℝ}
    (ha : ∀ x, avg W f x ≤ ε - 6/W) (hN : bigger b W ≤ N) (x : ℕ) :
    avg N (fun n => f (readAt b 1 n)) x ≤ ε - 6/(bigger b W) := by
  let k := 2*b*W^4
  let δ : ℝ := 1 / (W : ℝ)^2
  have hp : 0 < (W : ℝ) := by positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have hw : (W : ℝ) * δ = 1 / W := by unfold δ; field_simp
  have hk : 2 * (b : ℝ) ≤ ((k : ℝ)+1) * δ^2 := by
    have he : (k : ℝ) * δ^2 = 2*b := by
      unfold k δ
      push_cast
      field_simp
    linarith [sq_nonneg δ]
  have hl (a : ℕ) : avg (b^k) (fun n => f (readAt b 1 n)) (b^k*a) ≤ ε - 5/W := by
    rw [aligned_digit_avg hb]
    have hh := avg_smooth hb hf hW ha hδ.le hk (readAt b 1 a)
    rw [hw] at hh
    exact hh.trans_eq (by ring)
  apply (extend_aligned (fun _ => hf _) (by positivity : 0 < b^k) hW hl hN x).trans
  have hd : 2*(W : ℝ) ≤ bigger b W := by exact_mod_cast bigger_double hb hW
  have hc : 6 / (bigger b W : ℝ) ≤ 3/W :=
    (div_le_div_iff₀ (by linarith) hp).mpr (by linarith)
  simp only [div_eq_mul_inv] at hc ⊢
  linarith

/-- The fifth power buffer ensures that one new averaging scale fits
below the next first appearance. -/
theorem bigger_fits (hb : 1 < b) (hd : 0 < d) (hw : (2*b+1)*5*d ≤ W)
    {t : ℕ} (ht : W^5 ≤ t) : bigger b W ^ 5 ≤ b^(t/d)-1 := by
  have hW : 0 < W := lt_of_lt_of_le (by positivity) hw
  have he : (2*b*W^4 + W)*5 ≤ t/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have hle : W ≤ W^4 := Nat.le_self_pow (by decide) _
    calc
      _ ≤ (2*b*W^4 + W^4)*5*d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hle _))
      _ = ((2*b+1)*5*d)*W^4 := by ring
      _ ≤ W*W^4 := Nat.mul_le_mul_right _ hw
      _ = W^5 := (pow_succ' ..).symm
      _ ≤ t := ht
  have hl : W < b^W := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hb _)
  have hg : bigger b W ^ 5 < b^(t/d) := by
    calc
      _ < (b^(2*b*W^4) * b^W)^5 := Nat.pow_lt_pow_left
        (Nat.mul_lt_mul_of_pos_left hl (by positivity)) (by decide)
      _ = b^((2*b*W^4 + W)*5) := by rw [← pow_add, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) he
  omega

end Smoothing

/-- Digit-sum height zero is the singleton d, in every interval. -/
theorem avg_zero_flag (b d : ℕ) (hN : 0 < N) (x : ℕ) :
    avg N (flag b d 0) x ≤ 1 / N := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases hx : x ≤ d
  · have he (i : ℕ) : By b d 0 (x + i) ↔ i = d - x := by
      simp only [By, Nat.le_zero, exists_eq_left, first_zero_iff]
      omega
    simp only [flag, he]
    rw [sum_ite_eq' _ _ (fun _ => (1 : ℝ))]
    split <;> simp
  · have he (i : ℕ) : ¬ By b d 0 (x+i) := by
      simp only [By, Nat.le_zero, exists_eq_left, first_zero_iff]
      omega
    simp [flag, he]

/-- A quantitative bound with a moving height. The same offset w
works for *every* height once W₀^5 fits below its first appearance. -/
theorem digit_sum_tight_at (hb : 1 < b) (hq : b-d = 1) {w W₀ : ℕ} (hw : 0 < w)
    (hlarge : (2*b+1)*5*d ≤ W₀) (hfit : W₀^5 ≤ earliest b d w) :
    ∀ h N : ℕ, earliest b d (h+w) ≤ N → ∀ x, avg N (flag b d h) x ≤ 7/W₀ := by
  have hd : 0 < d := by omega
  let K := (2*b+1)*5*d
  let ε : ℝ := 7/W₀
  have hK : 0 < K := by unfold K; positivity
  have hp : 0 < W₀ := hK.trans_le hlarge
  have hi (h : ℕ) : ∃ W : ℕ, K ≤ W ∧ W^5 ≤ earliest b d (h+w) ∧
      ∀ N ≥ W, ∀ x, avg N (flag b d h) x ≤ ε - 6/W := by
    induction h with
    | zero =>
      refine ⟨W₀, hlarge, by rwa [zero_add], ?_⟩
      intro N hN x
      have hs : 7 / (W₀ : ℝ) ≤ ε := le_rfl
      have hl := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < W₀)
        (by exact_mod_cast hN : (W₀ : ℝ) ≤ N)
      apply (avg_zero_flag b d (hp.trans_le hN) x).trans
      simp only [div_eq_mul_inv] at hs hl ⊢
      linarith
    | succ h ih =>
      obtain ⟨W, hW, ht, ha⟩ := ih
      have hW₀ := hK.trans_le hW
      have hr : earliest b d (h+1+w) = b^(earliest b d (h+w)/d)-1 := by
        have hh := earliest_digit_sum hb hq (h+w-1)
        rwa [show h+w-1+2 = h+1+w by omega, show h+w-1+1 = h+w by omega] at hh
      refine ⟨bigger b W, hW.trans ((by omega : W ≤ 2*W).trans (bigger_double hb hW₀)),
        by rw [hr]; exact bigger_fits hb hd hW ht, ?_⟩
      have he : flag b d (h+1) = fun n => flag b d h (readAt b 1 n) := by
        funext n
        simp only [flag, by_iff_hit (show d < b by omega), iterate_succ_apply, step, hq]
      rw [he]
      intro N hN x
      exact bigger_avg hb hW₀ (flag_bounds b d h) (ha W le_rfl) hN x
  intro h N hn x
  obtain ⟨W, _, ht, ha⟩ := hi h
  have hwN := (Nat.le_self_pow (by decide : 5 ≠ 0) W).trans (ht.trans hn)
  exact (ha N hwN x).trans (sub_le_self _ (by positivity))

end Mimic
