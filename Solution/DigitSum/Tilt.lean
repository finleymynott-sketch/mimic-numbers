import Solution.DigitSum.Near

/-!
# A computable exponent for the exceptional second height

Tilt the row by z^t. The slope inequalities make any prescribed interior
coefficient a mode for a suitable positive z. Comparing the mode to the
sum gives upper and lower bounds that lose only the length of the row.
-/

namespace Mimic.DigitSum
open Finset Real
noncomputable section

variable {d m L t : ℕ} {z : ℝ}

/-- The one-digit generating polynomial. -/
def poly (d : ℕ) (z : ℝ) := ∑ j ∈ range (d+1), z^j

def term (d L : ℕ) (z : ℝ) (t : ℕ) : ℝ := ways d L t * z^t

theorem poly_pos (d : ℕ) (hz : 0 < z) : 0 < poly d z :=
  sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (by omega))

theorem expansion (hd : 0 < d) (L : ℕ) (z : ℝ) :
    ∑ t ∈ range (L*d+1), term d L z t = poly d z ^ L := by
  simp only [term, ← nsmul_eq_mul, group hd]
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ (d+1), sum_blocks, pow_succ, mul_comm (poly d z ^ L),
      poly, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← poly, ← ih, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    rw [low hd (mem_range.mp hn), read_small (mem_range.mp hi), pow_add, mul_comm]

theorem term_le (hd : 0 < d) (hz : 0 < z) (ht : t ≤ L*d) :
    term d L z t ≤ poly d z ^ L := by
  rw [← expansion hd]
  exact single_le_sum (f := term d L z) (fun _ _ => by unfold term; positivity)
    (mem_range.mpr (Nat.lt_succ_iff.mpr ht))

theorem make_mode (hd : 0 < d) (ht : 0 < t) (hb : t ≤ L*d) :
    ∃ z : ℝ, 0 < z ∧ ∀ i : ℕ, term d L z i ≤ term d L z t := by
  let f := fun n : ℕ => (ways d L n : ℝ)
  let z := f (t-1) / f t
  have hp : 0 < f t := Nat.cast_pos.mpr ((ways_pos hd).mpr (by omega))
  have hm : 0 < f (t-1) := Nat.cast_pos.mpr ((ways_pos hd).mpr (by omega))
  have hz : 0 < z := div_pos hm hp
  have he : f t * z = f (t-1) := mul_div_cancel₀ _ hp.ne'
  have inc (i : ℕ) (hi : i < t) : term d L z i ≤ term d L z (i+1) := by
    have hs := shape hd L i (t-1 : ℕ) (by omega)
    rw [show (↑(t-1 : ℕ) : ℤ)+1 = t by omega, ← Nat.cast_succ] at hs
    have hr : f i * f t ≤ f (i+1) * f (t-1) := by unfold f; exact_mod_cast hs
    have hh : f i ≤ f (i+1) * z := (mul_le_mul_iff_left₀ hp).mp
      (hr.trans_eq (by rw [← he]; ring))
    change f i*z^i ≤ f (i+1)*z^(i+1)
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  have dec (i : ℕ) (hi : t ≤ i) : term d L z (i+1) ≤ term d L z i := by
    have hs := shape hd L (t-1 : ℕ) i (by omega)
    rw [show (↑(t-1 : ℕ) : ℤ)+1 = t by omega, ← Nat.cast_succ] at hs
    have hr : f (t-1) * f (i+1) ≤ f t * f i := by unfold f; exact_mod_cast hs
    have hh : f (i+1)*z ≤ f i := (mul_le_mul_iff_right₀ hp).mp
      (le_trans (by rw [← he]; ring_nf; exact le_rfl) hr)
    change f (i+1)*z^(i+1) ≤ f i*z^i
    rw [pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  refine ⟨z, hz, ?_⟩
  intro i
  rcases le_total t i with hi | hi
  · induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i h ih => exact (dec i h).trans ih
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hi
    have hl (n : ℕ) (hn : i+n ≤ t) : term d L z i ≤ term d L z (i+n) := by
      induction n with
      | zero => simp
      | succ n ih => exact (ih (by omega)).trans (inc _ hn)
    exact (hl k hk.ge).trans_eq (congrArg _ hk.symm)

theorem row_le (hd : 0 < d) (ht : 0 < t) (hb : t ≤ L*d) :
    ∃ z : ℝ, 0 < z ∧ poly d z ^ L ≤ (↑(L*d+1) : ℝ) * term d L z t := by
  obtain ⟨z, hz, hm⟩ := make_mode hd ht hb
  refine ⟨z, hz, ?_⟩
  rw [← expansion hd]
  exact (sum_le_sum (s := range (L*d+1)) (fun i _ => hm i)).trans_eq (by simp)

/-- Logarithmic rate per group of 2d+1 digits at the lower edge. -/
def cost (d : ℕ) (z : ℝ) := width d * log (poly d z) - target d * log z

def slopeRate (d : ℕ) := sInf {r | ∃ z : ℝ, 0 < z ∧ cost d z = r}

def exponent (d : ℕ) := slopeRate d / (width d * log (↑(d+1) : ℝ))

theorem cost_upper (hd : 0 < d) (hz : 0 < z) (m : ℕ) :
    log (edge d m : ℝ) ≤ m * cost d z := by
  have ht : target d*m ≤ width d*m*d := by rw [width_mul]; omega
  have h₁ := term_le hd hz ht
  change (edge d m : ℝ) * z^(target d*m) ≤ _ at h₁
  have he : 0 < (edge d m : ℝ) := Nat.cast_pos.mpr (edge_pos hd m)
  have hl := log_le_log (by positivity) h₁
  rw [log_mul he.ne' (by positivity), log_pow, log_pow, Nat.cast_mul, Nat.cast_mul] at hl
  unfold cost
  linarith

theorem rate_le_cost (hd : 0 < d) (hz : 0 < z) : slopeRate d ≤ cost d z := by
  apply csInf_le _ (show cost d z ∈ {r | ∃ x : ℝ, 0 < x ∧ cost d x = r} from ⟨z, hz, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  simpa using (log_natCast_nonneg _).trans (cost_upper hd hx 1)

theorem log_edge_upper (hd : 0 < d) (m : ℕ) :
    log (edge d m : ℝ) ≤ m * slopeRate d := by
  by_cases hm : m = 0
  · simp [hm, edge, ways_start]
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (m : ℝ))]
  apply le_csInf
  · exact ⟨cost d 1, 1, one_pos, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [div_le_iff₀ (by positivity : 0 < (m : ℝ)), mul_comm]
    exact cost_upper hd hz m

theorem log_edge_lower (hd : 0 < d) (hm : 0 < m) :
    m * slopeRate d ≤ log (edge d m : ℝ) + log (↑(width d*m*d+1) : ℝ) := by
  have ht : 0 < target d*m := by unfold target; positivity
  have hb : target d*m ≤ width d*m*d := by rw [width_mul]; omega
  obtain ⟨z, hz, h⟩ := row_le hd ht hb
  change _ ≤ _ * ((edge d m : ℝ) * z^(target d*m)) at h
  have hp := poly_pos d hz
  have he : 0 < (edge d m : ℝ) := Nat.cast_pos.mpr (edge_pos hd m)
  have hl := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul he.ne' (by positivity),
    log_pow, log_pow, Nat.cast_mul (target d), Nat.cast_mul (width d)] at hl
  refine (mul_le_mul_of_nonneg_left (rate_le_cost hd hz) (Nat.cast_nonneg m)).trans ?_
  unfold cost
  linarith

end
end Mimic.DigitSum
