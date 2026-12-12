import Solution.Signed.Density
import Solution.Compute

/-!
# Complete histogram on the positive domain

Every first hit at height h costs at least h strict drops by a multiple of
d. In particular no height above floor(X/d) needs to be tested. We also
count the inputs that never hit, so the finite distribution is normalized
even in regimes where the hitting time is partial.
-/

namespace Mimic.Signed

open Function Finset

variable {b d n h X : ℕ}

theorem first_unique {j : ℕ} (hf : First b d h n) (hg : First b d j n) : h = j := by
  rcases lt_trichotomy h j with hl | he | hg'
  · exact (hg.2 h hl hf.1).elim
  · exact he
  · exact (hf.2 j hg' hg.1).elim

theorem cost (hb : 1 < b) (hd : 0 < d) (hf : First b d h n) : (h+1)*d ≤ n := by
  by_cases hx : 2*b < d
  · obtain ⟨rfl, rfl⟩ := (isolated_large hb hx).mp hf
    simp
  have hz : |(b : ℤ) - d| ≤ b := by rw [abs_le]; omega
  induction h generalizing n with
  | zero => simp [first_zero.mp hf]
  | succ h ih =>
    have he := (first_succ.mp hf).2
    have hn := ih he
    have hw : step b d n ≤ n := Int.toNat_le.mpr ((le_abs_self _).trans (read_abs_le hz _))
    have hl : step b d n < n := by
      apply lt_of_le_of_ne hw
      intro heq
      rw [heq] at he
      exact (Nat.succ_ne_self h) (first_unique hf he)
    obtain ⟨_, k, rfl⟩ := hit_valid hd hf.1
    have hk : h+1 < k := (Nat.mul_lt_mul_left hd).mp
      (by rw [mul_comm d (h+1)]; exact hn.trans_lt hl)
    rw [mul_comm]
    exact Nat.mul_le_mul_left d hk

theorem by_cutoff (hb : 1 < b) (hd : 0 < d) (hX : n ≤ X) :
    By b d (X / d) n ↔ ∃ h, First b d h n := by
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨_, hj⟩
  · rintro ⟨j, hj⟩
    have := (Nat.le_div_iff_mul_le hd).mpr ((cost hb hd hj).trans hX)
    exact ⟨j, by omega, hj⟩

/-- Includes just the positive multiples, using a finite, proved test for
never hitting the target. -/
def missed (b d X : ℕ) : ℕ :=
  #{n ∈ range (X+1) | 0 < n ∧ d ∣ n ∧ ¬ By b d (X/d) n}

theorem missed_spec (hb : 1 < b) (hd : 0 < d) (X : ℕ) :
    missed b d X =
      ({n | n ≤ X ∧ 0 < n ∧ d ∣ n ∧ ¬ ∃ h, Path b d h n} : Set ℕ).ncard := by
  have he :
      (↑({n ∈ range (X+1) | 0 < n ∧ d ∣ n ∧ ¬ By b d (X/d) n} : Finset ℕ) : Set ℕ) =
      {n | n ≤ X ∧ 0 < n ∧ d ∣ n ∧ ¬ ∃ h, Path b d h n} := by
    ext n
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_range, Nat.lt_succ_iff]
    apply and_congr_right
    intro hn
    simp only [by_cutoff hb hd hn, first_iff_path hd]
  rw [← he, Set.ncard_coe_finset, missed]

theorem sum_count (hd : 0 < d) (b X h : ℕ) :
    ∑ j ∈ range (h+1), count b d j X = #{n ∈ range (X+1) | By b d h n} := by
  simp only [count, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases hh : By b d h n
  · obtain ⟨hp, hm⟩ := by_valid hd hh
    rw [if_pos hh]
    obtain ⟨j, hj, hf⟩ := hh
    have he (i : ℕ) : (0 < n ∧ d ∣ n ∧ First b d i n) ↔ i = j :=
      ⟨fun hg => first_unique hg.2.2 hf, fun hij => ⟨hp, hm, hij.symm ▸ hf⟩⟩
    simp only [he]
    rw [sum_ite_eq' _ j (fun _ => 1), if_pos (mem_range.mpr (Nat.lt_succ_iff.mpr hj))]
  · rw [if_neg hh]
    apply sum_eq_zero
    intro i hi
    exact if_neg (fun hg => hh ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), hg.2.2⟩)

theorem complete (hb : 1 < b) (hd : 0 < d) {L : ℕ} (hX : X < b^L) :
    (∑ h ∈ range (X/d+1), bin b d L h X) + missed b d X = X/d := by
  simp only [← distribution hb hd hX]
  refine Eq.trans ?_ (Mimic.multiples_card hd X)
  rw [sum_count hd, missed, card_filter, card_filter,
    card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hh : By b d (X/d) n
  · obtain ⟨hp, hm⟩ := by_valid hd hh
    simp [hh, hp, hm]
  · simp [hh]

/-- The case d = 2b > 4 has one representative per height. -/
theorem boundary_count (hb : 2 < b) (h X : ℕ) :
    count b (2*b) h X = if boundary b h ≤ X then 1 else 0 := by
  rw [count, card_filter]
  have he (n : ℕ) : (0 < n ∧ 2*b ∣ n ∧ First b (2*b) h n) ↔ n = boundary b h := by
    refine ⟨fun hh => (boundary_iff hb h n).mp hh.2.2, ?_⟩
    intro hn
    have hf := (boundary_iff hb h n).mpr hn
    have hv := hit_valid (by omega) hf.1
    exact ⟨hv.1, hv.2, hf⟩
  simp only [he]
  rw [sum_ite_eq' _ _ (fun _ => 1)]
  simp

/-- Full statement under the positive-input convention, with no upper
bound on d. All statements refer to the exact transformation at b−d in ℤ. -/
structure Answer (b d : ℕ) : Prop where
  domain : ∀ h n, First b d h n ↔ Path b d h n
  formula : ∀ X L : ℕ, X < b^L → ∀ h, count b d h X = bin b d L h X
  normalized : ∀ X L : ℕ, X < b^L →
    (∑ h ∈ range (X/d+1), bin b d L h X) + missed b d X = X/d
  nonhits : ∀ X, missed b d X =
    ({n | n ≤ X ∧ 0 < n ∧ d ∣ n ∧ ¬ ∃ h, Path b d h n} : Set ℕ).ncard
  bounded : Bounded b d ↔ d < b-d ∨ d = b ∨ 2*b < d ∨ (b = 2 ∧ d = 4)
  negative : b < d → d < 2*b → ∀ h, {n | First b d (h+1) n}.Infinite
  boundary_case : 2 < b → d = 2*b → ∀ h n, First b d h n ↔ n = boundary b h
  uniform : ∀ h : ℕ, ∀ ε : ℝ, 0 < ε → ∃ W : ℕ, 0 < W ∧ ∀ N ≥ W, ∀ x,
    (window b d h x N : ℝ) ≤ ε * N
  executable : ∀ X bins : ℕ, Transfer.histogram b d X bins =
    (List.range bins).map (fun h => count b d h X)

theorem main (b d : ℕ) (hb : 1 < b) (hd : 0 < d) : Answer b d where
  domain := fun _ _ => first_iff_path hd
  formula := fun _ _ hx => distribution hb hd hx
  normalized := fun _ _ hx => complete hb hd hx
  nonhits := missed_spec hb hd
  bounded := bounded_iff hb hd
  negative := infinite_layer hb
  boundary_case := by rintro h rfl; exact boundary_iff h
  uniform := fun h _ he => uniform_density_zero hb hd h he
  executable := Transfer.histogram_eq hb hd

end Mimic.Signed
