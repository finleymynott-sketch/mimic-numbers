import Solution

/-!
# Statement checks directly in the notation of the question

Read the public theorems below independently of the library's conventions.
Their statements use only standard Lean and Mathlib concepts. In particular,
the decimal maximum is required to be attained. The number in the last
inequalities counts actual multiples whose first hitting times lie within
two steps of that maximum.

Run with `lake env lean -DwarningAsError=true FromDigits.lean` after the build.
-/

namespace FromDigits
open Function Finset

/-- The upper bound question, including the target itself at time zero. -/
theorem boundedness (b d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) (hdb : d ≤ b) :
    let f := fun n : ℕ => Nat.ofDigits (b-d) (Nat.digits b n)
    (∃ K : ℕ, ∀ n h : ℕ, 0 < n → d ∣ n →
      (f^[h] n = d ∧ ∀ j < h, f^[j] n ≠ d) → h ≤ K) ↔ d = b ∨ 2*d < b := by
  change Mimic.Bounded b d ↔ _
  rw [(Mimic.main b d hb hd hdb).bounded]
  omega

/-- Every fixed finite collection of heights has vanishing frequency.
The estimate holds for every interval of N consecutive positive multiples. -/
theorem fixed_frequencies (b d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) (hdb : d ≤ b)
    (h : ℕ) (ε : ℝ) (he : 0 < ε) :
    let f := fun n : ℕ => Nat.ofDigits (b-d) (Nat.digits b n)
    ∃ W : ℕ, 0 < W ∧ ∀ N ≥ W, ∀ x : ℕ,
      (↑(#{i ∈ range N | ∃ t ≤ h, f^[t] (d*(x+1+i)) = d ∧
        ∀ j < t, f^[j] (d*(x+1+i)) ≠ d}) : ℝ) ≤ ε * N :=
  (Mimic.main b d hb hd hdb).uniform h ε he

open AddMonoidAlgebra in
/-- An exact count in the original domain. The right side uses a finite
product of geometric sums in Laurent variables. A monomial is indexed by
its vector of integer exponents, and multiplication adds these vectors. -/
theorem frequencies (b d X L h : ℕ) (hb : 2 ≤ b) (hd : 0 < d) (hdb : d ≤ b) (hx : X < b^L) :
    let f := fun n : ℕ => Nat.ofDigits (b-d) (Nat.digits b n)
    let A := fun t : ℕ =>
      ((∑ r ∈ range (X+1), single (Pi.single 0 (r : ℤ) : ℕ → ℤ) (1 : ℕ)) *
       ∏ i ∈ range t, ∏ j ∈ range L, ∑ a ∈ range b,
         single (Pi.single (i+1) (↑(a * (b-d)^j : ℕ) : ℤ) -
           Pi.single i (↑(a * b^j : ℕ) : ℤ)) (1 : ℕ) : AddMonoidAlgebra ℕ (ℕ → ℤ)).coeff
             (Pi.single t (d : ℤ))
    #{n ∈ range (X+1) | 0 < n ∧ d ∣ n ∧ f^[h] n = d ∧ ∀ j < h, f^[j] n ≠ d} =
      if h = 0 then (if d ≤ X then 1 else 0) else if d = b then 0 else A h - A (h-1) :=
  Mimic.distribution hb hd hdb hx h

private theorem realized {b d N : ℕ} (hd : d < b) (hq : b-d ≤ d) (hn : 0 < N) (h : ℕ) :
    (∃ i < N, Mimic.First b d h (d*(i+1))) ↔ h ≤ Mimic.record b d (d*N) := by
  have hp : 0 < d := by omega
  rw [← Mimic.record_support hd hq (Nat.le_mul_of_pos_right _ hn),
    Mimic.count_multipliers hp, Nat.mul_div_cancel_left _ hp, card_pos]
  simp only [Finset.Nonempty, mem_filter, mem_range, Nat.mul_comm d]

/-- A tail bound relative to the actual maximum of the observed heights.
The constant is uniform in the sample size and in the thresholds. -/
theorem concentration (b d : ℕ) (hd : d < b) (hb : b ≤ 2*d) :
    let f := fun n : ℕ => Nat.ofDigits (b-d) (Nat.digits b n)
    let takes := fun i h : ℕ =>
      f^[h] (d*(i+1)) = d ∧ ∀ j < h, f^[j] (d*(i+1)) ≠ d
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∃ R : ℕ,
      (∃ i < N, takes i R) ∧ (∀ i < N, ∀ h, takes i h → h ≤ R) ∧
      ∀ j k : ℕ, j+C+5*k ≤ R →
        2^k * #{i ∈ range N | ∃ h ≤ j, takes i h} ≤ N := by
  have hq : b-d ≤ d := by omega
  obtain ⟨C,hC,ht⟩ := Mimic.record_tail hd hq
  refine ⟨C,hC,fun N hn => ⟨Mimic.record b d (d*N), (realized hd hq hn _).mpr le_rfl,
    fun i hi h hh => (realized hd hq hn h).mp ⟨i,hi,hh⟩,?_⟩⟩
  intro j k hj
  have hf := ht N hn 0 j k hj
  simp only [Mimic.window, zero_add, add_comm 1] at hf
  exact hf

private theorem covered {N : ℕ} (hn : 0 < N) :
    let R := Mimic.record 10 7 (7*N)
    #{i ∈ range N | ∃ h ≤ R, R ≤ h+2 ∧ Mimic.First 10 7 h (7*(i+1))} +
      Mimic.DecimalSeven.outside 3 N = N := by
  intro R
  have hm : Mimic.DecimalSeven.outside 3 N =
      #{i ∈ range N | 3 ≤ R ∧ Mimic.By 10 7 (R-3) (7*(i+1))} := by
    rw [Mimic.DecimalSeven.outside]
    by_cases hr : 3 ≤ R
    · rw [if_pos hr, ← Mimic.window_prefix (by decide) (by decide), Mimic.window]
      simp only [zero_add, add_comm 1, hr, true_and]
      rfl
    · rw [if_neg hr]
      simp [hr]
  rw [hm, card_filter, card_filter, ← sum_add_distrib]
  refine Eq.trans ?_ (show (∑ _i ∈ range N, 1) = N by simp)
  apply sum_congr rfl
  intro i hi
  obtain ⟨h,hf⟩ := Mimic.exists_first (by decide : 1 < 10) (by decide : 7 < 10) (by decide)
    (by positivity : 0 < 7*(i+1)) (dvd_mul_right ..)
  have hl : h ≤ R := (realized (by decide : 7 < 10) (by decide) hn h).mp ⟨i,mem_range.mp hi,hf⟩
  have he (j : ℕ) : Mimic.First 10 7 j (7*(i+1)) ↔ j = h :=
    ⟨fun hj => Mimic.first_unique hj hf, fun hj => hj.symm ▸ hf⟩
  simp only [Mimic.By, he, ← and_assoc, exists_eq_right]
  split_ifs <;> omega

/-- The maximum is taken over the first N positive multiples of seven.
The proportion reaching that maximum or one or two steps less is at
least 10/11, and at least 99.9982 percent from one million onwards.
Each bound is sharp at exactly one sample size. -/
theorem seven (N : ℕ) (hn : 0 < N) :
    let f := fun n : ℕ => Nat.ofDigits 3 (Nat.digits 10 n)
    let takes := fun i h : ℕ =>
      f^[h] (7*(i+1)) = 7 ∧ ∀ j < h, f^[j] (7*(i+1)) ≠ 7
    ∃ R : ℕ, (∃ i < N, takes i R) ∧ (∀ i < N, ∀ h, takes i h → h ≤ R) ∧
      let A := #{i ∈ range N | ∃ h ≤ R, R ≤ h+2 ∧ takes i h}
      10*N ≤ 11*A ∧ (10*N = 11*A ↔ N = 11) ∧
      (1000000 ≤ N → 999982*N ≤ 1000000*A ∧
        (999982*N = 1000000*A ↔ N = 1000000)) := by
  refine ⟨Mimic.record 10 7 (7*N), (realized (by decide : 7 < 10) (by decide) hn _).mpr le_rfl,
    fun i hi h hh => (realized (by decide : 7 < 10) (by decide) hn h).mp ⟨i,hi,hh⟩,?_⟩
  let R := Mimic.record 10 7 (7*N)
  let A := #{i ∈ range N | ∃ h ≤ R, R ≤ h+2 ∧ Mimic.First 10 7 h (7*(i+1))}
  have he : A + Mimic.DecimalSeven.outside 3 N = N := covered hn
  obtain ⟨ha,ha'⟩ := Mimic.DecimalSeven.share_all hn
  change 10*N ≤ 11*A ∧ (10*N = 11*A ↔ N = 11) ∧
    (1000000 ≤ N → 999982*N ≤ 1000000*A ∧ (999982*N = 1000000*A ↔ N = 1000000))
  refine ⟨by omega,by omega,?_⟩
  intro h
  obtain ⟨hb,hb'⟩ := Mimic.DecimalSeven.share_million h
  omega

#print axioms FromDigits.boundedness
#print axioms FromDigits.fixed_frequencies
#print axioms FromDigits.frequencies
#print axioms FromDigits.concentration
#print axioms FromDigits.seven

end FromDigits
