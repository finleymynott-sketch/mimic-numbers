import Solution.Smoothing

/-!
# Inverse images of sparse sets under the sum of digits

An aligned block of bᵏ consecutive inputs gives exactly k convolutions
by the uniform digit distribution. Two such blocks cover a shifted one.
-/

namespace Mimic.Smoothing

open Function Finset

noncomputable section

variable {w b k m : ℕ} {f g : ℕ → ℝ} {c : ℝ}

theorem sum_on_subinterval (hf : ∀ n, 0 ≤ f n) {x y M N : ℕ}
    (hs : y ≤ x) (he : x + M ≤ y + N) :
    ∑ i ∈ range M, f (x + i) ≤ ∑ j ∈ range N, f (y + j) := by
  let shift := fun i : ℕ => x - y + i
  have hi : Set.InjOn shift (↑(range M)) := by
    intro i _ j _ hij
    simpa [shift] using hij
  have hsub : (range M).image shift ⊆ range N := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    have hm := mem_range.mp hi
    exact mem_range.mpr (by unfold shift; omega)
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => f (y + j))
    hsub (fun _ _ _ => hf _)
  rw [sum_image hi] at hh
  simpa only [shift, ← Nat.add_assoc, Nat.add_sub_of_le hs] using hh

theorem avg_bound (hw : 0 < w) (x : ℕ) :
    avg w f x ≤ c ↔ ∑ i ∈ range w, f (x + i) ≤ c * w :=
  div_le_iff₀ (by positivity : (0 : ℝ) < w)

/-- A bound on aligned blocks gives a bound on shifted blocks of the same width. -/
theorem shift_aligned (hw : 0 < w) (hf : ∀ n, 0 ≤ f n)
    (h : ∀ a, avg w f (w * a) ≤ c) (x : ℕ) : avg w f x ≤ 2 * c := by
  let y := w * (x / w)
  have hy : y + x % w = x := Nat.div_add_mod x w
  have hm := Nat.mod_lt x hw
  apply (avg_bound hw _).mpr
  apply (sum_on_subinterval hf (x := x) (y := y) (M := w) (N := w + w)
    (by omega) (by omega)).trans
  rw [sum_range_add]
  simp only [← Nat.add_assoc]
  have h₁ : ∑ i ∈ range w, f (y + i) ≤ c * w := (avg_bound hw _).mp (h _)
  have h₂ : ∑ i ∈ range w, f (y + w + i) ≤ c * w := by
    have he : y + w = w * (x / w + 1) := (Nat.mul_succ ..).symm
    rw [he]
    exact (avg_bound hw _).mp (h _)
  linarith

theorem Thin.uniform (ht : Thin f) (hf : ∀ n, 0 ≤ f n) {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ℕ, 0 < W ∧ ∀ N ≥ W, ∀ x, avg N f x ≤ ε := by
  obtain ⟨w, hw, hu⟩ := ht (ε / 2) (by positivity)
  refine ⟨w, hw, ?_⟩
  intro N hN x
  let t := N / w + 1
  have hwN : N ≤ w * t ∧ w * t ≤ 2 * N := by
    have := Nat.div_add_mod N w
    have := Nat.mod_lt N hw
    unfold t
    rw [Nat.mul_succ]
    omega
  apply (avg_bound (hw.trans_le hN) _).mpr
  apply (sum_on_subinterval hf (x := x) (y := x) (M := N) (N := w * t)
    le_rfl (by omega)).trans
  rw [sum_blocks]
  calc
    _ ≤ ∑ _a ∈ range t, ε / 2 * w := by
      refine sum_le_sum ?_
      intro a _
      simp only [Nat.add_comm _ (w * a), ← Nat.add_assoc]
      exact (avg_bound hw _).mp (hu _)
    _ = ε / 2 * ((w * t : ℕ) : ℝ) := by
      rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]
      ring
    _ ≤ ε * N := by
      have hh : ((w * t : ℕ) : ℝ) ≤ 2 * N := by exact_mod_cast hwN.2
      linarith [mul_le_mul_of_nonneg_left hh hε.le]

theorem Thin.mono (hg : Thin g) (hle : ∀ n, f n ≤ g n) : Thin f := by
  intro ε hε
  obtain ⟨w, hw, hu⟩ := hg ε hε
  exact ⟨w, hw, fun x => (avg_mono hle w x).trans (hu x)⟩

theorem thin_bounded_support (hf : ∀ n, f n ≤ 1) (hm : ∀ n > m, f n = 0) : Thin f := by
  intro ε hε
  obtain ⟨w, hw⟩ := exists_nat_gt (((m : ℝ) + 1) / ε)
  have hw0 : 0 < w := Nat.cast_pos.mp (lt_trans (by positivity) hw)
  refine ⟨w, hw0, ?_⟩
  intro x
  apply (avg_bound hw0 _).mpr
  calc
    _ ≤ ∑ i ∈ range w, if i < m + 1 then (1 : ℝ) else 0 := by
      refine sum_le_sum ?_
      intro i _
      split
      · exact hf _
      · rw [hm _ (by omega)]
    _ = ((range w).filter fun i => i < m + 1).card := sum_boole _ _
    _ ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by
      have hs : ((range w).filter fun i => i < m + 1) ⊆ range (m + 1) := by
        intro i hi
        exact mem_range.mpr (mem_filter.mp hi).2
      simpa using card_le_card hs)
    _ ≤ ε * w := by
      rw [Nat.cast_add, Nat.cast_one, mul_comm]
      exact ((div_lt_iff₀ hε).mp hw).le

/-- Exact convolution identity, proved by splitting off the most significant digit. -/
theorem digit_convolution (hb : 1 < b) (k : ℕ) (f : ℕ → ℝ) (x : ℕ) :
    ∑ i ∈ range (b ^ k), f (x + readAt b 1 i) = (b : ℝ) ^ k * (avg b)^[k] f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hb' : (b : ℝ) ≠ 0 := by positivity
    rw [pow_succ, sum_blocks, iterate_succ_apply', avg, pow_succ, mul_assoc,
      mul_div_cancel₀ _ hb', mul_sum]
    refine sum_congr rfl ?_
    intro a ha
    rw [← ih]
    refine sum_congr rfl ?_
    intro i hi
    rw [read_block hb 1 k (mem_range.mp hi), read_small (mem_range.mp ha), one_pow, one_mul,
      Nat.add_comm (readAt b 1 i) a, Nat.add_assoc]

theorem aligned_digit_avg (hb : 1 < b) (k a : ℕ) (f : ℕ → ℝ) :
    avg (b ^ k) (fun n => f (readAt b 1 n)) (b ^ k * a) =
      (avg b)^[k] f (readAt b 1 a) := by
  have hh : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) := by positivity
  rw [avg, div_eq_iff hh.ne', mul_comm _ (((b ^ k : ℕ) : ℝ)), Nat.cast_pow, ← digit_convolution hb]
  refine sum_congr rfl ?_
  intro i hi
  rw [Nat.add_comm (b ^ k * a), read_block hb 1 k (mem_range.mp hi), one_pow, one_mul,
    Nat.add_comm]

/-- The sum-of-digits map preserves zero upper Banach density under preimages. -/
theorem Thin.digit_preimage (ht : Thin f) (hb : 1 < b) (hf : ∀ n, 0 ≤ f n ∧ f n ≤ 1) :
    Thin (fun n => f (readAt b 1 n)) := by
  intro ε hε
  obtain ⟨k, hk⟩ := smooth_thin hb hf ht (show 0 < ε / 2 by positivity)
  have hw : 0 < b ^ k := by positivity
  refine ⟨b ^ k, hw, ?_⟩
  have ha (a : ℕ) : avg (b ^ k) (fun n => f (readAt b 1 n)) (b ^ k * a) ≤ ε / 2 := by
    rw [aligned_digit_avg hb]
    exact hk _
  intro x
  exact (shift_aligned hw (fun _ => (hf _).1) ha x).trans (by linarith)

theorem Thin.add (ht : Thin f) (hu : Thin g) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) :
    Thin (fun n => f n + g n) := by
  intro ε hε
  obtain ⟨M, hM, hm⟩ := ht.uniform hf (show 0 < ε/2 by positivity)
  obtain ⟨N, _, hn⟩ := hu.uniform hg (show 0 < ε/2 by positivity)
  refine ⟨max M N, hM.trans_le (le_max_left ..), ?_⟩
  intro x
  rw [avg_add]
  linarith [hm _ (le_max_left M N) x, hn _ (le_max_right M N) x]

theorem sum_multiples_le (hf : ∀ n, 0 ≤ f n) {d : ℕ} (hd : 0 < d) (N x : ℕ) :
    ∑ i ∈ range N, f (d * (x + 1 + i)) ≤
      ∑ j ∈ range (d * N), f (d * (x + 1) + j) := by
  let u := fun i : ℕ => d * i
  have hi : Set.InjOn u (↑(range N)) := fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hd he
  have hs : (range N).image u ⊆ range (d * N) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hd)
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun j => f (d * (x + 1) + j))
    hs (fun _ _ _ => hf _)
  rw [sum_image hi] at hh
  simpa only [u, Nat.mul_add d (x + 1)] using hh

/-- Restricting to a fixed positive arithmetic step preserves uniform sparsity. -/
theorem Thin.on_multiples (ht : Thin f) (hf : ∀ n, 0 ≤ f n) {d : ℕ} (hd : 0 < d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : ℕ, 0 < W ∧ ∀ N ≥ W, ∀ x, (∑ i ∈ range N, f (d * (x + 1 + i))) ≤ ε * N := by
  obtain ⟨W, hW, hw⟩ := ht.uniform hf (show 0 < ε / d by positivity)
  refine ⟨W, hW, ?_⟩
  intro N hN x
  have hm := hN.trans (Nat.le_mul_of_pos_left N hd)
  have hu := (avg_bound (hW.trans_le hm) _).mp (hw (d * N) hm (d * (x + 1)))
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)] at hu
  exact (sum_multiples_le hf hd N x).trans hu

end

end Mimic.Smoothing
