import Solution.Porosity
import Solution.LogScale
import Solution.Signed.Inverse

/-!
# Negative digit evaluation preserves gaps

At -s, 2 ≤ s ≤ b, every block of 2b^L inputs covers an interval of s^L
consecutive output values. Within an aligned block of b^k inputs the
oscillation is at most 2b s^k. We combine these estimates to lift missing
intervals through the digit map.
-/

namespace Mimic.Signed

variable {b s n k : ℕ} {P : ℤ → Prop}

/-- The digits 0,...,s-1 alone cover a consecutive interval of length s^L.
Its left endpoint need not be zero. -/
theorem read_interval (hb : 1 < b) (hs : 0 < s) (hsb : s ≤ b) (L : ℕ) :
    ∃ u : ℤ, ∀ z : ℤ, u ≤ z → z < u + ↑(s ^ L) →
      ∃ n < b ^ L, readZ b (-(s : ℤ)) n = z := by
  induction L with
  | zero =>
    refine ⟨0, ?_⟩
    intro z hz hz'
    rw [pow_zero] at hz'
    exact ⟨0, by simp, by rw [read_zero]; omega⟩
  | succ L ih =>
    obtain ⟨v, hv⟩ := ih
    let top := v + ↑(s ^ L) - 1
    let u := -(s : ℤ) * top
    refine ⟨u, ?_⟩
    intro z hz hz'
    let t := (z-u).toNat
    have he : (t : ℤ) = z-u := Int.toNat_of_nonneg (by omega)
    have ht : t < s ^ (L + 1) := by omega
    have hl : t / s < s ^ L := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [← pow_succ])
    have hu : t % s < b := (Nat.mod_lt t hs).trans_le hsb
    have ht0 : 0 ≤ (↑(t / s) : ℤ) := by positivity
    obtain ⟨x, hx, hread⟩ := hv (top - ↑(t / s)) (by unfold top; omega) (by unfold top; omega)
    refine ⟨t % s + b*x, ?_, ?_⟩
    · have hw := Nat.mul_le_mul_left b (show x+1 ≤ b ^ L from hx)
      rw [Nat.mul_succ] at hw
      rw [pow_succ']
      omega
    · rw [read_add_mul hb _ hu, hread]
      have hm : (↑(t % s) : ℤ) + (s : ℤ) * ↑(t / s) = ↑t := by
        exact_mod_cast Nat.mod_add_div t s
      unfold u at he
      linarith

/-- A shifted interval of twice the length contains an aligned block. -/
theorem read_interval_shifted (hb : 1 < b) (hs : 0 < s) (hsb : s ≤ b) (L X : ℕ) :
    ∃ u : ℤ, ∀ z : ℤ, u ≤ z → z < u + ↑(s ^ L) →
      ∃ n : ℕ, X ≤ n ∧ n < X + 2*b ^ L ∧ readZ b (-(s : ℤ)) n = z := by
  obtain ⟨v, hv⟩ := read_interval hb hs hsb L
  let a := X / b^L + 1
  let c := (-(s : ℤ)) ^ L * readZ b (-(s : ℤ)) a
  have ha : X ≤ b^L * a ∧ b^L * a ≤ X + b^L := by
    have := Nat.mul_div_le X (b^L)
    have := Nat.div_add_mod X (b^L)
    have := Nat.mod_lt X (by positivity : 0 < b^L)
    unfold a
    rw [Nat.mul_succ]
    omega
  refine ⟨v+c, ?_⟩
  intro z hz he
  obtain ⟨x, hx, hr⟩ := hv (z-c) (by omega) (by omega)
  refine ⟨x + b^L * a, by omega, by omega, ?_⟩
  rw [read_block hb _ L hx, hr]
  exact sub_add_cancel _ _

theorem abs_read_neg (b s n : ℕ) :
    |readZ b (-(s : ℤ)) n| ≤ (Mimic.readAt b s n : ℤ) := by
  rw [← read_nat]
  simp only [readZ, Nat.ofDigits_eq_foldr]
  induction b.digits n with
  | nil => simp
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons]
    apply (abs_add_le ..).trans
    rw [Int.abs_natCast, abs_mul, abs_neg, Int.abs_natCast]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ih (by positivity))

theorem read_oscillation (hb : 1 < b) (hs : 1 < s) {x y : ℕ}
    (hx : x < b ^ k) (hy : y < b ^ k) (a : ℕ) :
    |readZ b (-(s : ℤ)) (x + b^k*a) - readZ b (-(s : ℤ)) (y + b^k*a)| ≤
      ↑(2 * (b * s^k)) := by
  have hm (r : ℕ) (hr : r < b ^ k) : |readZ b (-(s : ℤ)) r| ≤ ↑(b * s^k) := by
    apply (abs_read_neg ..).trans
    exact_mod_cast ((Nat.le_add_right _ b).trans (read_pow_upper hb hs k hr))
  rw [read_block hb _ k hx, read_block hb _ k hy, add_sub_add_right_eq_sub]
  have hx' := abs_le.mp (hm x hx)
  have hy' := abs_le.mp (hm y hy)
  rw [abs_le]
  omega

/-- There is a bounded loss of scale in constructing a hole for a preimage.
The loss T is independent of both the position and the scale k. -/
theorem preimage_gap (hb : 1 < b) (hs : 1 < s) (hsb : s ≤ b) (hP : Gaps P) :
    ∃ T : ℕ, ∀ k X : ℕ, ∃ a : ℕ, X ≤ a ∧ a < X + b^k + 2*b^(k+T) ∧
      ∀ x : ℕ, a ≤ x → x < a + b^k → ¬ P (readZ b (-(s : ℤ)) x) := by
  obtain ⟨K, _, hg⟩ := hP
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (K*(4*b+1)) hs
  refine ⟨T, ?_⟩
  intro k X
  let w := (4*b+1) * s^k
  have hw : 0 < w := by unfold w; positivity
  have hsize : K*w ≤ s^(k+T) := by
    unfold w
    rw [← mul_assoc, add_comm k T, pow_add]
    exact Nat.mul_le_mul_right _ hT.le
  have hmargin : 4*(b*s^k) < w := by
    unfold w
    rw [add_mul, one_mul, mul_assoc]
    exact Nat.lt_add_of_pos_right (by positivity)
  obtain ⟨u, hu⟩ := read_interval_shifted hb (by omega : 0 < s) hsb (k+T) (X+b^k)
  obtain ⟨v, hv, hv', hn⟩ := hg u w hw
  obtain ⟨n, hnl, hnu, he⟩ := hu (v + ↑(2 * (b*s^k))) (by omega) (by omega)
  let a := b^k * (n / b^k)
  have hk : 0 < b^k := by positivity
  have ha : n % b^k + a = n := Nat.mod_add_div ..
  have hm := Nat.mod_lt n hk
  refine ⟨a, by omega, (Nat.mul_div_le n (b^k)).trans_lt hnu, ?_⟩
  intro x hx hx'
  have ho := read_oscillation hb hs (show x - a < b^k by omega) hm (n / b^k)
  change |readZ b (-(s : ℤ)) (x-a+a) - readZ b (-(s : ℤ)) (n%b^k+a)| ≤ _ at ho
  rw [Nat.sub_add_cancel hx, ha, he, abs_le] at ho
  exact hn _ (by omega) (by omega)

/-- Pull holes back through negative digit evaluation. Values left of
zero in the input domain are declared absent. -/
theorem gaps_preimage (hb : 1 < b) (hs : 1 < s) (hsb : s ≤ b) (hP : Gaps P) :
    Gaps (fun z => 0 ≤ z ∧ P (readZ b (-(s : ℤ)) z.toNat)) := by
  obtain ⟨T, ht⟩ := preimage_gap hb hs hsb hP
  refine ⟨2 + b + 2*(b*b^T), by omega, ?_⟩
  intro z w hw
  by_cases hz : z + w ≤ 0
  · have hp := Nat.le_mul_of_pos_left w (by omega : 0 < 2 + b + 2*(b*b^T))
    exact ⟨z, le_rfl, by omega, fun _ _ hx he => by omega⟩
  let k := Nat.log b w + 1
  have hlow : w ≤ b^k := (Nat.lt_pow_succ_log_self hb _).le
  have hhigh : b^k ≤ b*w := by
    unfold k
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self b hw.ne')
  have hscale : b^(k+T) ≤ b*b^T*w := by
    rw [pow_add, mul_comm (b^k), mul_comm b (b^T), mul_assoc]
    exact Nat.mul_le_mul_left (b^T) hhigh
  obtain ⟨a, ha, ha', hn⟩ := ht k z.toNat
  refine ⟨a, by omega, ?_, ?_⟩
  · rw [add_mul, add_mul, mul_assoc 2 (b*b^T)]
    omega
  · intro x hl hu he
    exact hn x.toNat (by omega) (by omega) he.2

/-- All bounded height ranges have uniformly large holes even when each
positive height occurs infinitely often. -/
theorem gaps_first (hb : 1 < b) (hs : 1 < s) (hsb : s ≤ b) (h : ℕ) :
    Gaps (fun z => First b (b+s) h z.toNat) := by
  induction h with
  | zero =>
    apply (gaps_singleton (↑(b+s))).mono
    intro z hz
    rw [first_zero] at hz
    omega
  | succ h ih =>
    apply (gaps_preimage hb hs hsb ih).mono
    intro z hz
    have hv := (hit_valid (by omega) hz.1).1
    refine ⟨by omega, ?_⟩
    have hh := (first_succ.mp hz).2
    rw [step, neg_base] at hh
    exact hh

end Mimic.Signed
