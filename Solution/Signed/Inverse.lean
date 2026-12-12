import Solution.Signed.Distribution
import Solution.Support

/-!
# Inverses at negative arguments and the unrestricted classification

Encode a nonnegative integer using pairs of digits for -s. If t = r + sw
and w+c = su, then t = r - sc + s²u. For s = 1 use even positions.
For s < b the digit pair (s,1) with value zero may be inserted arbitrarily
far to the left, giving infinitely many distinct inverse images.
-/

namespace Mimic.Signed

open Function Finset

variable {b d s t h n : ℕ}

/-- The second digit of a pair, chosen to remove a negative sign. -/
def borrow (s w : ℕ) := if w % s = 0 then 0 else s - w % s

def carry (s w : ℕ) := if w % s = 0 then w / s else w / s + 1

theorem pair_spec (hs : 0 < s) (w : ℕ) :
    borrow s w < s ∧ s * carry s w = w + borrow s w ∧ carry s w ≤ w := by
  have hw := Nat.mod_add_div w s
  have hc := Nat.le_mul_of_pos_left w hs
  have hpair : borrow s w < s ∧ s * carry s w = w + borrow s w := by
    by_cases hr : w % s = 0
    · simp only [borrow, carry, if_pos hr]
      omega
    · simp only [borrow, carry, if_neg hr, Nat.mul_succ]
      have := Nat.mod_lt w hs
      omega
  refine ⟨hpair.1, hpair.2, ?_⟩
  by_contra! hn
  have hle := Nat.mul_le_mul_left s (show w + 1 ≤ carry s w from hn)
  rw [Nat.mul_succ] at hle
  omega

theorem carry_lt (hs : 1 < s) (ht : 0 < t) : carry s (t / s) < t :=
  (pair_spec (by omega : 0 < s) _).2.2.trans_lt (Nat.div_lt_self ht hs)

/-- A section of evaluation at -s when 2 ≤ s ≤ b. -/
def encode (b s t : ℕ) : ℕ :=
  if _hc : 1 < s ∧ 0 < t then
    t % s + b * (borrow s (t / s) + b * encode b s (carry s (t / s)))
  else 0
termination_by t
decreasing_by exact carry_lt _hc.1 _hc.2

theorem read_encode (hs : 1 < s) (hsb : s ≤ b) (t : ℕ) :
    readZ b (-(s : ℤ)) (encode b s t) = t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : 0 < t
    · have hb : 1 < b := by omega
      have hs0 : 0 < s := by omega
      obtain ⟨hc, he, _⟩ := pair_spec hs0 (t / s)
      rw [encode, dif_pos ⟨hs, ht⟩, read_add_mul hb _ ((Nat.mod_lt t hs0).trans_le hsb),
        read_add_mul hb _ (hc.trans_le hsb), ih _ (carry_lt hs ht)]
      have h₁ : (s : ℤ) * ↑(carry s (t / s)) = ↑(t / s) + (borrow s (t / s) : ℤ) :=
        by exact_mod_cast he
      have h₂ : (↑(t % s) : ℤ) + (s : ℤ) * ↑(t / s) = ↑t :=
        by exact_mod_cast Nat.mod_add_div t s
      rw [neg_mul (s : ℤ) (↑(carry s (t / s)) : ℤ), h₁]
      linarith
    · have : t = 0 := by omega
      subst t
      rw [encode, dif_neg (by omega)]
      simp

/-- Encode t by putting a 1 at t consecutive even positions. -/
def evenOnes (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => 1 + b * (0 + b * evenOnes b t)

theorem read_evenOnes (hb : 1 < b) (t : ℕ) : readZ b (-1) (evenOnes b t) = t := by
  induction t with
  | zero => simp [evenOnes]
  | succ t ih =>
    rw [evenOnes, read_add_mul hb _ hb, read_add_mul hb _ (by omega), ih]
    push_cast
    ring

theorem onto (hb : 1 < b) (hs : 0 < s) (hsb : s ≤ b) (t : ℕ) :
    ∃ x, readZ b (-(s : ℤ)) x = t := by
  by_cases he : s = 1
  · subst s
    exact ⟨evenOnes b t, by simpa using read_evenOnes hb t⟩
  · exact ⟨encode b s t, read_encode (by omega) hsb t⟩

theorem unbounded_parents (hb : 1 < b) (hs : 0 < s) (hsb : s < b) (t K : ℕ) :
    ∃ x > K, step b (b + s) x = t := by
  obtain ⟨y, hy⟩ := onto hb hs hsb.le t
  let k := K + y + 1
  have hk : K + y < b ^ k :=
    lt_trans (by omega : K + y < k)
      ((Nat.lt_two_pow_self (n := k)).trans_le (Nat.pow_le_pow_left hb _))
  have hz : readZ b (-(s : ℤ)) (s + b * 1) = 0 := by
    rw [read_add_mul hb _ hsb, read_small _ hb]
    simp
  refine ⟨y + b ^ k * (s + b * 1), ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right (b ^ k) (by omega : 0 < s + b * 1)
    omega
  · rw [step, neg_base, read_block hb _ k (by omega : y < b ^ k), hy, hz]
    simp

theorem infinite_layer (hb : 1 < b) (hbd : b < d) (hd : d < 2 * b) (h : ℕ) :
    {n | First b d (h + 1) n}.Infinite := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hbd.le
  have he (k : ℕ) : ∃ y, First b (b+s) k y := by
    induction k with
    | zero => exact ⟨_, first_zero.mpr rfl⟩
    | succ k ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨x, hx, hx'⟩ := unbounded_parents hb (by omega : 0 < s) (by omega) y (b+s)
      exact ⟨x, first_succ.mpr ⟨hx.ne', hx'.symm ▸ hy⟩⟩
  obtain ⟨y, hy⟩ := he h
  apply Set.infinite_of_forall_exists_gt
  intro K
  obtain ⟨x, hx, hx'⟩ := unbounded_parents hb (by omega : 0 < s) (by omega) y (K+b+s)
  exact ⟨x, first_succ.mpr ⟨by omega, hx'.symm ▸ hy⟩, by omega⟩

/-- The only candidate at height h on the boundary d=2b. -/
def boundary (b h : ℕ) : ℕ := (encode b b)^[h] (2 * b)

theorem boundary_hit (hb : 1 < b) (h : ℕ) : (step b (2*b))^[h] (boundary b h) = 2*b := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have he : boundary b (h + 1) = encode b b (boundary b h) := iterate_succ_apply' _ _ _
    have hr (t : ℕ) : step b (2*b) (encode b b t) = t := by
      rw [step, show (b : ℤ) - ↑(2 * b) = -(b : ℤ) by omega, read_encode hb le_rfl,
        Int.toNat_natCast]
    rw [iterate_succ_apply, he, hr, ih]

theorem boundary_iff (hb : 2 < b) (h n : ℕ) :
    First b (2*b) h n ↔ n = boundary b h := by
  have hb' : 1 < b := by omega
  rw [first_of_zero_after (by omega) (zero_after_target hb' (by omega) le_rfl (by omega))]
  exact ⟨fun hh => unique_boundary hb' hh (boundary_hit hb' h),
    fun hn => hn.symm ▸ boundary_hit hb' h⟩

/-- Explicit classification of boundedness, phrased without a case-dependent
choice of what it means to iterate outside the positive domain. -/
def Bounded (b d : ℕ) : Prop :=
  ∃ H : ℕ, ∀ n h : ℕ, 0 < n → d ∣ n → First b d h n → h ≤ H

theorem bounded_iff (hb : 1 < b) (hd : 0 < d) :
    Bounded b d ↔ d < b - d ∨ d = b ∨ 2*b < d ∨ (b = 2 ∧ d = 4) := by
  constructor
  · rintro ⟨H, hH⟩
    by_contra! hn
    have hh : ∃ n, First b d (H + 1) n := by
      rcases lt_trichotomy d b with hlt | he | hgt
      · obtain ⟨n, _, _, hf⟩ := Mimic.unbounded hlt (by omega) H
        exact ⟨n, (first_agrees hlt.le).mpr hf⟩
      · omega
      · rcases lt_or_eq_of_le (show d ≤ 2*b by omega) with hlt | he
        · exact (infinite_layer hb hgt hlt H).nonempty
        · subst d
          exact ⟨_, (boundary_iff (by omega : 2 < b) _ _).mpr rfl⟩
    obtain ⟨n, hf⟩ := hh
    have hv := hit_valid hd hf.1
    exact (Nat.lt_succ_self H).not_ge (hH n _ hv.1 hv.2 hf)
  · intro hi
    refine ⟨0, ?_⟩
    intro n h _ _ hf
    rcases hi with hs | he | hl | ⟨rfl, rfl⟩
    · exact ((Mimic.isolated_small hb hs).mp ((first_agrees (by omega)).mp hf)).2.le
    · subst d
      exact ((Mimic.isolated_equal hb).mp ((first_agrees le_rfl).mp hf)).2.le
    · exact ((isolated_large hb hl).mp hf).2.le
    · exact (isolated_binary.mp hf).2.le

end Mimic.Signed
