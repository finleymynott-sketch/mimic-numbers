import Solution.DigitSum.Frequencies

/-!
# The special behavior of height two

Among numbers with digit sum d, there are multiplicative gaps from d*b^k
to b^(k+1) and no larger gaps at leading order. The worst location for
the center of a digit-sum row is halfway between these two endpoints.
-/

namespace Mimic.DigitSum

variable {d n m k L : ℕ}

theorem at_zeroes (hd : 0 < d) (k n : ℕ) :
    readAt (d+1) 1 ((d+1)^k * n) = readAt (d+1) 1 n := by
  simpa using low hd (L := k) (n := 0) (by positivity) n

theorem add_one (hd : 0 < d) (n : ℕ) :
    readAt (d+1) 1 (n+1) ≤ readAt (d+1) 1 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : n % (d+1) < d
    · rw [show n+1 = (n%(d+1)+1) + (d+1)*(n/(d+1)) by
        have := Nat.mod_add_div n (d+1); omega]
      rw [read_add_mul (by omega) _ (by omega), read_split (by omega) 1 n]
      omega
    · have hn : n%(d+1) = d := by have := Nat.mod_lt n (show 0 < d+1 by omega); omega
      have hp : 0 < n := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hn; omega
      have hu := ih (n/(d+1)) (Nat.div_lt_self hp (by omega))
      have he : n+1 = (d+1)^1*(n/(d+1)+1) := by
        rw [pow_one, Nat.mul_succ]
        have := Nat.mod_add_div n (d+1)
        omega
      rw [he, at_zeroes hd, read_split (by omega) 1 n]
      omega

/-- From a number whose digit sum reaches d, move strictly to the right
without overshooting the factor (d+1)/d. -/
theorem round_up (hd : 0 < d) (n : ℕ) (hn : d ≤ readAt (d+1) 1 n) :
    ∃ y : ℕ, n < y ∧ d*y ≤ (d+1)*n ∧ readAt (d+1) 1 y ≤ d := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let x := n/(d+1)
    let r := n%(d+1)
    have he : r + (d+1)*x = n := Nat.mod_add_div ..
    have hr : r < d+1 := Nat.mod_lt n (by omega)
    have hp : 0 < n := hd.trans_le (hn.trans (read_le (by omega) n))
    have hx : x < n := Nat.div_lt_self hp (by omega)
    have hs : d ≤ r + readAt (d+1) 1 x := by
      rwa [read_split (by omega) 1, one_mul] at hn
    have lift (u : ℕ) (hu : x < u) (hv : d*u ≤ n) (hw : readAt (d+1) 1 u ≤ d) :
        ∃ y : ℕ, n < y ∧ d*y ≤ (d+1)*n ∧ readAt (d+1) 1 y ≤ d := by
      refine ⟨(d+1)^1 * u, ?_, ?_, by rw [at_zeroes hd]; exact hw⟩
      · have hf := Nat.mul_le_mul_left (d+1) (show x+1 ≤ u from hu)
        rw [Nat.mul_succ] at hf
        rw [pow_one]
        omega
      · rw [pow_one, mul_left_comm]
        exact Nat.mul_le_mul_left _ hv
    by_cases h : d ≤ readAt (d+1) 1 x
    · obtain ⟨u, hu, hv, hw⟩ := ih x hx h
      exact lift u hu (by omega) hw
    · have hu := read_le (show 1 ≤ d+1 by omega) x
      refine lift (x+1) (by omega) ?_ ((add_one hd x).trans (by omega))
      rw [Nat.mul_succ]
      rw [Nat.succ_mul] at he
      omega

theorem fill (hd : 0 < d) (hn : readAt (d+1) 1 n ≤ d) :
    ∃ t : ℕ, n ≤ t ∧ t ≤ n+d ∧ readAt (d+1) 1 t = d := by
  let x := n/(d+1)
  let r := n%(d+1)
  have he : r + (d+1)*x = n := Nat.mod_add_div ..
  have hs : r + readAt (d+1) 1 x ≤ d := by
    rwa [read_split (by omega), one_mul] at hn
  let a := d - readAt (d+1) 1 x
  refine ⟨a+(d+1)*x, by unfold a; omega, by unfold a; omega, ?_⟩
  rw [read_add_mul (by omega) _ (show a < d+1 by unfold a; omega), one_mul]
  unfold a
  omega

theorem bridge (hd : 0 < d) (hn : d < n) :
    ∃ t : ℕ, n ≤ t ∧ d*t ≤ (d+1)*n+d*d ∧ First (d+1) d 1 t := by
  obtain ⟨y, hy, hz, hs⟩ : ∃ y : ℕ, n ≤ y ∧ d*y ≤ (d+1)*n ∧ readAt (d+1) 1 y ≤ d := by
    by_cases h : d ≤ readAt (d+1) 1 n
    · obtain ⟨y, hy, hz, hs⟩ := round_up hd n h
      exact ⟨y, hy.le, hz, hs⟩
    · exact ⟨n, le_rfl, Nat.mul_le_mul_right _ (by omega), by omega⟩
  obtain ⟨t, ht, ht', hf⟩ := fill hd hs
  refine ⟨t, hy.trans ht, ?_, ?_⟩
  · have hw := Nat.mul_le_mul_left d ht'
    rw [mul_add] at hw
    omega
  · rw [first_succ_iff, first_zero_iff, step_eq]
    exact ⟨by omega, hf⟩

theorem gap (hd : 0 < d) (k : ℕ) (ht : First (d+1) d 1 n) :
    n ≤ d*(d+1)^k ∨ (d+1)^(k+1) ≤ n := by
  by_contra! h
  obtain ⟨r, he⟩ := Nat.exists_eq_add_of_lt h.1
  have hl := h.2
  rw [pow_succ', Nat.succ_mul, he] at hl
  have hs : readAt (d+1) 1 n = d := by
    simpa [step_eq] using (first_succ_iff.mp ht).2
  have ht' : n = (r+1) + (d+1)^k*d := by rw [he]; ring
  rw [ht', low hd (show r+1 < (d+1)^k by omega), read_small (show d < d+1 by omega)] at hs
  have := read_pos (b := d+1) (by omega) (by decide : 0 < 1) (show 0 < r+1 by omega)
  omega

/-- T = 2b-1 digits and central-edge digit sum a = (b-1)^2. -/
def width (d : ℕ) := 2*d+1
def target (d : ℕ) := d*d
def edge (d m : ℕ) := ways d (width d*m) (↑(target d*m))

theorem width_mul (d m : ℕ) :
    width d*m*d = target d*m + (d+1)*d*m := by unfold width target; ring

theorem edge_pos (hd : 0 < d) (m : ℕ) : 0 < edge d m := by
  apply (ways_pos hd).mpr
  rw [width_mul]
  omega

theorem lower_two (hd : 0 < d) (hm : 2 ≤ m) :
    edge d m ≤ full d 2 (width d*m+1) := by
  have hw : d < target d*m := by
    unfold target
    rw [mul_assoc]
    exact lt_mul_of_one_lt_right hd (lt_of_lt_of_le (by omega : 1 < m)
      (Nat.le_mul_of_pos_left m hd))
  obtain ⟨t, hlo, hhi, hf⟩ := bridge hd hw
  refine (ways_mono (Nat.le_succ (width d*m)) _ _).trans
    ((central hd (y := t) (by omega) ?_).trans (full_lower hd (by decide : 0 < 1) hf _))
  have ht : t ≤ (d+1)*d*m+d := by
    apply (Nat.mul_le_mul_left_iff hd).mp
    exact hhi.trans_eq (by unfold target; ring)
  rw [Nat.succ_mul, width_mul]
  omega

theorem upper_two (hd : 0 < d) (he : (d+1)^k = d*m+1) :
    full d 2 (width d*m) ≤ (width d*m*d+1)*edge d (m+1) := by
  apply full_upper hd (by decide : 0 < 1)
  intro t _ ht
  have ht' := gap hd k ht
  rw [pow_succ', he, Nat.mul_succ, Nat.mul_succ] at ht'
  have hn : width d*m ≤ width d*(m+1) := Nat.mul_le_mul_left _ (by omega)
  have hw : 2*(↑(target d*(m+1)) : ℤ) ≤ ↑(width d*(m+1)*d) := by
    have : 2*(target d*(m+1)) ≤ width d*(m+1)*d := by
      unfold width target
      nlinarith [Nat.zero_le (d*(m+1))]
    exact_mod_cast this
  have hl (x : ℤ) (hx : x ≤ ↑(target d*(m+1))) : ways d (width d*m) x ≤ edge d (m+1) :=
    (ways_mono hn d x).trans (to_edge hd hx hw)
  have hdd := Nat.le_mul_of_pos_right d hd
  rcases ht' with h₁ | h₂
  · apply hl
    unfold target
    rw [Nat.mul_succ, mul_assoc]
    omega
  · rw [← symmetry hd]
    apply hl
    rw [width_mul, Nat.mul_succ (target d), mul_assoc (d+1)]
    omega

end Mimic.DigitSum
