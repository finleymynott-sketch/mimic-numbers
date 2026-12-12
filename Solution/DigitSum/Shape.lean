import Solution.DigitSum.Rows

/-!
# The shape of the digit-sum coefficients

Each row is log-concave. We give the elementary moving-sum proof, then
derive the central maximum and the exact binomial formula at the edge.
-/

namespace Mimic.DigitSum
open Finset

variable {d L k t : ℕ} {x y u v : ℤ}

/-- Comparison of two entries whose indices differ by one. -/
def Slope (f : ℤ → ℕ) : Prop :=
  ∀ x y : ℤ, x ≤ y → f x * f (y+1) ≤ f (x+1) * f y

theorem spread (hd : 0 < d) (hs : Slope (ways d L)) (hxy : x ≤ y) (k : ℕ) :
    ways d L x * ways d L (y+k) ≤ ways d L (x+k) * ways d L y := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.cast_add, Nat.cast_one, ← add_assoc]
    by_cases hp : 0 < ways d L x * ways d L (y+k+1)
    · have h1 := (ways_pos hd).mp (Nat.pos_of_mul_pos_right hp)
      have h2 := (ways_pos hd).mp (Nat.pos_of_mul_pos_left hp)
      have h3 := (ways_pos hd (x := y+k) (L := L)).mpr (by omega)
      have h4 := hs (x+k) (y+k) (by omega)
      apply (Nat.mul_le_mul_right_iff h3).mp
      calc
        _ = (ways d L x * ways d L (y+k)) * ways d L (y+k+1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ih
        _ = (ways d L (x+k) * ways d L (y+k+1)) * ways d L y := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h4
        _ = _ := by ring
    · exact (Nat.eq_zero_of_not_pos hp).le.trans (Nat.zero_le _)

theorem slope_step (hd : 0 < d) (hs : Slope (ways d L)) : Slope (ways d (L+1)) := by
  intro x y hxy
  have left :
      ways d (L+1) x * ways d L (y+1) ≤ ways d L (x+1) * ways d (L+1) y := by
    rw [ways_succ hd, ways_succ hd, sum_mul, mul_sum]
    apply sum_le_sum
    intro i _
    simpa only [show y-i+(↑(i+1 : ℕ) : ℤ) = y+1 by omega,
      show x-i+(↑(i+1 : ℕ) : ℤ) = x+1 by omega] using
      spread hd hs (x := x-i) (y := y-i) (by omega) (i+1)
  have right :
      ways d L (x-d) * ways d (L+1) y ≤ ways d (L+1) x * ways d L (y-d) := by
    rw [ways_succ hd, ways_succ hd, mul_sum, sum_mul]
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    simpa only [show y-d+(↑(d-i : ℕ) : ℤ) = y-i by omega,
      show x-d+(↑(d-i : ℕ) : ℤ) = x-i by omega] using
      spread hd hs (x := x-d) (y := y-d) (by omega) (d-i)
  have hx := congrArg (· * ways d (L+1) y) (difference hd L x)
  have hy := congrArg (ways d (L+1) x * ·) (difference hd L y)
  simp only [add_mul, mul_add] at hx hy
  omega

theorem shape (hd : 0 < d) (L : ℕ) : Slope (ways d L) := by
  induction L with
  | zero =>
    intro x y hxy
    simp only [ways_start]
    split_ifs <;> omega
  | succ L ih => exact slope_step hd ih

theorem inward (hd : 0 < d) (hxu : x ≤ u) (huy : u ≤ y)
    (he : x+y = u+v) : ways d L x * ways d L y ≤ ways d L u * ways d L v := by
  have hi := spread hd (shape hd L) (x := x) (y := v) (by omega) (u-x).toNat
  rwa [show v + ↑(u-x).toNat = y by omega, show x + ↑(u-x).toNat = u by omega] at hi

theorem central (hd : 0 < d) (hxy : x ≤ y) (hy : y ≤ ↑(L*d)-x) :
    ways d L x ≤ ways d L y := by
  have hi := inward (L := L) hd hxy hy
    (v := ↑(L*d)-y) (by omega)
  rw [symmetry hd, symmetry hd] at hi
  by_contra! h
  exact (not_le_of_gt (Nat.mul_self_lt_mul_self h)) hi

theorem to_edge (hd : 0 < d) (h : x ≤ y) (hy : 2*y ≤ ↑(L*d)) :
    ways d L x ≤ ways d L y :=
  central hd h (by omega)

theorem maximum (hd : 0 < d) (m : ℕ) (x : ℤ) :
    ways d (2*m) x ≤ ways d (2*m) (↑(m*d)) := by
  have he : ((2*m*d : ℕ) : ℤ) = 2*(↑(m*d : ℕ)) := by push_cast; ring
  by_cases hl : x ≤ ↑(m*d)
  · exact central hd hl (by omega)
  · rw [← symmetry hd (2*m) x]
    exact central hd (by omega) (by omega)

theorem central_lower (hd : 0 < d) (m : ℕ) :
    (d+1)^(2*m) ≤ (2*m*d+1) * ways d (2*m) (↑(m*d)) := by
  nth_rw 1 [← total hd (2*m)]
  exact (sum_le_sum (s := range (2*m*d+1))
    (fun i _ => maximum hd m i)).trans (by simp)

theorem ways_one_zero (hd : 0 < d) (L : ℕ) : ways d L 0 = 1 := by
  induction L with
  | zero => simp [ways_start]
  | succ L ih =>
    have h := difference hd L (-1)
    rw [ways_zero hd (Or.inl (by decide : (-1:ℤ) < 0)),
        ways_zero hd (Or.inl (by omega : (-1:ℤ)-d < 0)),
        show (-1:ℤ)+1 = 0 by decide, ih] at h
    omega

theorem ways_binomial (hd : 0 < d) (L t : ℕ) (ht : t ≤ d) :
    ways d (L+1) t = (L+t).choose t := by
  induction L generalizing t with
  | zero =>
    rw [ways_succ hd]
    simp only [ways_start, sub_eq_zero, Nat.cast_inj, zero_add, Nat.choose_self]
    rw [sum_ite_eq, if_pos (mem_range.mpr (by omega))]
  | succ L ih =>
    induction t with
    | zero => simp [ways_one_zero hd]
    | succ t iht =>
      have he := difference hd (L+1) t
      rw [ways_zero hd (Or.inl (by omega : (t : ℤ)-d < 0)), add_zero,
        iht (by omega), ← Nat.cast_succ, ih (t+1) ht] at he
      rw [he, show L.succ+t.succ = (L.succ+t).succ by omega, Nat.choose_succ_succ,
        show L.succ+t = L+(t+1) by omega]

end Mimic.DigitSum
