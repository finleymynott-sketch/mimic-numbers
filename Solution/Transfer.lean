import Solution.Signed.Inverse

/-!
# A one-dimensional digit algorithm

The multivariate coefficient formula is useful symbolically. This module
gives a different evaluation method. It reads the digits of X once and
keeps a single table for inputs strictly below the prefix read so far.
The table is indexed by the *output* of one evaluation, not by the inputs.
Negative evaluation arguments work as well.

Theorem `fast_count` shows how to compute the histogram using only that
table and heights at its (usually much smaller) positive indices.
-/

namespace Mimic.Transfer

open Finset Signed

variable {b d a X : ℕ} {z : ℤ}

structure Table where
  cap : ℕ
  edge : ℤ
  coeff : ℤ → ℕ

def band (r : Table) := (range (2*r.cap+1)).image fun i : ℕ => (i : ℤ) - r.cap

theorem mem_band {v : ℤ} {r : Table} : v ∈ band r ↔ -(r.cap : ℤ) ≤ v ∧ v ≤ r.cap := by
  rw [band, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have := mem_range.mp hi
    omega
  · intro hv
    exact ⟨(v + r.cap).toNat, mem_range.mpr (by omega), by omega⟩

def initial : Table := ⟨0, 0, fun _ => 0⟩

/-- Every occurrence of u generates one full interval of b exponents. -/
def spread (b : ℕ) (z : ℤ) (r : Table) (v : ℤ) : ℕ :=
  ∑ u ∈ band r, if z*u ≤ v ∧ v < z*u + b then r.coeff u else 0

/-- Append the digit a. The final term is a *partial* interval, from the
one prefix that was still equal to the cutoff. -/
def push (b : ℕ) (z : ℤ) (a : ℕ) (r : Table) : Table :=
  ⟨b - 1 + z.natAbs * r.cap, (a : ℤ) + z * r.edge,
    fun v => spread b z r v + if z*r.edge ≤ v ∧ v < z*r.edge + a then 1 else 0⟩

def build (b : ℕ) (z : ℤ) (X : ℕ) : Table :=
  (b.digits X).foldr (push b z) initial

def inclusive (r : Table) (t : ℤ) := r.coeff t + if r.edge = t then 1 else 0

structure Valid (b : ℕ) (z : ℤ) (X : ℕ) (r : Table) : Prop where
  edge : r.edge = readZ b z X
  covers : ∀ n ≤ X, readZ b z n ∈ band r
  coeff : ∀ v, r.coeff v = ∑ n ∈ range X, if readZ b z n = v then 1 else 0

theorem initial_valid (b : ℕ) (z : ℤ) : Valid b z 0 initial := by
  constructor
  · simp [initial]
  · intro n hn
    simp [mem_band, initial, Nat.eq_zero_of_le_zero hn]
  · intro v
    simp [initial]

theorem block_sum (u v : ℤ) (w : ℕ) :
    (∑ i ∈ range w, if (i : ℤ) + u = v then 1 else 0) =
      if u ≤ v ∧ v < u + w then 1 else 0 := by
  by_cases he : u ≤ v ∧ v < u + w
  · rw [if_pos he]
    have heq (i : ℕ) : ((i : ℤ) + u = v) ↔ (v-u).toNat = i := by omega
    simp only [heq]
    rw [sum_ite_eq _ _ (fun _ => 1), if_pos (mem_range.mpr (by omega))]
  · rw [if_neg he]
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    exact if_neg (by omega)

theorem spread_valid (hb : 1 < b) {r : Table} (hr : Valid b z X r) (v : ℤ) :
    spread b z r v =
      ∑ n ∈ range (b * X), if readZ b z n = v then 1 else 0 := by
  rw [spread, sum_blocks]
  simp only [hr.coeff, ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hu := hr.covers n (mem_range.mp hn).le
  calc
    _ = ∑ u ∈ band r, if readZ b z n = u then
          (if z*u ≤ v ∧ v < z*u + b then 1 else 0) else 0 := by
      apply sum_congr rfl
      intro u _
      by_cases he : readZ b z n = u <;> simp [he]
    _ = _ := by
      rw [sum_ite_eq, if_pos hu, ← block_sum]
      apply sum_congr rfl
      intro i hi
      rw [Signed.read_add_mul hb z (mem_range.mp hi)]

theorem push_valid (hb : 1 < b) (ha : a < b) {r : Table} (hr : Valid b z X r) :
    Valid b z (a + b*X) (push b z a r) := by
  constructor
  · simp only [push, hr.edge, Signed.read_add_mul hb z ha]
  · intro n hn
    have hlo : n / b ≤ X := (Nat.div_le_iff_le_mul (by omega)).mpr
      (by rw [mul_comm X b]; omega)
    have hq := mem_band.mp (hr.covers _ hlo)
    have hmod := Nat.mod_lt n (by omega : 0 < b)
    have h₁ : |(↑(n % b) : ℤ)| ≤ ↑(b-1) := by rw [Int.abs_natCast]; omega
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mpr hq) (abs_nonneg z)
    rw [mem_band, ← abs_le, Signed.read_split hb]
    apply (abs_add_le ..).trans
    simp only [push, Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs, abs_mul]
    exact add_le_add h₁ h₂
  · intro v
    simp only [push, hr.edge, spread_valid hb hr]
    rw [add_comm a (b*X), sum_range_add, ← block_sum]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [add_comm (b*X), Signed.read_add_mul hb z ((mem_range.mp hi).trans ha)]

/-- Correctness of the one-pass table for the digits of the actual cutoff. -/
theorem build_valid (hb : 1 < b) (z : ℤ) (X : ℕ) : Valid b z X (build b z X) := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hx : X = 0
    · subst X
      simpa [build] using initial_valid b z
    · have hs := push_valid hb (Nat.mod_lt X (by omega : 0 < b))
        (ih (X/b) (Nat.div_lt_self (by omega) hb))
      rw [Nat.mod_add_div] at hs
      simpa only [build, Nat.digits_def' hb (show 0 < X by omega), List.foldr_cons] using hs

theorem inclusive_eq (hb : 1 < b) (z : ℤ) (X : ℕ) (t : ℤ) :
    inclusive (build b z X) t =
      ∑ n ∈ range (X+1), if readZ b z n = t then 1 else 0 := by
  rw [inclusive, (build_valid hb z X).coeff, (build_valid hb z X).edge, sum_range_succ]

/-- The radius of the working table is a geometric sum in |z|. -/
theorem cap_eq (b : ℕ) (z : ℤ) (X : ℕ) :
    (build b z X).cap = (b-1) * ∑ j ∈ range (b.digits X).length, z.natAbs ^ j := by
  unfold build
  induction b.digits X with
  | nil => simp [initial]
  | cons a l ih =>
    simp only [List.foldr_cons, push, ih, List.length_cons, sum_range_succ', pow_succ',
      ← mul_sum, pow_zero]
    ring

/-- Push an arbitrary test function through the table. -/
theorem transfer (hb : 1 < b) (z : ℤ) (X : ℕ) (f : ℤ → ℕ) :
    ∑ t ∈ band (build b z X), inclusive (build b z X) t * f t =
      ∑ n ∈ range (X+1), f (readZ b z n) := by
  simp only [inclusive_eq hb, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hu := (build_valid hb z X).covers n (Nat.le_of_lt_succ (mem_range.mp hn))
  rw [sum_ite_eq, if_pos hu]

/-- Read off a height bin after the first step. -/
def post (b d h X : ℕ) : ℕ :=
  let r := build b ((b : ℤ)-d) X
  ∑ t ∈ band r, inclusive r t * if Signed.First b d h t.toNat then 1 else 0

/-- The target itself is always at height zero. Remove it from later bins
when its next state would otherwise cause a second count. -/
def correction (b d h X : ℕ) : ℕ :=
  if d ≤ X ∧ Signed.First b d h (Signed.step b d d) then 1 else 0

theorem post_eq (hb : 1 < b) (hd : 0 < d) (h X : ℕ) :
    post b d h X = Signed.count b d (h+1) X + correction b d h X := by
  have he : correction b d h X = ∑ n ∈ range (X+1),
      if n = d then (if Signed.First b d h (Signed.step b d d) then 1 else 0) else 0 := by
    rw [sum_ite_eq' _ d (fun _ => if Signed.First b d h (Signed.step b d d) then 1 else 0)]
    by_cases hx : d ≤ X <;> simp [correction, hx]
  unfold post
  rw [transfer hb _ X (fun t => if Signed.First b d h t.toNat then 1 else 0), he,
    Signed.count, card_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  change (if Signed.First b d h (Signed.step b d n) then 1 else 0) = _
  by_cases hn : n = d
  · simp [hn, Signed.first_succ]
  · by_cases hh : Signed.First b d h (Signed.step b d n)
    · have hf := Signed.first_succ.mpr ⟨hn, hh⟩
      obtain ⟨hp, hm⟩ := Signed.hit_valid hd hf.1
      simp [hn, hh, hf, hp, hm]
    · simp [hn, hh, Signed.first_succ]

def fast (b d : ℕ) : ℕ → ℕ → ℕ
  | 0, X => if d ≤ X then 1 else 0
  | h+1, X => post b d h X - correction b d h X

theorem fast_count (hb : 1 < b) (hd : 0 < d) (h X : ℕ) :
    fast b d h X = Signed.count b d h X := by
  cases h with
  | zero => exact (Signed.count_zero hd b X).symm
  | succ h => rw [fast, post_eq hb hd, Nat.add_sub_cancel]

theorem fast_count_nat (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) (h X : ℕ) :
    fast b d h X = Mimic.count b d h X := by
  rw [fast_count hb hd, Signed.count_agrees hdb]

end Mimic.Transfer
