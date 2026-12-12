import Solution.Example

/-!
# Counting an entire class beyond a billion

The kernel can check total counts even when expanding a range of inputs
would be impractical. We need only the previous height class. At a
target t the five counts of representations of t, t-1, ..., t-4 (negative
targets give zero) can be computed together with one pass over t in base 3.
-/

namespace Mimic
open Finset

/-- All predecessors of a positive-height class form the next class,
and the predecessor sets are pairwise disjoint. -/
theorem population_succ {b d h : ℕ} (hq : 1 < b - d) (hh : 0 < h) :
    population b d (h + 1) = ∑ t ∈ layer b d h, #(parents b (b - d) t) := by
  have hu : layer b d (h + 1) = (layer b d h).biUnion (parents b (b - d)) := by
    ext n
    rw [mem_layer hq, mem_biUnion]
    constructor
    · intro hf
      exact ⟨step b d n, (mem_layer hq).mpr (first_succ_iff.mp hf).2,
        (mem_parents hq (Nat.sub_le b d)).mpr rfl⟩
    · rintro ⟨t, ht, hn⟩
      exact tree_height (by omega) hh ((mem_layer hq).mp ht)
        (k := 1) ((mem_parents hq (Nat.sub_le b d)).mp hn)
  rw [population_eq hq, hu]
  apply card_biUnion
  intro x _ y _ hxy
  apply disjoint_left.mpr
  intro n hn hn'
  exact hxy (((mem_parents hq (Nat.sub_le b d)).mp hn).symm.trans
    ((mem_parents hq (Nat.sub_le b d)).mp hn'))

/-- A finite weighted sum over the multiples up to the previous last
appearance. Only one step's representation counts are needed. -/
theorem population_weighted {b d h : ℕ} (hq : 1 < b - d) (hd : 0 < d)
    (hh : 0 < h) (X : ℕ) (hx : last b d h ≤ X) :
    population b d (h + 1) =
    ∑ i ∈ range (X / d), if First b d h (d*(i+1)) then #(parents b (b-d) (d*(i+1))) else 0 := by
  rw [population_succ hq hh, ← sum_filter]
  symm
  apply sum_bij (fun i _ => d*(i+1))
  · exact fun i hi => (mem_layer hq).mpr (mem_filter.mp hi).2
  · exact fun i _ j _ he => Nat.succ.inj (Nat.mul_left_cancel hd he)
  · intro n hn
    have hf := (mem_layer hq).mp hn
    have he := (le_last_of_hit hq hf.1).trans hx
    obtain ⟨hp, k, rfl⟩ := hit_valid hd (by omega) hf.1
    cases k with
    | zero => simp at hp
    | succ k =>
      rw [mul_comm] at he
      exact ⟨k, mem_filter.mpr ⟨mem_range.mpr ((Nat.le_div_iff_mul_le hd).mpr he), hf⟩, rfl⟩
  · intros; rfl

namespace DecimalSeven

/-- The representations of t-i. Defining the shift by addition avoids
truncating negative targets to zero. -/
def fiber (t i : ℕ) := if i ≤ t then parents 10 3 (t-i) else ∅

theorem mem_fiber {t i n : ℕ} :
    n ∈ fiber t i ↔ i + readAt 10 3 n = t := by
  unfold fiber
  split
  · rw [mem_parents (by decide) (by decide)]
    omega
  · simp only [notMem_empty, false_iff]
    omega

theorem fiber_card (t r i : ℕ) (hr : r < 3) (hi : i < 5) :
    #(fiber (3*t+r) i) = ∑ j ∈ range 5,
      if i ≤ r+3*j ∧ r+3*j < i+10 then #(fiber t j) else 0 := by
  let js := {j ∈ range 5 | i ≤ r+3*j ∧ r+3*j < i+10}
  let piece := fun j => (fiber t j).image (fun n => r+3*j-i + 10*n)
  have bounds : ∀ j ∈ js, i ≤ r+3*j ∧ r+3*j < i+10 :=
    fun _ hj => (mem_filter.mp hj).2
  have he : fiber (3*t+r) i = js.biUnion piece := by
    ext n
    rw [mem_biUnion, mem_fiber]
    constructor
    · intro hn
      rw [read_split (by decide) 3 n] at hn
      let j := t - readAt 10 3 (n/10)
      refine ⟨j, mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩, mem_image.mpr
        ⟨n/10, mem_fiber.mpr ?_, ?_⟩⟩ <;> unfold j <;> omega
    · rintro ⟨j, hj, hn⟩
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      have := bounds j hj
      rw [read_add_mul (by decide) _ (show r+3*j-i < 10 by omega)]
      rw [mem_fiber] at hm
      omega
  have hdis : (↑js : Set ℕ).PairwiseDisjoint piece := by
    intro x hx y hy hxy
    have h₁ := bounds x hx
    have h₂ := bounds y hy
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨m, _, rfl⟩ := mem_image.mp hn
    obtain ⟨m', _, hm'⟩ := mem_image.mp hn'
    omega
  rw [he, card_biUnion hdis, ← sum_filter]
  apply sum_congr rfl
  intro j _
  exact card_image_of_injective _ (fun _ _ h => by omega)
structure Five where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def roll (r : ℕ) (v : Five) : Five :=
  match v with
  | ⟨a,b,c,d,e⟩ =>
    let abc := a+b+c
    let bcd := b+c+d
    if r = 0 then ⟨abc+d,bcd,bcd,bcd+e,c+d+e⟩
    else if r = 1 then ⟨abc,abc+d,bcd,bcd,bcd+e⟩
    else ⟨abc,abc,abc+d,bcd,bcd⟩

def vec : ℕ → ℕ → Five
  | 0, _ => ⟨1,0,0,0,0⟩
  | k+1, t => roll (t%3) (vec k (t/3))

def actual (t : ℕ) : Five :=
  ⟨#(fiber t 0), #(fiber t 1), #(fiber t 2), #(fiber t 3), #(fiber t 4)⟩

theorem actual_roll (t r : ℕ) (hr : r < 3) : actual (3*t+r) = roll r (actual t) := by
  unfold actual
  rw [fiber_card t r 0 hr (by decide), fiber_card t r 1 hr (by decide),
      fiber_card t r 2 hr (by decide), fiber_card t r 3 hr (by decide), fiber_card t r 4 hr (by decide)]
  interval_cases r <;> simp [roll, sum_range_succ]

theorem vec_actual (k t : ℕ) (ht : t < 3^k) : vec k t = actual t := by
  induction k generalizing t with
  | zero =>
    have : t = 0 := by simpa using ht
    subst t
    rfl
  | succ k ih =>
    rw [pow_succ] at ht
    rw [vec, ih _ (by omega), ← actual_roll _ _ (by omega)]
    congr 1
    omega

/-- Executable evaluation of the weighted sum, using a ternary digit budget k. -/
def subtotal (k h : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let t := 7*(i+1)
    subtotal k h i + if First 10 7 h t then (vec k t).a else 0

theorem subtotal_eq (k h j : ℕ) (hj : 7*j < 3^k) :
    subtotal k h j =
      ∑ i ∈ range j, if First 10 7 h (7*(i+1)) then #(parents 10 3 (7*(i+1))) else 0 := by
  induction j with
  | zero => simp [subtotal]
  | succ j ih =>
    simp only [subtotal, sum_range_succ, ih (by omega), vec_actual _ _ hj]
    simp [actual, fiber]

theorem whole (k h X : ℕ) (hh : 0 < h)
    (hx : last 10 7 h ≤ X) (hk : X < 3^k) :
    population 10 7 (h+1) = subtotal k h (X/7) := by
  rw [population_weighted (by decide) (by decide) hh X hx, subtotal_eq _ _ _ (by omega)]

theorem population_three : population 10 7 3 = 656 := by
  rw [whole 5 2 210 (by decide) (by decide +kernel) (by decide)]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem population_four : population 10 7 4 = 2639818 := by
  rw [whole 10 3 21210 (by decide) (by decide +kernel) (by decide)]
  decide +kernel

/-- The exact first cutoff containing every input of height four. -/
theorem all_fours (X : ℕ) : count 10 7 4 X = 2639818 ↔ 1002002120 ≤ X := by
  rw [← population_four, saturation_iff (by decide) (by decide),
      show last 10 7 4 = 1002002120 by decide +kernel]

end DecimalSeven
end Mimic
