import Solution.Support
import Solution.LogScale

/-!
# Counting inverse branches

For an integer a ≤ b/q, each of k successive units-digit choices has at
least a possibilities when t + b ≥ b q^k.  This gives a *uniform* estimate,
even for targets whose q-expansion is very atypical.  Iterating on a whole
tree, rather than only along the largest orbit, is essential for sharp
logarithmic asymptotics when q divides b.
-/

namespace Mimic

open Finset Function

variable {b d q t n a k : ℕ}

/-- The finite fiber at a single step, for 2 ≤ q ≤ b. -/
def parents (b q t : ℕ) := {n ∈ range (readAt q b t + 1) | readAt b q n = t}

theorem mem_parents (hq : 1 < q) (hqb : q ≤ b) :
    n ∈ parents b q t ↔ readAt b q n = t := by
  rw [parents, mem_filter, mem_range, Nat.lt_succ_iff]
  exact ⟨And.right, fun he => ⟨le_upper_read hq hqb n |>.trans (by rw [he]), he⟩⟩

theorem parents_nonempty (hq : 1 < q) (hqb : q ≤ b) (t : ℕ) :
    (parents b q t).Nonempty :=
  ⟨readAt q b t, (mem_parents hq hqb).mpr (read_upper hq hqb t)⟩

/-- Extend each parent of a smaller target by one units digit. -/
def branch (b q t i : ℕ) :=
  (parents b q (t / q - i)).image (fun n => t % q + q * i + b * n)

theorem branch_digit (hq : 0 < q) (ha : a * q ≤ b) {i : ℕ} (hi : i < a) (t : ℕ) :
    t % q + q * i < b := by
  have := Nat.mul_le_mul_left q (show i + 1 ≤ a from hi)
  rw [Nat.mul_succ, mul_comm q a] at this
  have := Nat.mod_lt t hq
  omega

theorem branch_disjoint (hq : 0 < q) (ha : a * q ≤ b) (t : ℕ) :
    (↑(range a) : Set ℕ).PairwiseDisjoint (branch b q t) := by
  intro i hi j hj hij
  apply disjoint_left.mpr
  intro n hni hnj
  obtain ⟨x, _, rfl⟩ := mem_image.mp hni
  obtain ⟨y, _, he⟩ := mem_image.mp hnj
  have he' := congrArg (· % b) he
  simp only [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (branch_digit hq ha (mem_range.mp hi) t),
    Nat.mod_eq_of_lt (branch_digit hq ha (mem_range.mp hj) t)] at he'
  exact hij (Nat.mul_left_cancel hq (Nat.add_left_cancel he'.symm))

theorem branch_lower (hq : 1 < q) (ha : a * q ≤ b) (ht : b * q ^ (k + 1) ≤ t + b)
    {i : ℕ} (hi : i < a) :
    i ≤ t / q ∧ b * q ^ k ≤ t / q - i + b := by
  have hq0 : 0 < q := by omega
  have hwidth : i * q ≤ b := (Nat.mul_le_mul_right _ hi.le).trans ha
  have hscale : 2 * b ≤ b * q := by
    rw [mul_comm b q]
    exact Nat.mul_le_mul_right _ hq
  have hx : (b * q ^ k + i) * q ≤ t + b * q := by
    rw [pow_succ, ← mul_assoc] at ht
    rw [add_mul]
    omega
  have hl := (Nat.le_div_iff_mul_le hq0).mpr hx
  rw [Nat.add_mul_div_right _ _ hq0] at hl
  have := Nat.le_mul_of_pos_right b (by positivity : 0 < q ^ k)
  omega

theorem branch_sub (hq : 1 < q) (hqb : q ≤ b) (ha : a * q ≤ b) {i : ℕ}
    (hi : i < a) (ht : i ≤ t / q) : branch b q t i ⊆ parents b q t := by
  intro n hn
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
  rw [mem_parents hq hqb, read_add_mul (by omega) _ (branch_digit (by omega) ha hi t),
    (mem_parents hq hqb).mp hx, add_assoc, ← mul_add, Nat.add_sub_of_le ht, Nat.mod_add_div]

/-- Uniform combinatorial lower bound on the number of representations. -/
theorem parents_lower (hq : 1 < q) (hqb : q ≤ b) (ha : a * q ≤ b)
    (ht : b * q ^ k ≤ t + b) : a ^ k ≤ #(parents b q t) := by
  induction k generalizing t with
  | zero => rw [pow_zero]; exact one_le_card.mpr (parents_nonempty hq hqb t)
  | succ k ih =>
    have hq0 : 0 < q := by omega
    have hb : 0 < b := by omega
    have hs : (range a).biUnion (branch b q t) ⊆ parents b q t := by
      intro n hn
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hn
      exact branch_sub hq hqb ha (mem_range.mp hi)
        (branch_lower hq ha ht (mem_range.mp hi)).1 hx
    refine le_trans ?_ (card_le_card hs)
    rw [card_biUnion (branch_disjoint hq0 ha t), pow_succ']
    calc
      a * a ^ k = ∑ _i ∈ range a, a ^ k := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        rw [branch, card_image_of_injective _ (fun _ _ he =>
          Nat.mul_left_cancel hb (Nat.add_left_cancel he))]
        exact ih (branch_lower hq ha ht (mem_range.mp hi)).2

/-- Inverse image of a single target under k applications. -/
def tree (b d t : ℕ) : ℕ → Finset ℕ
  | 0 => {t}
  | k + 1 => (parents b (b - d) t).biUnion fun u => tree b d u k

theorem mem_tree (hq : 1 < b - d) : n ∈ tree b d t k ↔ (step b d)^[k] n = t := by
  induction k generalizing t with
  | zero => simp [tree]
  | succ k ih =>
    simp only [tree, mem_biUnion, mem_parents hq (Nat.sub_le b d), ih, iterate_succ_apply', step]
    exact ⟨fun ⟨_, hm, he⟩ => he.symm ▸ hm, fun he => ⟨_, he, rfl⟩⟩

theorem tree_nonempty (hq : 1 < b - d) (t k : ℕ) : (tree b d t k).Nonempty := by
  induction k generalizing t with
  | zero => simp [tree]
  | succ k ih =>
    obtain ⟨u, hu⟩ := parents_nonempty hq (Nat.sub_le b d) t
    obtain ⟨v, hv⟩ := ih u
    exact ⟨v, mem_biUnion.mpr ⟨u, hu, hv⟩⟩

theorem tree_card (hq : 1 < b - d) (t k : ℕ) :
    #(tree b d t (k + 1)) = ∑ u ∈ parents b (b - d) t, #(tree b d u k) := by
  rw [tree]
  apply card_biUnion
  intro i _ j _ hij
  apply disjoint_left.mpr
  intro x hx hy
  exact hij (((mem_tree hq).mp hx).symm.trans ((mem_tree hq).mp hy))

theorem tree_min_card (hq : 1 < b - d) (t k : ℕ) :
    ∃ u, step b d u = t ∧ #(parents b (b - d) t) * #(tree b d u k) ≤
      #(tree b d t (k + 1)) := by
  obtain ⟨u, hu, hmin⟩ := exists_min_image _ (fun x => #(tree b d x k))
    (parents_nonempty hq (Nat.sub_le b d) t)
  refine ⟨u, (mem_parents hq (Nat.sub_le b d)).mp hu, ?_⟩
  rw [tree_card hq]
  simpa using (sum_le_sum (s := parents b (b - d) t)
    (f := fun _ => #(tree b d u k)) (g := fun x => #(tree b d x k)) hmin)

theorem tree_height (hd : d < b) {m : ℕ} (hm : 0 < m) (hf : First b d m t)
    (he : (step b d)^[k] n = t) : First b d (m + k) n := by
  induction k generalizing n with
  | zero => rw [iterate_zero_apply] at he; rwa [he]
  | succ k ih =>
    rw [iterate_succ_apply] at he
    have hi := ih he
    rw [← add_assoc, first_succ_iff]
    refine ⟨?_, hi⟩
    intro hn
    rw [hn, step_fixed hd] at hi
    have := first_unique hi (first_zero_iff.mpr rfl)
    omega

theorem tree_le_population (hq : 1 < b - d) {m : ℕ} (hm : 0 < m)
    (hf : First b d m t) (k : ℕ) :
    #(tree b d t k) ≤ population b d (m + k) := by
  rw [population_eq hq]
  exact card_le_card fun _ hn =>
    (mem_layer hq).mpr (tree_height (by omega) hm hf ((mem_tree hq).mp hn))

theorem population_le_last (hq : 1 < b - d) (hd : 0 < d) (h : ℕ) :
    population b d h ≤ last b d h := by
  rw [population_eq hq]
  have hs : layer b d h ⊆ Icc 1 (last b d h) := by
    intro n hn
    have he := ((mem_layer hq).mp hn).1
    exact mem_Icc.mpr ⟨(hit_valid hd (by omega) he).1, le_last_of_hit hq he⟩
  simpa using card_le_card hs

end Mimic
