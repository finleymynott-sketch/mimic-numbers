import Solution.Signed.Complete

/-!
# Executable complete answer

The coefficient table need only be queried up to the first empty bin.
The tail is then identically zero. Isolated and one-point cases bypass
the table entirely. `report_spec` and `report_missed` are the correctness
theorems for the command line calculator.
-/

namespace Mimic.Signed

open Finset

variable {b d h X : ℕ}

theorem count_pos_iff (hd : 0 < d) :
    0 < count b d h X ↔ ∃ n ≤ X, First b d h n := by
  rw [count, card_pos]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hx, _, _, hf⟩ := mem_filter.mp hn
    exact ⟨n, Nat.le_of_lt_succ (mem_range.mp hx), hf⟩
  · rintro ⟨n, hx, hf⟩
    have hv := hit_valid hd hf.1
    exact ⟨n, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hx), hv.1, hv.2, hf⟩⟩

theorem no_gap (hb : 1 < b) (hd : 0 < d) (he : count b d h X = 0) :
    count b d (h+1) X = 0 := by
  by_contra! hc
  obtain ⟨n, hx, hf⟩ := (count_pos_iff hd).mp (Nat.pos_of_ne_zero hc)
  have hl : d ≤ 2*b := by
    by_contra! hn
    have := ((isolated_large hb hn).mp hf).2
    omega
  have hu : step b d n ≤ n := Int.toNat_le.mpr
    ((le_abs_self _).trans (read_abs_le (by rw [abs_le]; omega) _))
  have := (count_pos_iff hd).mpr ⟨_, hu.trans hx, (first_succ.mp hf).2⟩
  omega

theorem count_cutoff (hb : 1 < b) (hd : 0 < d) (hh : X/d ≤ h) : count b d h X = 0 := by
  by_contra! hc
  obtain ⟨n, hx, hf⟩ := (count_pos_iff hd).mp (Nat.pos_of_ne_zero hc)
  have := (Nat.le_div_iff_mul_le hd).mpr ((cost hb hd hf).trans hx)
  omega

def onlyTarget (b d : ℕ) : Prop :=
  d < b-d ∨ d = b ∨ 2*b < d ∨ (b = 2 ∧ d = 4)

instance (b d : ℕ) : Decidable (onlyTarget b d) := by unfold onlyTarget; infer_instance

theorem onlyTarget_iff (hb : 1 < b) (hi : onlyTarget b d) :
    First b d h n ↔ n = d ∧ h = 0 := by
  rcases hi with hs | rfl | hl | ⟨rfl, rfl⟩
  · exact (first_agrees (by omega)).trans (Mimic.isolated_small hb hs)
  · exact (first_agrees le_rfl).trans (Mimic.isolated_equal hb)
  · exact isolated_large hb hl
  · exact isolated_binary

/-- Keep the compiled coefficient function shared across queries. -/
structure Program where
  get : ℕ → ℕ

def prepare (b d X : ℕ) : Program :=
  if X < d then ⟨fun _ => 0⟩
  else if onlyTarget b d then ⟨fun h => if h = 0 then 1 else 0⟩
  else if d = 2*b then ⟨fun h => if boundary b h ≤ X then 1 else 0⟩
  else
    let r := Transfer.compile b d X
    ⟨Transfer.evaluate b d X r⟩

theorem prepare_eq (hb : 1 < b) (hd : 0 < d) (X h : ℕ) :
    (prepare b d X).get h = count b d h X := by
  unfold prepare
  split
  · rename_i hx
    exact (count_cutoff hb hd (by rw [Nat.div_eq_of_lt hx]; omega)).symm
  split
  · rename_i hx hi
    cases h with
    | zero => simp [count_zero hd, le_of_not_gt hx]
    | succ h => simp [count, onlyTarget_iff hb hi]
  split
  · rename_i _ hi he
    subst d
    unfold onlyTarget at hi
    exact (boundary_count (by omega : 2 < b) h X).symm
  · exact Transfer.evaluate_eq hb hd X h

/-- The fuel argument is just a proof of termination. The test stops as
soon as a bin is empty, before expanding any later query. -/
def collect (f : ℕ → ℕ) (start : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let v := f start
    if v = 0 then [] else v :: collect f (start+1) k

theorem later_zero {f : ℕ → ℕ} (hg : ∀ j, f j = 0 → f (j+1) = 0)
    (hs : f h = 0) (i : ℕ) : f (h+i) = 0 := by
  induction i with
  | zero => exact hs
  | succ i ih => exact hg _ ih

theorem collect_get {f : ℕ → ℕ} (hg : ∀ j, f j = 0 → f (j+1) = 0)
    (s k : ℕ) (hz : f (s+k) = 0) (i : ℕ) :
    ((collect f s k)[i]?).getD 0 = f (s+i) := by
  induction k generalizing s i with
  | zero => exact (later_zero hg hz i).symm
  | succ k ih =>
    rw [collect]
    by_cases he : f s = 0
    · simp only [he, if_true, List.getElem?_nil, Option.getD_none]
      exact (later_zero hg he i).symm
    · simp only [if_neg he]
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem?_cons_succ, show s+(i+1) = s+1+i by omega]
        exact ih (s+1) (by rwa [show s+1+k = s+(k+1) by omega]) i

theorem collect_sum {f : ℕ → ℕ} (hg : ∀ j, f j = 0 → f (j+1) = 0)
    (s k : ℕ) : (collect f s k).sum = ∑ i ∈ range k, f (s+i) := by
  induction k generalizing s with
  | zero => simp [collect]
  | succ k ih =>
    rw [collect]
    by_cases he : f s = 0
    · simp [he, later_zero hg he]
    · simp only [if_neg he, List.sum_cons, ih, sum_range_succ', Nat.add_zero]
      rw [add_comm]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [show s+1+i = s+(i+1) by omega]

/-- Complete ordered list of nonzero frequencies, indexed starting at zero. -/
def report (b d X : ℕ) : List ℕ := collect (prepare b d X).get 0 (X/d)

theorem report_spec (hb : 1 < b) (hd : 0 < d) (X h : ℕ) :
    ((report b d X)[h]?).getD 0 = count b d h X := by
  have he : (prepare b d X).get = fun j => count b d j X := funext (prepare_eq hb hd X)
  rw [report, he, collect_get (f := fun j => count b d j X) (fun _ => no_gap hb hd) 0 (X/d)
    (count_cutoff hb hd (by omega)), zero_add]

theorem report_positive (b d X : ℕ) : ∀ c ∈ report b d X, 0 < c := by
  suffices ∀ s k, ∀ c ∈ collect (prepare b d X).get s k, 0 < c from this 0 (X/d)
  intro s k
  induction k generalizing s with
  | zero => simp [collect]
  | succ k ih =>
    rw [collect]

    split
    · simp
    · rename_i hv
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hm
      · exact Nat.pos_of_ne_zero hv
      · exact ih _ _ hm

theorem report_missed (hb : 1 < b) (hd : 0 < d) (X : ℕ) :
    (report b d X).sum + missed b d X = X/d := by
  have he : (prepare b d X).get = fun j => count b d j X := funext (prepare_eq hb hd X)
  have hx := Nat.lt_base_pow_length_digits (m := X) hb
  have hc := complete hb hd hx
  simp only [← distribution hb hd hx, sum_range_succ, count_cutoff hb hd le_rfl,
    add_zero] at hc
  rw [report, he, collect_sum (f := fun j => count b d j X) (fun _ => no_gap hb hd)]
  simpa only [zero_add] using hc

end Mimic.Signed
