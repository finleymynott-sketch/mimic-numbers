import Solution.Transfer

/-!
# An executable, verified table implementation

For each output exponent try the b possible final digits. Each choice
allows at most one predecessor when the evaluation argument is nonzero.
Cache the preceding row in an array, so that its coefficients are evaluated
once. All optimization equalities are proved in the kernel.
-/

namespace Mimic.Transfer

open Finset

variable {b d : ℕ}

/-- Candidate predecessor when the last digit is i. -/
def prev (z v : ℤ) (i : ℕ) := (v - ↑i) / z

def allowed (z : ℤ) (r : Table) (v : ℤ) (i : ℕ) : Prop :=
  z * prev z v i = v - ↑i ∧ -(r.cap : ℤ) ≤ prev z v i ∧ prev z v i ≤ r.cap

instance (z : ℤ) (r : Table) (v : ℤ) (i : ℕ) : Decidable (allowed z r v i) := by
  unfold allowed
  infer_instance

def byDigit (b : ℕ) (z : ℤ) (r : Table) (v : ℤ) : ℕ :=
  if z = 0 then spread b z r v
  else ∑ i ∈ range b, if allowed z r v i then r.coeff (prev z v i) else 0

theorem byDigit_eq (b : ℕ) (z : ℤ) (r : Table) (v : ℤ) :
    byDigit b z r v = spread b z r v := by
  by_cases hz : z = 0
  · exact if_pos hz
  rw [byDigit, if_neg hz, spread, ← sum_filter, ← sum_filter, eq_comm]
  have hprev (u : ℤ) (hu : z*u ≤ v) : prev z v (v-z*u).toNat = u := by
    rw [prev, Int.toNat_of_nonneg (by omega), sub_sub_cancel, Int.mul_ediv_cancel_left _ hz]
  apply sum_bij (fun u _ => (v-z*u).toNat)
  · intro u hu
    obtain ⟨hm, hl, ht⟩ := mem_filter.mp hu
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega), ?_⟩
    rw [allowed, hprev u hl, Int.toNat_of_nonneg (by omega), sub_sub_cancel]
    exact ⟨rfl, mem_band.mp hm⟩
  · intro u hu w hw he
    have h₁ := hprev u (mem_filter.mp hu).2.1
    have h₂ := hprev w (mem_filter.mp hw).2.1
    rw [he, h₂] at h₁
    exact h₁.symm
  · intro i hi
    obtain ⟨hi', he, hm⟩ := mem_filter.mp hi
    have := mem_range.mp hi'
    refine ⟨prev z v i, mem_filter.mpr ⟨mem_band.mpr hm, ?_⟩, ?_⟩
    · rw [he]
      omega
    · rw [he, sub_sub_cancel, Int.toNat_natCast]
  · intro u hu
    rw [hprev u (mem_filter.mp hu).2.1]

/-- Materialize one row here, outside the lookup lambda. The new table
only retains the array and its own bounds, so earlier rows can be freed. -/
def cache (r : Table) : Table :=
  let w := r.cap
  let data := Array.ofFn (fun i : Fin (2*w+1) => r.coeff (↑i.val - (w : ℤ)))
  ⟨w, r.edge, fun t =>
    if h : 0 ≤ t+w ∧ (t+w).toNat < data.size then data[(t+w).toNat]'h.2 else 0⟩

theorem Valid.cache_eq {z : ℤ} {X : ℕ} {r : Table} (hr : Valid b z X r) :
    cache r = r := by
  obtain ⟨w, e, f⟩ := r
  unfold cache
  dsimp only
  congr 1
  funext t
  split
  · rename_i h
    rw [Array.getElem_ofFn]
    exact congrArg f (by dsimp; omega)
  · rename_i h
    rw [Array.size_ofFn] at h
    change 0 = (Table.mk w e f).coeff t
    rw [hr.coeff]
    symm
    apply sum_eq_zero
    intro n hn
    have hm := mem_band.mp (hr.covers n (mem_range.mp hn).le)
    dsimp only at hm
    exact if_neg (by omega)

def pushArray (b : ℕ) (z : ℤ) (a : ℕ) (r : Table) : Table :=
  cache ⟨b - 1 + z.natAbs * r.cap, (a : ℤ) + z*r.edge,
    fun v => byDigit b z r v + if z*r.edge ≤ v ∧ v < z*r.edge + a then 1 else 0⟩

theorem pushArray_eq {z : ℤ} {a X : ℕ} {r : Table}
    (hb : 1 < b) (ha : a < b) (hr : Valid b z X r) :
    pushArray b z a r = push b z a r := by
  simp only [pushArray, byDigit_eq]
  exact (push_valid hb ha hr).cache_eq

def compile (b d X : ℕ) := (b.digits X).foldr (pushArray b ((b : ℤ)-d)) initial

theorem compile_eq (hb : 1 < b) (d X : ℕ) : compile b d X = build b ((b : ℤ)-d) X := by
  induction X using Nat.strong_induction_on with
  | h X ih =>
    by_cases hx : X = 0
    · subst X
      simp [compile, build]
    · rw [compile, build, Nat.digits_def' hb (show 0 < X by omega), List.foldr_cons,
        List.foldr_cons, ← compile, ih _ (Nat.div_lt_self (by omega) hb), ← build]
      exact pushArray_eq hb (Nat.mod_lt _ (by omega)) (build_valid hb _ _)

/-- A range is cheaper than deduplicating a finite-set image at run time. -/
def query (b d h : ℕ) (r : Table) : ℕ :=
  ∑ i ∈ range (2*r.cap+1),
    let t := (i : ℤ) - r.cap
    if 0 < t ∧ Signed.First b d h t.toNat then inclusive r t else 0

theorem query_eq (hb : 1 < b) (hd : 0 < d) (h X : ℕ) :
    query b d h (compile b d X) = post b d h X := by
  rw [query, compile_eq hb]
  unfold post
  dsimp only [band]
  rw [sum_image (by
    intro i _ j _ he
    simp only [sub_left_inj, Int.natCast_inj] at he
    exact he)]
  apply sum_congr rfl
  intro i _
  let r := build b ((b : ℤ)-d) X
  let t := (i : ℤ) - r.cap
  change (if 0 < t ∧ Signed.First b d h t.toNat then inclusive r t else 0) =
    inclusive r t * if Signed.First b d h t.toNat then 1 else 0
  by_cases he : Signed.First b d h t.toNat
  · have hp := (Signed.hit_valid hd he.1).1
    simp [he, show 0 < t by omega]
  · simp [he]

/-- Query a height after compiling the row once. -/
def evaluate (b d X : ℕ) (r : Table) : ℕ → ℕ
  | 0 => if d ≤ X then 1 else 0
  | h+1 => query b d h r - correction b d h X

theorem evaluate_eq (hb : 1 < b) (hd : 0 < d) (X h : ℕ) :
    evaluate b d X (compile b d X) h = Signed.count b d h X := by
  rw [← fast_count hb hd]
  cases h with
  | zero => rfl
  | succ h => rw [evaluate, query_eq hb hd, fast]

/-- One compiled array, returning all requested bins starting at zero. -/
def histogram (b d X bins : ℕ) : List ℕ :=
  let r := compile b d X
  (List.range bins).map (evaluate b d X r)

theorem histogram_eq (hb : 1 < b) (hd : 0 < d) (X bins : ℕ) :
    histogram b d X bins = (List.range bins).map (fun h => Signed.count b d h X) := by
  unfold histogram
  exact List.map_congr_left (fun h _ => evaluate_eq hb hd X h)

theorem histogram_eq_nat (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) (X bins : ℕ) :
    histogram b d X bins = (List.range bins).map (fun h => Mimic.count b d h X) := by
  rw [histogram_eq hb hd]
  exact List.map_congr_left (fun h _ => Signed.count_agrees hdb h X)

end Mimic.Transfer
