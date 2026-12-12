import Solution

/-!
Independent type checks for the public interface. The first two examples
expand the meaning of a bin, from ordinary digits to first arrivals, and
the product used for its evaluation. These obligations need no new axioms.
-/

open Function Finset Filter Real Mimic
open scoped Topology

example (b d X L h : ℕ) (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) (hX : X < b ^ L) :
    let F := fun n : ℕ => Nat.ofDigits (b - d) (Nat.digits b n)
    #{n ∈ range (X+1) | 0 < n ∧ d ∣ n ∧ F^[h] n = d ∧ ∀ j < h, F^[j] n ≠ d} =
      bin b d L h X := by
  exact distribution hb hd hdb hX h

open AddMonoidAlgebra in
example (b d L h X : ℕ) :
    cumulative b d L h X =
      ((∑ r ∈ range (X+1), single (Pi.single 0 (r : ℤ) : ℕ → ℤ) (1 : ℕ)) *
       ∏ i ∈ range h, ∏ j ∈ range L, ∑ a ∈ range b,
         single (Pi.single (i+1) (↑(a * (b-d)^j : ℕ) : ℤ) -
           Pi.single i (↑(a * b^j : ℕ) : ℤ)) (1 : ℕ) : Formula.Series).coeff
             (Pi.single h (d : ℤ)) := by
  rfl

example (b d : ℕ) (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) :
    Answer b d := Mimic.main b d hb hd hdb

example (b d : ℕ) (hq : 1 < b - d) (hqd : b - d ≤ d) :
    Tendsto (fun h : ℕ => log (log ({n : ℕ | First b d h n}.ncard : ℝ)) / h)
      atTop (𝓝 (log (log (b : ℝ) / log (↑(b - d : ℕ) : ℝ)))) :=
  population_loglog_limit hq hqd

#print axioms Mimic.main
#print axioms Mimic.distribution
#print axioms Mimic.bounded_iff
#print axioms Mimic.earliest_isLeast
#print axioms Mimic.last_isGreatest
#print axioms Mimic.earliest_digit_sum
#print axioms Mimic.infinite_layer
#print axioms Mimic.population_formula
#print axioms Mimic.complete_iff
#print axioms Mimic.moving_density_zero
#print axioms Mimic.uniform_density_zero
#print axioms Mimic.height_loglog
#print axioms Mimic.earliest_law
#print axioms Mimic.last_law
#print axioms Mimic.mass_bounds
#print axioms Mimic.mass_limit_of_dvd
#print axioms Mimic.population_loglog_limit
#print axioms Mimic.concentration
#print axioms Mimic.DecimalSeven.histogram
#print axioms Mimic.DecimalSeven.maximum
#print axioms Mimic.DecimalSeven.orbit_147
#print axioms Mimic.DecimalSeven.first_appearances
#print axioms Mimic.DecimalSeven.final_appearances

/-- Independent reading of signed first arrivals via the integer digit
polynomial. Only a positive output can be used as the next input. -/
example (b d h n : ℕ) (hd : 0 < d) :
    Signed.First b d (h+1) n ↔ 0 < n ∧ d ∣ n ∧ n ≠ d ∧
      ∃ t : ℕ, 0 < t ∧ Nat.ofDigits ((b : ℤ) - d) (Nat.digits b n) = t ∧
        Signed.Path b d h t := by
  rw [Signed.first_iff_path hd, Signed.Path]
  rfl

example (b d : ℕ) (hb : 1 < b) (hd : 0 < d) :
    Signed.Answer b d := Signed.main b d hb hd

#print axioms Mimic.histogram_tail
#print axioms Mimic.record_tail
#print axioms Mimic.digit_sum_tight_at
#print axioms Mimic.mean_record
#print axioms Mimic.mean_loglog
#print axioms Mimic.Signed.main
#print axioms Mimic.Signed.first_iff_path
#print axioms Mimic.Signed.distribution
#print axioms Mimic.Signed.bounded_iff
#print axioms Mimic.Signed.complete
#print axioms Mimic.Signed.missed_spec
#print axioms Mimic.Signed.infinite_layer
#print axioms Mimic.Signed.boundary_count
#print axioms Mimic.Signed.moving_density_zero
#print axioms Mimic.Signed.gaps_by
#print axioms Mimic.Signed.alternating_preimage
#print axioms Mimic.Transfer.cap_eq
#print axioms Mimic.Transfer.histogram_eq
#print axioms Mimic.Transfer.histogram_eq_nat

/- Scan all imported declarations from the solution modules, including
auxiliary definitions whose names do not begin with Mimic. -/
open Lean Elab Command in
run_cmd do
  let header := (← getEnv).header
  let mut modules : Nat := 0
  let mut constants : Nat := 0
  let mut proofs : Nat := 0
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for modName in header.moduleNames, md in header.moduleData do
    if (`Solution).isPrefixOf modName then
      modules := modules + 1
      for ci in md.constants do
        if ci.isAxiom then throwError "Added axiom {ci.name}"
        constants := constants + 1
        if ci.isTheorem then proofs := proofs + 1
        for ax in ← collectAxioms ci.name do
          if !allowed.contains ax then throwError "Forbidden axiom {ax} in {ci.name}"
  if modules == 0 || proofs == 0 then throwError "No project proofs were inspected"
  logInfo m!"Checked {constants} declarations ({proofs} theorem declarations including generated auxiliaries) across {modules} solution modules. Only standard Lean axioms occur."

example (b d X h : ℕ) (hb : 1 < b) (hd : 0 < d) (hdb : d ≤ b) :
    ((Signed.report b d X)[h]?).getD 0 =
      #{n ∈ range (X + 1) | 0 < n ∧ d ∣ n ∧
        (fun x => Nat.ofDigits (b-d) (Nat.digits b x))^[h] n = d ∧
        ∀ j < h, (fun x => Nat.ofDigits (b-d) (Nat.digits b x))^[j] n ≠ d} := by
  rw [Signed.report_spec hb hd, Signed.count_agrees hdb]
  rfl

#print axioms Mimic.Signed.report_spec
#print axioms Mimic.Signed.report_positive
#print axioms Mimic.Signed.report_missed

example : {n : ℕ | First 10 7 4 n}.ncard = 2639818 :=
  DecimalSeven.population_four

example (X : ℕ) :
    #{n ∈ range (X+1) | 0 < n ∧ 7 ∣ n ∧
      (fun x => Nat.ofDigits 3 (Nat.digits 10 x))^[4] n = 7 ∧
      ∀ j < 4, (fun x => Nat.ofDigits 3 (Nat.digits 10 x))^[j] n ≠ 7} =
        2639818 ↔ 1002002120 ≤ X := by
  rw [← DecimalSeven.all_fours X]
  apply iff_of_eq
  apply congrArg (· = 2639818)
  apply congrArg Finset.card
  ext n
  simp only [mem_filter]
  rfl

#print axioms Mimic.DecimalSeven.population_three
#print axioms Mimic.DecimalSeven.population_four
#print axioms Mimic.DecimalSeven.all_fours

#print axioms Mimic.centered_cdf_constant
#print axioms Mimic.record_oscillation
#print axioms Mimic.DecimalSeven.ten_thousand_multiples

/- Expand the digit-sum spectrum through the actual count and the
one-digit polynomial, independently of the notation in the paper. -/
example (d : ℕ) (hd : 0 < d) (r : ℝ) :
    let T := 2*d+1
    let a := d*d
    let P := fun z : ℝ => ∑ i ∈ range (d+1), z^i
    let α := sInf {x : ℝ | ∃ z : ℝ, 0 < z ∧ T * log (P z) - a * log z = x} /
      (T * log (↑(d+1) : ℝ))
    MapClusterPt r atTop (fun X : ℕ => log (count (d+1) d 2 X : ℝ) / log X) ↔
      α ≤ r ∧ r ≤ 1 := DigitSum.spectrum hd r

example (d : ℕ) (hd : 0 < d) (h : ℕ) (hh : 3 ≤ h) :
    Tendsto (fun X : ℕ => log (count (d+1) d h X : ℝ) / log X) atTop (𝓝 1) := by
  have hl := DigitSum.limit_higher hd (show 0 < h-2 by omega)
  rw [Nat.sub_add_cancel (by omega)] at hl
  exact hl

example :
    liminf (fun X : ℕ => log (count 2 1 2 X : ℝ) / log X) atTop =
      log (27/4) / (3*log 2) :=
  (DigitSum.lower_two_exponent (by decide : 0 < 1)).trans DigitSum.binary_exponent

#print axioms Mimic.DigitSum.main
#print axioms Mimic.DigitSum.full_one
#print axioms Mimic.DigitSum.limit_one
#print axioms Mimic.DigitSum.log_edge_lower
#print axioms Mimic.DigitSum.log_edge_upper
#print axioms Mimic.DigitSum.exponent_bounds
#print axioms Mimic.DigitSum.lower_two_exponent
#print axioms Mimic.DigitSum.upper_exponent
#print axioms Mimic.DigitSum.spectrum
#print axioms Mimic.DigitSum.binary_exponent
#print axioms Mimic.DigitSum.limit_higher

/- The top-three claim expands to an integer inequality for the actual
counts. No asymptotic constants or unstated threshold occur. -/
example (N : ℕ) :
    let R := record 10 7 (7*N)
    let A := if 3 ≤ R then ∑ j ∈ range (R-3+1), count 10 7 j (7*N) else 0
    7^4 * A^9 ≤ N^5 := DecimalSeven.top_three N

example : ∃ᶠ N : ℕ in atTop,
    let R := record 10 7 (7*N)
    let A := if 2 ≤ R then ∑ j ∈ range (R-2+1), count 10 7 j (7*N) else 0
    N^9 < A^10 := DecimalSeven.top_two

#print axioms Mimic.DecimalSeven.three_gap
#print axioms Mimic.DecimalSeven.top_three
#print axioms Mimic.DecimalSeven.top_two

example (N : ℕ) (hN : 0 < N) :
    let R := record 10 7 (7*N)
    let E := if 3 ≤ R then ∑ i ∈ range (R-3+1), count 10 7 i (7*N) else 0
    11 * E ≤ N ∧ (11 * E = N ↔ N = 11) := DecimalSeven.share_all hN

example (N : ℕ) (hN : 1000000 ≤ N) :
    let R := record 10 7 (7*N)
    let E := if 3 ≤ R then ∑ i ∈ range (R-3+1), count 10 7 i (7*N) else 0
    1000000 * E ≤ 18 * N ∧ (1000000 * E = 18 * N ↔ N = 1000000) :=
  DecimalSeven.share_million hN

#print axioms Mimic.DecimalSeven.share_all
#print axioms Mimic.DecimalSeven.share_million
#print axioms Mimic.DecimalSeven.outside_million

/- The actual fraction covered by either the single highest occupied
height or the two highest can approach any p in the unit interval. -/
example (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n =>
        let N := ψ n
        let R := record 10 7 (7*N)
        let E := if k ≤ R then ∑ i ∈ range (R-k+1), count 10 7 i (7*N) else 0
        1 - (E : ℝ) / N) atTop (𝓝 p) := DecimalSeven.any_percentage p h0 h1

#print axioms Mimic.cluster_interval
#print axioms Mimic.relative_spectrum
#print axioms Mimic.relative_overlap
#print axioms Mimic.every_share
#print axioms Mimic.DecimalSeven.relative_three
#print axioms Mimic.DecimalSeven.two_intervals
#print axioms Mimic.DecimalSeven.any_percentage
