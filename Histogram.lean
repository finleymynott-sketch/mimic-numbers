import Solution.Report

/-!
Run with `lake env lean --run Histogram.lean 10 7 10000`.
The calculator calls the proved function `Mimic.Signed.report`.
Input handling, formatting and the optional memory guard are outside
the proof. Each batch input line is three space-separated naturals.
-/

namespace Calculator

open Mimic.Signed

def parse (fields : List String) : Option (ℕ × ℕ × ℕ) := do
  let [bs, ds, xs] := fields | none
  let b ← bs.toNat?
  let d ← ds.toNat?
  let x ← xs.toNat?
  if b < 2 || d < 1 then none else some (b, d, x)

def size (b d X : ℕ) : ℕ :=
  if X < d ∨ onlyTarget b d ∨ d = 2*b then 0
  else 2 * ((b.digits X).foldr (fun _ t => b-1 + ((b : ℤ) - d).natAbs * t) 0) + 1

def render (b d X : ℕ) (batch : Bool) : String :=
  let counts := report b d X
  let missing := X/d - counts.sum
  if batch then
    String.intercalate "," (counts.map toString) ++ "|" ++ toString missing
  else
    let lines := counts.zipIdx.map fun p => s!"  {p.2}    {p.1}"
    String.intercalate "\n" <| [
      s!"Base {b}, divisor {d}, cutoff {X} (inclusive)",
      s!"{X/d} positive multiples, {missing} without a height",
      "Height and count"] ++ lines

def runOne (args : List String) (batch allowLarge : Bool) : IO UInt32 := do
  let some (b, d, X) := parse args | do
    IO.eprintln "Usage: lake env lean --run Histogram.lean BASE DIVISOR CUTOFF [--large]"
    IO.eprintln "Use integer BASE >= 2, DIVISOR >= 1, CUTOFF >= 0."
    return 2
  let entries := size b d X
  if !allowLarge && entries > 2000000 then
    IO.eprintln s!"The coefficient table would need {entries} entries. Add --large to allow this."
    return 3
  IO.println (render b d X batch)
  return 0

end Calculator

def main (args : List String) : IO UInt32 := do
  let allowLarge := args.contains "--large"
  let fields := args.filter (· != "--large")
  if fields == ["--batch"] then
    let stream ← IO.getStdin
    repeat
      let line ← stream.getLine
      if line.isEmpty then break
      let code ← Calculator.runOne (line.trimAscii.toString.splitOn " ") true allowLarge
      if code != 0 then return code
    return 0
  else
    Calculator.runOne fields false allowLarge
