module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Range
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Exact exceptional-height counts at the one-tenth cutoff

The original question asks about heights above `⌊m²/2⌋`. These statements
concern all heights starting at `⌈m²/10⌉`. The two offset families collect
heights with an omitted positive odd coordinate in a sum-of-two-squares
representation. The unique square height for admissible `m > 1` is
`⌊m²/2⌋ = (m²−1)/2` and is above both families. The intersection bound
accounts for heights represented in both families.

The registered v1 result supplies the exact discrepancy at a given height.
Its mathematical note already derives an asymptotic on paper. This entry
formalizes the exact count and the quantitative asymptotic for the fixed
one-tenth cutoff, with the same leading coefficient for primes and composites.
-/

@[expose] public section

namespace Mo516332.OneTenth

open Finset

/-- The ceiling of `m² / 10`, with division in the natural numbers. -/
def cutoff (m : ℕ) : ℕ := (m ^ 2 + 9) / 10

def Admissible (m : ℕ) : Prop := ∀ p, p.Prime → p ∣ m → p % 4 = 1

/-- The count `b(n,m)` from MathOverflow 516332. -/
noncomputable def solutionCount (n m : ℕ) : ℕ :=
  Nat.card {xy : ℤ × ℤ // 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧
    (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2}

/-- The finite family with positive odd omitted coordinate and offset `a`. -/
def offsetFamily (m a : ℕ) : Finset ℕ :=
  (range (m ^ 2 + 1)).filter fun n =>
    cutoff m ≤ n ∧ ∃ v ∈ range m, v % 2 = 1 ∧ 4 * a * (n + a) + v ^ 2 = m ^ 2

/-- Count all distinct heights in the tail where the divisor identity fails. -/
noncomputable def exceptionalCount (m : ℕ) : ℕ :=
  Nat.card {n : ℕ // cutoff m ≤ n ∧
    (n ^ 2 + m ^ 2).divisors.card ≠ 2 * solutionCount n m}

noncomputable def coefficient : ℝ := (Real.sqrt (3 / 5) + Real.sqrt (1 / 5)) / 2

/-- The finite family is exactly the one defined by the quadratic equation. -/
theorem mem_offset_family {m a n : ℕ} (ha : 0 < a) :
    n ∈ offsetFamily m a ↔ cutoff m ≤ n ∧
      ∃ v < m, v % 2 = 1 ∧ 4 * a * (n + a) + v ^ 2 = m ^ 2 := by
  sorry

/-- Each failure is the square height or belongs to one of the two offset families. -/
theorem exceptional_height_iff {m n : ℕ} (hm : 1 < m) (h : Admissible m) :
    cutoff m ≤ n ∧ (n ^ 2 + m ^ 2).divisors.card ≠ 2 * solutionCount n m ↔
      n = m ^ 2 / 2 ∨ n ∈ offsetFamily m 1 ∨ n ∈ offsetFamily m 2 := by
  sorry

/-- The square height contributes one to the count of distinct failures. -/
theorem exact_count {m : ℕ} (hm : 1 < m) (h : Admissible m) :
    exceptionalCount m = 1 + (offsetFamily m 1 ∪ offsetFamily m 2).card := by
  sorry

/-- Inclusion-exclusion in additive form, with no truncated subtraction. -/
theorem inclusion_exclusion {m : ℕ} (hm : 1 < m) (h : Admissible m) :
    exceptionalCount m + (offsetFamily m 1 ∩ offsetFamily m 2).card =
      1 + (offsetFamily m 1).card + (offsetFamily m 2).card := by
  sorry

/-- Each family is counted by the positive odd integers up to this square root. -/
theorem family_card {m a : ℕ} (hm : m % 2 = 1) (ha : a = 1 ∨ a = 2) :
    (offsetFamily m a).card = ((m ^ 2 - 4 * a * (cutoff m + a)).sqrt + 1) / 2 := by
  sorry

/-- Distinct overlap heights inject into the positive divisors of `2(m²+8)`. -/
theorem overlap_bound {m : ℕ} (hm : m % 2 = 1) :
    (offsetFamily m 1 ∩ offsetFamily m 2).card ≤ (2 * (m ^ 2 + 8)).divisors.card := by
  sorry

/-- An explicit real error bound, with the overlap controlled by a divisor count. -/
theorem explicit_error_bound {m : ℕ} (hm : 1 < m) (h : Admissible m) :
    |(exceptionalCount m : ℝ) - coefficient * m| ≤
      7 + ((2 * (m ^ 2 + 8)).divisors.card : ℝ) := by
  sorry

/-- The fixed-cutoff asymptotic as a uniform inequality for each real `ε > 0`. -/
theorem subpower_error (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 < m → Admissible m →
      |(exceptionalCount m : ℝ) - coefficient * m| ≤ C * (m : ℝ) ^ ε := by
  sorry

/-- The separate boundary value, at which the fixed cutoff is one. -/
theorem count_at_one : exceptionalCount 1 = 0 := by
  sorry

end Mo516332.OneTenth

end
