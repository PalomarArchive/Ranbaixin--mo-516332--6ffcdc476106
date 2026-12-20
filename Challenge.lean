module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Range
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.NumberTheory.Divisors
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Arbitrary positive cutoffs in the divisor identity of MathOverflow 516332

The statements define the original nonnegative integer-pair count directly.
The weighted sum permits the main coefficient to depend on m. All declarations
in this module are specifications for Comparator. The proof module imports
no part of this file.
-/

@[expose] public section
namespace Mo516332.General
open Finset

/-- Number of integers in the half-open interval starting at u with an accepted residue. -/
def hits (a : ℕ) (S : Finset ℕ) (u l : ℕ) : ℕ :=
  ((range l).filter fun i => (u + i) % a ∈ S).card

/-- The signed product condition also makes sense for representatives above m. -/
def residues (m a : ℕ) : Finset ℕ :=
  (range a).filter fun t => (a : ℤ) ∣ (t : ℤ) * ((m : ℤ) - t)

/-- Evaluate the local factors even when m and the offset have a common prime. -/
def weight (m a : ℕ) : ℕ :=
  ∏ p ∈ a.primeFactors, if a.factorization p ≤ 2 * m.factorization p
    then p ^ (a.factorization p / 2) else 2 * p ^ m.factorization p

def family (m k a : ℕ) : Finset ℕ :=
  (range (m ^ 2 + 1)).filter fun n =>
    k ≤ n ∧ ∃ v ∈ range m, v % 2 = 1 ∧ 4 * a * (n + a) + v ^ 2 = m ^ 2

def spanLength (m k a : ℕ) : ℕ := ((m ^ 2 - 4 * a * (k + a)).sqrt + 1) / 2

def start (m k a : ℕ) : ℕ := m / 2 + 1 - spanLength m k a

noncomputable def cutoff (m : ℕ) (L : ℝ) : ℕ := ⌈L * (m : ℝ) ^ 2⌉₊

noncomputable def offsetLimit (L : ℝ) : ℕ := ⌈1 / (4 * L)⌉₊ - 1

noncomputable def squareLimit (L : ℝ) : ℕ := ⌈1 / (2 * L)⌉₊ - 1

noncomputable def mainTerm (m a : ℕ) (L : ℝ) : ℝ :=
  m * Real.sqrt (1 - 4 * (a : ℝ) * L) / 2 * ((weight m a : ℝ) / a)

noncomputable def totalMain (m : ℕ) (L : ℝ) : ℝ :=
  ∑ a ∈ Icc 1 (offsetLimit L), mainTerm m a L

noncomputable def errors (B : ℕ) : ℝ := (B : ℝ) * (B + 3) / 2

noncomputable def solutionsAt (n m : ℕ) : ℕ :=
  Nat.card {xy : ℤ × ℤ // 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧
    (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2}

noncomputable def failures (m : ℕ) (L : ℝ) : ℕ :=
  Nat.card {n : ℕ // cutoff m L ≤ n ∧
    (n ^ 2 + m ^ 2).divisors.card ≠ 2 * solutionsAt n m}

/-- An effective constant for the cube of the distinct-count error. -/
noncomputable def cubeConstant (L : ℝ) : ℝ :=
  64 * ((offsetLimit L : ℝ) + 1) *
    (errors (offsetLimit L) + squareLimit L + 2 * (offsetLimit L : ℝ) ^ 2) ^ 3

/-- The common first four terms and the contribution from the fifth local factor. -/
noncomputable def limitValue (L c : ℝ) : ℝ :=
  (∑ a ∈ Icc 1 4, mainTerm 1 a L) + c * Real.sqrt (1 - 20 * L) / 10

noncomputable def normalized (m : ℕ) (L : ℝ) : ℝ := (failures m L : ℝ) / m

theorem residue_count {m a : ℕ} (hm : 0 < m) (ha : 0 < a) :
    (residues m a).card = weight m a := by
  sorry

theorem full_periods {a : ℕ} {S : Finset ℕ} (u l : ℕ)
    (ha : 0 < a) (hS : S ⊆ range a) :
    hits a S u l = l / a * S.card + hits a S u (l % a) := by
  sorry

theorem interval_error {a : ℕ} {S : Finset ℕ} (u l : ℕ)
    (ha : 0 < a) (hS : S ⊆ range a) :
    |(hits a S u l : ℝ) - l * ((S.card : ℝ) / a)| ≤
      (S.card : ℝ) / a * ((a : ℝ) - S.card) := by
  sorry

theorem family_interval {m a : ℕ} (k : ℕ) (hm : m % 2 = 1) (ha : 0 < a) :
    (family m k a).card =
      hits a (residues m a) (start m k a) (spanLength m k a) := by
  sorry

theorem family_exact {m a : ℕ} (k : ℕ) (hm : m % 2 = 1) (ha : 0 < a) :
    (family m k a).card = spanLength m k a / a * weight m a +
      hits a (residues m a) (start m k a) (spanLength m k a % a) := by
  sorry

theorem length_error (m a : ℕ) {L : ℝ} (hL : 0 < L) :
    |(spanLength m (cutoff m L) a : ℝ) -
      (m : ℝ) * Real.sqrt (1 - 4 * (a : ℝ) * L) / 2| ≤ (a : ℝ) + 1 := by
  sorry

theorem family_error {m a : ℕ} {L : ℝ} (hm : m % 2 = 1) (ha : 0 < a) (hL : 0 < L) :
    |((family m (cutoff m L) a).card : ℝ) - mainTerm m a L| ≤ (a : ℝ) + 1 := by
  sorry

theorem family_sum_error {m : ℕ} {L : ℝ} (hm : m % 2 = 1) (hL : 0 < L) :
    |(∑ a ∈ Icc 1 (offsetLimit L), ((family m (cutoff m L) a).card : ℝ)) -
      totalMain m L| ≤ errors (offsetLimit L) := by
  sorry

theorem distinct_error {m h : ℕ} {L : ℝ} (hL : 0 < L)
    (hp : ∀ p, p.Prime → p ∣ m → p % 4 = 1)
    (hh : 0 < h) (hg : offsetLimit L * h ^ 3 < m) :
    |(failures m L : ℝ) - totalMain m L| ≤
      errors (offsetLimit L) + squareLimit L +
        ((offsetLimit L ^ 2 * (2 * (m / h + 1)) : ℕ) : ℝ) := by
  sorry

theorem distinct_cube {m : ℕ} {L : ℝ} (hL : 0 < L)
    (hp : ∀ p, p.Prime → p ∣ m → p % 4 = 1) (hm : offsetLimit L + 1 < m) :
    |(failures m L : ℝ) - totalMain m L| ^ 3 ≤ cubeConstant L * (m : ℝ) ^ 2 := by
  sorry

theorem relative_error {L ε : ℝ} (hL : 0 < L) (he : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (∀ p, p.Prime → p ∣ m → p % 4 = 1) →
      |(failures m L : ℝ) - totalMain m L| ≤ ε * m := by
  sorry

theorem two_limits {L : ℝ} (hl : 1 / 24 ≤ L) (hu : L < 1 / 20) :
    0 < Real.sqrt (1 - 20 * L) / 10 ∧
    limitValue L 2 - limitValue L 1 = Real.sqrt (1 - 20 * L) / 10 ∧
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |normalized (13 ^ j) L - limitValue L 2| ≤ ε ∧
      |normalized (5 ^ j) L - limitValue L 1| ≤ ε := by
  sorry

end Mo516332.General
end
