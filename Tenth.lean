module

public import Solution
public import DivisorCount
public import SmallCoordinate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

namespace Mo516332.Tenth
open Finset

def cutoff (m : ℕ) := (m ^ 2 + 9) / 10
def A (m a : ℕ) := offsetHeights m (cutoff m) a
def Split (m : ℕ) := ∀ p, p.Prime → p ∣ m → p % 4 = 1
noncomputable def pairs (n m : ℕ) :=
  Nat.card {xy : ℤ × ℤ // 0 ≤ xy.1 ∧ 0 ≤ xy.2 ∧
    (n : ℤ) ^ 2 - 4 * xy.2 * (xy.2 + m) = xy.1 ^ 2}
def failures (m : ℕ) := (range (m ^ 2 + 1)).filter fun n =>
  cutoff m ≤ n ∧ (n ^ 2 + m ^ 2).divisors.card ≠ 2 * (solutions n m).card
noncomputable def F (m : ℕ) :=
  Nat.card {n : ℕ // cutoff m ≤ n ∧ (n ^ 2 + m ^ 2).divisors.card ≠ 2 * pairs n m}

variable {m n a : ℕ}

theorem Split.odd (h : Split m) : m % 2 = 1 := by
  have hf : ¬ 2 ∣ m := fun hd => by have := h 2 Nat.prime_two hd; norm_num at this
  omega

theorem mem_failures (hm : 0 < m) (h : Split m) :
    n ∈ failures m ↔ cutoff m ≤ n ∧ (n ^ 2 + m ^ 2).divisors.card ≠ 2 * pairs n m := by
  rw [pairs, ← solutions_card, failures, mem_filter, mem_range]
  refine ⟨And.right, fun hh => ⟨?_, hh⟩⟩
  by_contra! hn
  exact hh.2 (divisor_count_eq_twice_solutions hm h (by omega))

theorem card_failures (hm : 0 < m) (h : Split m) : F m = (failures m).card :=
  by apply Nat.subtype_card; intro n; exact mem_failures hm h

theorem failures_one : failures 1 = ∅ := by
  ext n
  have h : Split 1 := fun _ hp hd => (hp.not_dvd_one hd).elim
  simp only [mem_failures (by decide : 0 < 1) h, notMem_empty, iff_false]
  exact fun hh => hh.2 (original_integer_pairs (by decide : 0 < 1) h
    (by unfold cutoff at hh; omega))

theorem F_one : F 1 = 0 := by
  rw [card_failures (by decide) (fun _ hp hd => (hp.not_dvd_one hd).elim), failures_one,
    card_empty]

theorem mem_A (ha : 0 < a) :
    n ∈ A m a ↔ cutoff m ≤ n ∧
      ∃ v < m, v % 2 = 1 ∧ 4 * a * (n + a) + v ^ 2 = m ^ 2 :=
  mem_offsetHeights ha

theorem only_two (ha : 0 < a) (hn : n ∈ A m a) : a = 1 ∨ a = 2 := by
  obtain ⟨hk, v, _, _, he⟩ := (mem_A ha).mp hn
  unfold cutoff at hk
  by_contra! hh
  have := Nat.mul_le_mul_right (n+a) (show 12 ≤ 4*a by omega)
  omega

theorem deficient (h : Split m) :
    deficientHeights m (cutoff m) = A m 1 ∪ A m 2 := by
  rw [deficientHeights_eq_biUnion m _ 2 h.odd (by unfold cutoff; omega)]
  ext n
  rw [mem_biUnion, mem_union]
  constructor
  · rintro ⟨a, ha, hn⟩
    rcases only_two (mem_Icc.mp ha).1 hn with rfl | rfl
    · exact Or.inl hn
    · exact Or.inr hn
  · rintro (hn | hn)
    · exact ⟨1, by decide, hn⟩
    · exact ⟨2, by decide, hn⟩

theorem gap_one (hm : 0 < m) (h : Split m) (hn : n ∈ squareHeights m (cutoff m)) :
    squareGap m n = 1 := by
  obtain ⟨hk, he⟩ := (mem_squareHeights hm).mp hn
  obtain ⟨hd, hw⟩ := square_gap_mul hm he
  unfold cutoff at hk
  have ht : squareGap m n < 5 := by
    by_contra! hge
    have := Nat.mul_le_mul_right (2*n+squareGap m n) hge
    omega
  have hv : squareGap m n ∣ m ^ 2 := ⟨_, hw.symm⟩
  have h2 : ¬ 2 ∣ m ^ 2 := fun hh => by
    have := h 2 Nat.prime_two (Nat.prime_two.dvd_of_dvd_pow hh)
    norm_num at this
  have h3 : ¬ 3 ∣ m ^ 2 := fun hh => by
    have := h 3 Nat.prime_three (Nat.prime_three.dvd_of_dvd_pow hh)
    norm_num at this
  interval_cases squareGap m n <;> omega

theorem squares (hm : 1 < m) (h : Split m) :
    squareHeights m (cutoff m) = {m ^ 2 / 2} := by
  ext n
  rw [mem_singleton]
  have hp : 0 < m := by omega
  constructor
  · intro hn
    have he := (square_gap_mul hp ((mem_squareHeights hp).mp hn).2).2
    rw [gap_one hp h hn, one_mul] at he
    omega
  · intro hn
    have ho : m ^ 2 % 2 = 1 := by rw [Nat.pow_mod, h.odd]
    have hb : 4 ≤ m ^ 2 := by nlinarith
    refine (mem_squareHeights hp).mpr ⟨by unfold cutoff; omega, ?_⟩
    have he : n ^ 2 + m ^ 2 = (n+1)^2 := by
      have : m ^ 2 = 2*n+1 := by omega
      nlinarith
    rw [he, Nat.sqrt_eq']

theorem below (ha : 0 < a) (hn : n ∈ A m a) : n < m ^ 2 / 2 := by
  obtain ⟨_, v, _, _, he⟩ := (mem_A ha).mp hn
  have := Nat.mul_le_mul_right (n+a) (show 4 ≤ 4*a by omega)
  omega

theorem exact_set (hm : 1 < m) (h : Split m) :
    failures m = insert (m ^ 2 / 2) (A m 1 ∪ A m 2) := by
  have hp : 0 < m := by omega
  have hc (n : ℕ) : ∀ p, p.Prime → p % 4 = 3 → ¬ (p ∣ n ∧ p ∣ m) :=
    fun p pp h3 hd => by have := h p pp hd.2; omega
  rw [← deficient h, ← singleton_union, ← squares hm h]
  ext n
  rw [mem_failures hp h, pairs, ← solutions_card, divisor_count_failure_iff hp h.odd (hc n),
    mem_union, mem_squareHeights hp, mem_deficientHeights, and_or_left]

theorem exact_union (hm : 1 < m) (h : Split m) :
    F m = 1 + (A m 1 ∪ A m 2).card := by
  rw [card_failures (by omega) h, exact_set hm h, card_insert_of_notMem, add_comm]
  intro hn
  rcases mem_union.mp hn with hh | hh <;> exact (lt_irrefl _ (below (by decide) hh))

theorem inclusion_exclusion (hm : 1 < m) (h : Split m) :
    F m + (A m 1 ∩ A m 2).card = 1 + (A m 1).card + (A m 2).card := by
  rw [exact_union hm h, add_assoc, card_union_add_card_inter, add_assoc]

theorem automatic_dvd (h : m % 2 = 1) (ha : a = 1 ∨ a = 2) {t : ℕ} (ht : t ≤ m) :
    a ∣ t * (m-t) := by
  rcases ha with rfl | rfl
  · exact one_dvd _
  · by_cases he : 2 ∣ t
    · exact dvd_mul_of_dvd_left he _
    · exact dvd_mul_of_dvd_right (by omega) _

def radius (m a : ℕ) := (m ^ 2 - 4 * a * (cutoff m + a)).sqrt

theorem family_card (h : m % 2 = 1) (ha : a = 1 ∨ a = 2) :
    (A m a).card = (radius m a + 1) / 2 := by
  have hp : 0 < a := by omega
  have hm : 0 < m := by omega
  have hr : radius m a < m := Nat.sqrt_lt'.mpr (by
    have : 0 < 4 * a * (cutoff m + a) := by positivity
    have : 0 < m ^ 2 := by positivity
    omega)
  rw [A, offsetHeights_card m _ a h hp]
  have eq : ((Icc 1 (m / 2)).filter fun t =>
      a ∣ t * (m - t) ∧ a * (cutoff m + a) ≤ t * (m - t)) =
      Icc ((m - radius m a + 1) / 2) (m / 2) := by
    ext t
    rw [mem_filter, mem_Icc, mem_Icc]
    by_cases ht : t ≤ m / 2
    · have hv : 0 < (m - 2*t)^2 := pow_pos (by omega) _
      have hf := offset_factor (v := m - 2*t) (t := t) (m := m) (by omega)
      have he : m - 2*t ≤ radius m a ↔ a * (cutoff m + a) ≤ t * (m - t) := by
        rw [radius, Nat.le_sqrt', mul_assoc 4 a]
        omega
      have := automatic_dvd h ha (t := t) (by omega)
      omega
    · omega
  rw [eq, Nat.card_Icc]
  omega

theorem cutoff_le {k : ℕ} : cutoff m ≤ k ↔ m^2 ≤ 10*k := by
  unfold cutoff
  omega

theorem failure_bound (hm : 0 < m) (h : Split m) (hk : cutoff m ≤ n)
    (hn : (n ^ 2 + m ^ 2).divisors.card ≠ 2 * pairs n m) : n ≤ m^2 := by
  exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ((mem_failures hm h).mpr ⟨hk,hn⟩)).1)

end Mo516332.Tenth
end
