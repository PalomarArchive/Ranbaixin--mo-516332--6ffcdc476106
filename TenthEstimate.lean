module

public import TenthOverlap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
namespace Mo516332.Tenth
open Finset

private theorem rounding {r m c : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (he : (m:ℝ)^2 * t = c * (m:ℝ)^2 / 5)
    (hl : 5*r^2 ≤ c*m^2) (hu : c*m^2 ≤ 5*(r+1)^2+125) :
    |((((r+1)/2 : ℕ) : ℝ)) - (m:ℝ) * Real.sqrt t/2| ≤ 3 := by
  have h1 : (r:ℝ) ≤ 2*(((r+1)/2 : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 2*((r+1)/2) by omega)
  have h2 : 2*(((r+1)/2 : ℕ) : ℝ) ≤ (r:ℝ)+1 := by
    exact_mod_cast (show 2*((r+1)/2) ≤ r+1 by omega)
  have hs : ((m:ℝ)*Real.sqrt t)^2 = (c:ℝ)*m^2/5 := by
    rw [mul_pow,Real.sq_sqrt ht,he]
  have h3 : (r:ℝ) ≤ m*Real.sqrt t := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh : 5*(r:ℝ)^2 ≤ (c:ℝ)*m^2 := by exact_mod_cast hl
    linarith
  have h4 : (m:ℝ)*Real.sqrt t ≤ (r:ℝ)+6 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh : (c:ℝ)*m^2 ≤ 5*((r:ℝ)+1)^2+125 := by exact_mod_cast hu
    nlinarith [Nat.cast_nonneg (α := ℝ) r]
  rw [abs_le]
  constructor <;> linarith

theorem family_error {m a : ℕ} (ho : m%2 = 1) (ha : a = 1 ∨ a = 2) :
    |((A m a).card:ℝ) - (m:ℝ)*Real.sqrt ((5-2*(a:ℝ))/5)/2| ≤ 3 := by
  rw [family_card ho ha]
  have hl := Nat.sqrt_le' (m^2-4*a*(cutoff m+a))
  have hu := Nat.lt_succ_sqrt' (m^2-4*a*(cutoff m+a))
  apply rounding (c := 5-2*a)
  · rcases ha with rfl | rfl <;> norm_num
  · rcases ha with rfl | rfl <;> norm_num <;> ring
  all_goals
    unfold radius
    unfold cutoff at *
    rcases ha with rfl | rfl <;> norm_num at * <;> omega

noncomputable def coefficient : ℝ := (Real.sqrt (3/5) + Real.sqrt (1/5))/2

theorem error_bound {m : ℕ} (hm : 1 < m) (h : Split m) :
    |(F m:ℝ) - coefficient*m| ≤ 7 + ((2*(m^2+8)).divisors.card:ℝ) := by
  have h1 := abs_le.mp (family_error h.odd (a := 1) (by decide))
  have h2 := abs_le.mp (family_error h.odd (a := 2) (by decide))
  norm_num only at h1 h2
  have he : (F m:ℝ) + (A m 1 ∩ A m 2).card = 1 + ((A m 1).card:ℝ) + (A m 2).card := by
    exact_mod_cast inclusion_exclusion hm h
  have hh : ((A m 1 ∩ A m 2).card:ℝ) ≤ ((2*(m^2+8)).divisors.card:ℝ) := by
    exact_mod_cast overlap h.odd
  unfold coefficient
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (A m 1 ∩ A m 2).card]

private theorem power_factor {p k : ℕ} (hp : 2 ≤ p) (hk : 0 < k) (e : ℕ) :
    (e+1)^k ≤ (if p < 2^k then k^k else 1) * p^e := by
  have exp (a : ℕ) : a+1 ≤ 2^a := by
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ]; omega
  split
  · have h : e+1 ≤ (e/k+1)*k := by
      rw [add_mul,one_mul,mul_comm (e/k) k]
      have := Nat.mod_lt e hk
      have := Nat.mod_add_div e k
      omega
    calc
      _ ≤ (k*2^(e/k))^k := Nat.pow_le_pow_left
        (h.trans (by rw [mul_comm k]; exact Nat.mul_le_mul_right _ (exp _))) _
      _ = k^k*2^(e/k*k) := by rw [mul_pow,pow_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.div_mul_le_self e k)).trans (Nat.pow_le_pow_left hp e))
  · rename_i h
    rw [one_mul]
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left (exp _) _
      _ = (2^k)^e := by rw [← pow_mul,mul_comm, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt h) _

theorem divisor_power {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    n.divisors.card^k ≤ (k^k)^(2^k)*n := by
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  let S := n.primeFactors.filter (· < 2^k)
  have ht : S.card ≤ 2^k := by
    apply le_trans (card_le_card (t := range (2^k)) ?_) (card_range _).le
    exact fun p h => mem_range.mpr (mem_filter.mp h).2
  calc
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2^k then k^k else 1)*p^n.factorization p := by
      exact prod_le_prod (fun p hp => power_factor (Nat.prime_of_mem_primeFactors hp).two_le hk _)
    _ = (k^k)^S.card * n := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne',
        ← prod_filter,prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) ht)

theorem subpower (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 < m → Split m →
      |(F m:ℝ) - coefficient*m| ≤ C*(m:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/ε)
  have hkp : 0 < k := by exact_mod_cast (lt_trans (by positivity : (0:ℝ) < 2/ε) hk)
  let D : ℕ := (k^k)^(2^k)
  have hd : 0 < D := by unfold D; positivity
  let B : ℝ := 18*D
  have hb : 1 ≤ B := by
    have : (1:ℝ) ≤ D := by exact_mod_cast hd
    unfold B
    linarith
  refine ⟨7+B, by linarith, ?_⟩
  intro m hm h
  let Q := 2*(m^2+8)
  have h1 : (1:ℝ) ≤ m := by exact_mod_cast hm.le
  have h2 : (1:ℝ) ≤ (m:ℝ)^ε := Real.one_le_rpow h1 hε.le
  have ht : (Q.divisors.card:ℝ) ≤ B*(m:ℝ)^ε := by
    apply le_of_pow_le_pow_left₀ hkp.ne' (by positivity)
    have hu : (Q.divisors.card:ℝ)^k ≤ (D:ℝ)*Q := by
      exact_mod_cast (divisor_power (n := Q) (by unfold Q; positivity) hkp)
    have hv : (Q:ℝ) ≤ 18*(m:ℝ)^2 := by
      exact_mod_cast (show Q ≤ 18*m^2 by unfold Q; nlinarith)
    calc
      _ ≤ (D:ℝ)*Q := hu
      _ ≤ (D:ℝ)*(18*(m:ℝ)^2) := by gcongr
      _ = B * (m:ℝ)^2 := by unfold B; ring
      _ ≤ B^k * ((m:ℝ)^ε)^k := by
        apply mul_le_mul (le_self_pow₀ hb hkp.ne') _ (by positivity) (by positivity)
        rw [← Real.rpow_mul_natCast (by positivity)]
        have ht := (div_lt_iff₀ hε).mp hk
        have hz := Real.rpow_le_rpow_of_exponent_le h1
          (show (2:ℝ) ≤ ε*k by linarith)
        simpa only [Real.rpow_two] using hz
      _ = _ := (mul_pow _ _ _).symm
  apply (error_bound hm h).trans
  change 7 + (Q.divisors.card:ℝ) ≤ _
  linarith


theorem strict_offset {m a n : ℕ} {L : ℝ} (hL : 0 < L) (ha : 0 < a)
    (hn : n ∈ offsetHeights m ⌈L*(m:ℝ)^2⌉₊ a) : (a:ℝ) < 1/(4*L) := by
  obtain ⟨hk,v,_,_,he⟩ := (mem_offsetHeights ha).mp hn
  have hv : 4*a*n < m^2 := by
    rw [← he,mul_add]
    have : 0 < 4*a*a := by positivity
    omega
  have hm : 0 < m := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh] at hv
    simp at hv
  have hk' : L*(m:ℝ)^2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have hv' : 4*(a:ℝ)*n < (m:ℝ)^2 := by exact_mod_cast hv
  apply (lt_div_iff₀ (by positivity : 0 < 4*L)).mpr
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℝ) ≤ (m:ℝ)^2)
  nlinarith only [mul_le_mul_of_nonneg_left hk' (by positivity : (0:ℝ) ≤ 4*a), hv']

end Mo516332.Tenth
end
