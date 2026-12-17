module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section
namespace Mo516332.Tenth
open Finset

variable {p t u e s m : ℕ}

private theorem split_power (hp : p.Prime) (h : p^e ∣ t*u) (k : ℕ)
    (hk : k ≤ e+1) : p^k ∣ t ∨ p^(e+1-k) ∣ u := by
  by_cases ht : t = 0
  · exact Or.inl (by simp [ht])
  by_cases hu : u = 0
  · exact Or.inr (by simp [hu])
  rw [hp.pow_dvd_iff_le_factorization ht,hp.pow_dvd_iff_le_factorization hu]
  rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero ht hu), Nat.factorization_mul ht hu,
    Finsupp.add_apply] at h
  omega

theorem local_low (hp : p.Prime) (hs : p^s ∣ t+u) (he : e ≤ 2*s) :
    p^e ∣ t*u ↔ p^((e+1)/2) ∣ t := by
  let k := (e+1)/2
  have hk : p^k ∣ t+u := dvd_trans (pow_dvd_pow _ (by unfold k; omega : k ≤ s)) hs
  constructor
  · intro h
    rcases split_power hp h k (by unfold k; omega) with ht | hu
    · exact ht
    · have h' : p^k ∣ u := dvd_trans (pow_dvd_pow _ (by unfold k; omega : k ≤ e+1-k)) hu
      exact (Nat.dvd_add_left h').mp hk
  · intro ht
    have hu : p^k ∣ u := (Nat.dvd_add_right ht).mp hk
    apply dvd_trans (pow_dvd_pow p (by unfold k; omega : e ≤ k+k))
    rw [pow_add]
    exact Nat.mul_dvd_mul ht hu

theorem local_high (hp : p.Prime) (hs : p^s ∣ t+u) (hn : ¬ p^(s+1) ∣ t+u)
    (he : 2*s < e) : p^e ∣ t*u ↔ p^(e-s) ∣ t ∨ p^(e-s) ∣ u := by
  constructor
  · intro h
    have h' : p^e ∣ u*t := by rwa [mul_comm]
    have h1 := split_power hp h (s+1) (by omega)
    have h2 := split_power hp h' (s+1) (by omega)
    rw [show e+1-(s+1) = e-s by omega] at h1 h2
    rcases h1 with ht | hu
    · rcases h2 with hu | h2
      · exact (hn (dvd_add ht hu)).elim
      · exact Or.inl h2
    · exact Or.inr hu
  · have hh : p^s ∣ p^(e-s) := pow_dvd_pow _ (by omega)
    rintro (ht | hu)
    · have hu := (Nat.dvd_add_right (dvd_trans hh ht)).mp hs
      convert Nat.mul_dvd_mul ht hu using 1
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    · have ht := (Nat.dvd_add_left (dvd_trans hh hu)).mp hs
      convert Nat.mul_dvd_mul ht hu using 1
      rw [← pow_add, Nat.add_sub_of_le (by omega)]

private theorem class_size {d b : ℕ} (hd : 0 < d) (r : ℕ) :
    ((range (d*b)).filter fun t => t ≡ r [MOD d]).card = b := by
  let f := fun i => d*i+r%d
  have hr := Nat.mod_lt r hd
  symm
  calc
    _ = (range b).card := (card_range _).symm
    _ = _ := by
      refine card_bij (fun i _ => f i) ?_ ?_ ?_
      · intro i hi
        rw [mem_filter, mem_range]
        have := Nat.mul_le_mul_left d (show i+1 ≤ b from mem_range.mp hi)
        rw [mul_add,mul_one] at this
        exact ⟨by unfold f; omega, by simp [f,Nat.ModEq]⟩
      · intro i _ j _ he
        unfold f at he
        exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel he)
      · intro t ht
        rw [mem_filter,mem_range,Nat.ModEq] at ht
        refine ⟨t/d,mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr (by rw [mul_comm]; exact ht.1)),?_⟩
        unfold f
        rw [← ht.2,Nat.div_add_mod]

def localResidues (m p e : ℕ) := (range (p^e)).filter fun t => p^e ∣ t*(m+p^e-t)

theorem local_count_low (hp : p.Prime) (hs : p^s ∣ m) (he : e ≤ 2*s) :
    (localResidues m p e).card = p^(e/2) := by
  let k := (e+1)/2
  have hv : p^k ∣ m+p^e := dvd_add
    (dvd_trans (pow_dvd_pow _ (by unfold k; omega : k ≤ s)) hs)
    (pow_dvd_pow _ (by unfold k; omega))
  have hd : 0 < p^k := pow_pos hp.pos _
  have hh := class_size (b := p^(e/2)) hd 0
  rw [← pow_add,show k+e/2=e by unfold k; omega] at hh
  rw [← hh]
  apply congrArg Finset.card
  ext t
  rw [localResidues,mem_filter,mem_filter,mem_range]
  apply and_congr_right
  intro ht
  rw [Nat.modEq_zero_iff_dvd]
  exact local_low (s := k) hp (by rw [Nat.add_sub_of_le (by omega)]; exact hv)
    (by unfold k; omega)

theorem local_count_high (hp : p.Prime) (hs : p^s ∣ m) (hn : ¬ p^(s+1) ∣ m)
    (he : 2*s < e) : (localResidues m p e).card = 2*p^s := by
  let d := p^(e-s)
  have hd : 0 < d := pow_pos hp.pos _
  have hv : d ∣ p^e := pow_dvd_pow _ (by omega)
  have hl : p^(s+1) ∣ p^e := pow_dvd_pow _ (by omega)
  have hM : p^s ∣ m+p^e := dvd_add hs (pow_dvd_pow _ (by omega))
  have hN : ¬ p^(s+1) ∣ m+p^e := fun h => hn ((Nat.dvd_add_left hl).mp h)
  let R := fun r => (range (p^e)).filter fun t => t ≡ r [MOD d]
  have hc (r : ℕ) : (R r).card = p^s := by
    have hh := class_size (b := p^s) hd r
    unfold d at hh
    rw [← pow_add,Nat.sub_add_cancel (by omega)] at hh
    exact hh
  have hdj : Disjoint (R 0) (R m) := by
    rw [Finset.disjoint_left]
    intro t ht hu
    have h : m ≡ 0 [MOD d] := (mem_filter.mp hu).2.symm.trans (mem_filter.mp ht).2
    exact hn (dvd_trans (pow_dvd_pow p (by omega : s+1 ≤ e-s)) (Nat.modEq_zero_iff_dvd.mp h))
  have heq : localResidues m p e = R 0 ∪ R m := by
    ext t
    simp only [localResidues,R,mem_union,mem_filter,mem_range,← and_or_left]
    apply and_congr_right
    intro ht
    have ht' : t ≤ m+p^e := by omega
    have hmod : m+p^e ≡ m [MOD d] := by
      simpa only [add_zero] using (Nat.modEq_zero_iff_dvd.mpr hv).add_left m
    rw [local_high (s := s) hp (by rw [Nat.add_sub_of_le ht']; exact hM)
      (by rw [Nat.add_sub_of_le ht']; exact hN) he, Nat.modEq_zero_iff_dvd,
      ← Nat.modEq_iff_dvd' ht']
    exact or_congr Iff.rfl ⟨fun h => h.trans hmod,fun h => h.trans hmod.symm⟩
  rw [heq,card_union_of_disjoint hdj,hc,hc,two_mul]


theorem mem_localResidues :
    t ∈ localResidues m p e ↔ t < p^e ∧ ((p^e:ℕ):ℤ) ∣ (t:ℤ)*((m:ℤ)-(t:ℤ)) := by
  rw [localResidues,mem_filter,mem_range]
  apply and_congr_right
  intro ht
  rw [← Int.natCast_dvd_natCast,Int.natCast_mul,Int.natCast_sub (by omega : t ≤ m+p^e),
    Int.natCast_add,show (m:ℤ)+(↑(p^e:ℕ):ℤ)-t = (m:ℤ)-t+↑(p^e:ℕ) by ring,
    mul_add]
  exact dvd_add_left (dvd_mul_left _ _)

theorem local_count (hp : p.Prime) (hm : 0 < m) (e : ℕ) :
    (localResidues m p e).card =
      if e ≤ 2*m.factorization p then p^(e/2) else 2*p^(m.factorization p) := by
  have hs := (hp.pow_dvd_iff_le_factorization hm.ne').mpr (le_refl (m.factorization p))
  split
  · exact local_count_low hp hs (by assumption)
  · exact local_count_high hp hs (by rw [hp.pow_dvd_iff_le_factorization hm.ne']; omega)
      (by omega)

end Mo516332.Tenth
end
