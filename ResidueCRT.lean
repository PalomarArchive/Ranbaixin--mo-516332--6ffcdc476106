module
public import LocalFactor
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card

public section
namespace Mo516332.Tenth
open Finset

def signedResidues (m d : ℕ) := (range d).filter fun (t : ℕ) =>
  (d : ℤ) ∣ (t : ℤ)*((m:ℤ)-t)


private theorem card_roots (m d : ℕ) [NeZero d] :
    (signedResidues m d).card = Fintype.card {t : ZMod d // t*((m:ZMod d)-t) = 0} := by
  have iff (t : ℕ) : t ∈ signedResidues m d ↔ t < d ∧
      (t:ZMod d)*((m:ZMod d)-t) = 0 := by
    rw [signedResidues,mem_filter,mem_range,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp
  let e : ↥(signedResidues m d) ≃ {t : ZMod d // t*((m:ZMod d)-t) = 0} :=
    { toFun := fun t => ⟨t.val,((iff _).mp t.property).2⟩
      invFun := fun t => ⟨t.val.val,(iff _).mpr ⟨t.val.val_lt,by
        rw [ZMod.natCast_zmod_val]; exact t.property⟩⟩
      left_inv := fun t => Subtype.ext (ZMod.val_cast_of_lt ((iff _).mp t.property).1)
      right_inv := fun t => Subtype.ext (ZMod.natCast_zmod_val _) }
  rw [← Fintype.card_congr e, Fintype.card_coe]

theorem residue_crt (m : ℕ) {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    (signedResidues m (a*b)).card =
      (signedResidues m a).card * (signedResidues m b).card := by
  let f := ZMod.chineseRemainder h
  have eq (x : ZMod (a*b)) : x*((m:ZMod (a*b))-x) = 0 ↔
      (f x).1*((m:ZMod a)-(f x).1) = 0 ∧ (f x).2*((m:ZMod b)-(f x).2) = 0 := by
    rw [← f.injective.eq_iff,map_mul,map_sub,map_natCast,map_zero,Prod.ext_iff]
    rfl
  let e : {t : ZMod (a*b) // t*((m:ZMod (a*b))-t) = 0} ≃
      {t : ZMod a // t*((m:ZMod a)-t) = 0} × {t : ZMod b // t*((m:ZMod b)-t) = 0} :=
    { toFun := fun t => (⟨(f t.val).1,((eq _).mp t.property).1⟩,
        ⟨(f t.val).2,((eq _).mp t.property).2⟩)
      invFun := fun t => ⟨f.symm (t.1.val,t.2.val),(eq _).mpr (by
        rw [f.apply_symm_apply]; exact ⟨t.1.property,t.2.property⟩)⟩
      left_inv := fun t => Subtype.ext (f.symm_apply_apply _)
      right_inv := fun t => Prod.ext
        (Subtype.ext (congrArg Prod.fst (f.apply_symm_apply (t.1.val,t.2.val))))
        (Subtype.ext (congrArg Prod.snd (f.apply_symm_apply (t.1.val,t.2.val)))) }
  rw [card_roots,card_roots,card_roots,← Fintype.card_prod,Fintype.card_congr e]


theorem residue_product (m : ℕ) {d : ℕ} (hd : 0 < d) :
    (signedResidues m d).card =
      ∏ p ∈ d.primeFactors, (signedResidues m (p^d.factorization p)).card := by
  have aux (S : Finset ℕ) (hs : S ⊆ d.primeFactors) :
      (signedResidues m (∏ p ∈ S, p^d.factorization p)).card =
        ∏ p ∈ S, (signedResidues m (p^d.factorization p)).card := by
    induction S using Finset.induction_on with
    | empty => simp [signedResidues]
    | @insert p S hn ih =>
      have hp := Nat.prime_of_mem_primeFactors (hs (mem_insert_self p S))
      have hs' : S ⊆ d.primeFactors := fun q hq => hs (mem_insert_of_mem hq)
      have hq (q : ℕ) (hq : q ∈ S) := Nat.prime_of_mem_primeFactors (hs' hq)
      have hc : Nat.Coprime (p^d.factorization p) (∏ q ∈ S, q^d.factorization q) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q h
        exact (((Nat.coprime_primes hp (hq q h)).mpr (fun he => hn (he ▸ h))).pow_left
          _).pow_right _
      have : NeZero (p^d.factorization p) := ⟨(pow_pos hp.pos _).ne'⟩
      have : NeZero (∏ q ∈ S, q^d.factorization q) :=
        ⟨Finset.prod_ne_zero_iff.mpr (fun q h => (pow_pos (hq q h).pos _).ne')⟩
      rw [prod_insert hn,prod_insert hn,residue_crt m hc,ih hs']
  have h := aux d.primeFactors (by exact Subset.rfl)
  rw [← Nat.prod_primeFactors_pow_factorization hd.ne'] at h
  exact h


theorem residue_formula {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (signedResidues m d).card =
      ∏ p ∈ d.primeFactors, if d.factorization p ≤ 2*m.factorization p
        then p^(d.factorization p/2) else 2*p^(m.factorization p) := by
  rw [residue_product m hd]
  apply prod_congr rfl
  intro p hp
  have he : signedResidues m (p^d.factorization p) = localResidues m p (d.factorization p) := by
    ext t
    rw [signedResidues,mem_filter,mem_range,mem_localResidues]
  rw [he,local_count (Nat.prime_of_mem_primeFactors hp) hm]

end Mo516332.Tenth
end
