module
public import Tenth
import Conic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

public section
namespace Mo516332.Tenth
open Finset

private theorem factor_signs {q A B : ℕ} (hq : 0 < q) (he : A^2 ≡ B^2 [MOD q]) :
    ∃ d e, q = d*e ∧ A ≡ B [MOD d] ∧ e ∣ A+B := by
  let u := A + q*B
  have hl : B ≤ u := by
    have := Nat.mul_le_mul_right B hq
    unfold u
    omega
  have hu : u ≡ A [MOD q] := by simp [u, Nat.ModEq, Nat.add_mul_mod_self_left]
  have he' := (hu.pow 2).trans he
  have hv : q ∣ (u-B)*(u+B) := by
    rw [Nat.sub_mul, Nat.mul_add u u B, Nat.mul_add B u B, mul_comm B u]
    all_goals
      have : q ∣ u^2-B^2 := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hl 2)).mp he'.symm
      simp only [pow_two] at this
      convert this using 1
      omega
  obtain ⟨d,e,f,hd,hc,h1,h2⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (u-B) hq)
  rw [h1, h2, mul_right_comm] at hv
  have hs := hc.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hd hv)
  have hqd : d ∣ q := ⟨e, h1.trans (mul_comm _ _)⟩
  have hqe : e ∣ q := ⟨d,h1⟩
  refine ⟨d,e,h1.trans (mul_comm _ _), ?_, ?_⟩
  · exact (hu.symm.of_dvd hqd).trans ((Nat.modEq_iff_dvd' hl).mpr ⟨f,h2.trans
      (mul_comm _ _)⟩).symm
  · exact Nat.modEq_zero_iff_dvd.mp (((hu.symm.of_dvd hqe).add_right B).trans
      (Nat.modEq_zero_iff_dvd.mpr hs))

private structure Point (q : ℕ) where
  x : ℕ
  y : ℕ
  norm : x^2 = 2*y^2+q
  prim : Nat.Coprime x y

private theorem Point.unit {q : ℕ} (P : Point q) : Nat.Coprime q P.y := by
  apply Nat.coprime_of_dvd
  intro p hp hq hy
  have hx : p ∣ P.x^2 := by
    rw [P.norm]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_pow hy (by decide : 2 ≠ 0)) _) hq
  exact hp.not_dvd_one (P.prim.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hx) hy :
    p ∣ 1)

private theorem signs {q : ℕ} (hq : 0 < q) (h4 : ¬ 4 ∣ q) (P S : Point q) :
    ∃ d e, q = d*e ∧ Nat.Coprime d e ∧ P.x*S.y ≡ S.x*P.y [MOD d] ∧
      e ∣ P.x*S.y + S.x*P.y := by
  have hs : (P.x*S.y)^2 ≡ (S.x*P.y)^2 [MOD q] := by
    rw [mul_pow, mul_pow, P.norm, S.norm, add_mul, add_mul]
    simp only [Nat.ModEq, Nat.add_mul_mod_self_left]
    ring_nf
  obtain ⟨d,e,hde,hd,he⟩ := factor_signs hq hs
  refine ⟨d,e,hde,?_,hd,he⟩
  apply Nat.coprime_of_dvd
  intro p hp hpd hpe
  have hpq : p ∣ q := hde.symm ▸ dvd_mul_of_dvd_left hpd e
  have h2 : p ∣ 2 * (P.x*S.y) := by
    rw [two_mul]
    exact Nat.modEq_zero_iff_dvd.mp (((hd.of_dvd hpd).add_left _).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_trans hpe he)))
  have hn : p ∣ 2 := by
    rcases hp.dvd_mul.mp h2 with h | h
    · exact h
    rcases hp.dvd_mul.mp h with hx | hy
    · have hv : p ∣ 2 * P.y^2 := (Nat.dvd_add_left hpq).mp
        (P.norm ▸ dvd_pow hx (by decide : 2 ≠ 0))
      rcases hp.dvd_mul.mp hv with h | h
      · exact h
      have := Nat.dvd_gcd hpq (hp.dvd_of_dvd_pow h)
      rw [P.unit.gcd_eq_one] at this
      exact (hp.not_dvd_one this).elim
    · have := Nat.dvd_gcd hpq hy
      rw [S.unit.gcd_eq_one] at this
      exact (hp.not_dvd_one this).elim
  have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hn
  subst p
  apply h4
  rw [hde]
  exact Nat.mul_dvd_mul hpd hpe

private theorem same_signs {q d e : ℕ} (P R S : Point q)
    (hq : q = d*e) (hc : Nat.Coprime d e)
    (hd : P.x*S.y ≡ S.x*P.y [MOD d]) (he : e ∣ P.x*S.y + S.x*P.y)
    (hd' : R.x*S.y ≡ S.x*R.y [MOD d]) (he' : e ∣ R.x*S.y + S.x*R.y) :
    P.x*R.y ≡ R.x*P.y [MOD q] := by
  apply Nat.ModEq.cancel_right_of_coprime S.unit.gcd_eq_one
  subst q
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  constructor
  · rw [mul_right_comm, mul_right_comm R.x]
    exact (hd.mul_right R.y).trans (by rw [mul_right_comm S.x]; exact (hd'.mul_right P.y).symm)
  · have h := ((Nat.modEq_zero_iff_dvd.mpr he).mul_right R.y).trans
      (by rw [zero_mul, ← zero_mul P.y]; exact ((Nat.modEq_zero_iff_dvd.mpr he').mul_right P.y).symm :
        0 * R.y ≡ (R.x*S.y + S.x*R.y)*P.y [MOD e])
    rw [add_mul, add_mul, mul_right_comm P.x, mul_right_comm R.x, mul_right_comm S.x] at h
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) h

private theorem classify (q : ℕ) (hq : 0 < q) (h4 : ¬ 4 ∣ q) :
    ∃ f : Point q → ℕ, (∀ P, ∃ e, q = f P * e ∧ Nat.Coprime (f P) e) ∧
      ∀ P R, f P = f R → P.x*R.y ≡ R.x*P.y [MOD q] := by
  classical
  by_cases hs : Nonempty (Point q)
  · let S := Classical.choice hs
    choose d e hde hc hd he using fun P => signs hq h4 P S
    refine ⟨d, fun P => ⟨e P,hde P,hc P⟩, ?_⟩
    intro P R h
    have heq : e P = e R := Nat.eq_of_mul_eq_mul_left
      (show 0 < d P by by_contra! hh; have := hde P; rw [Nat.eq_zero_of_le_zero hh,
        zero_mul] at this; omega)
      (by rw [← hde P, h, ← hde R])
    exact same_signs P R S (hde P) (hc P) (hd P) (he P) (by rw [h]; exact hd R)
      (by rw [heq]; exact he R)
  · exact ⟨fun _ => 1, fun P => (hs ⟨P⟩).elim, fun P => (hs ⟨P⟩).elim⟩

private theorem normalize {X Y Q : ℕ} (hx : 0 < X) (hn : X^2 = 2*Y^2+Q) :
    ∃ (g : ℕ) (P : Point (Q/g^2)), 0 < g ∧ Q = g^2*(Q/g^2) ∧
      X = g*P.x ∧ Y = g*P.y := by
  obtain ⟨g,x,y,hg,hc,hX,hY⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left Y hx)
  rw [mul_comm] at hX hY
  rw [hX,hY,mul_pow,mul_pow,mul_left_comm 2] at hn
  have hv : g^2 ∣ Q := (Nat.dvd_add_right (dvd_mul_right (g^2) (2*y^2))).mp
    (hn ▸ dvd_mul_right (g^2) (x^2))
  have he := Nat.mul_div_cancel' hv
  refine ⟨g,⟨x,y,?_,hc⟩,hg,he.symm,hX,hY⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hg 2)
  rw [mul_add,he,hn]

private theorem recover {g Q d e : ℕ} (he : Q = g^2 * (d*e))
    (hc : Nat.Coprime d e) (hQ : 0 < Q) :
    g*d ∣ Q ∧ Nat.gcd (g*d) (Q/(g*d)) = g := by
  have ht : Q = (g*d)*(g*e) := by rw [he]; ring
  have hp : 0 < g*d := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,zero_mul] at ht
    omega
  refine ⟨⟨_,ht⟩, ?_⟩
  rw [ht,Nat.mul_div_cancel_left _ hp,Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]

private theorem codes {Q : ℕ} (hp : 0 < Q) (h4 : ¬ 4 ∣ Q) :
    ∃ f : ℕ → ℕ → ℕ, (∀ X Y, 0 < X → X^2 = 2*Y^2+Q → f X Y ∣ Q) ∧
      ∀ X Y U V, 0 < X → X^2 = 2*Y^2+Q → 0 < U → U^2 = 2*V^2+Q →
        f X Y = f U V → X*V ≡ U*Y [MOD Q] := by
  classical
  choose c hc hu using fun (q : ℕ) (hq : 0 < q) (hr : ¬ 4 ∣ q) => classify q hq hr
  have data (X Y : ℕ) (hx : 0 < X) (hn : X^2 = 2*Y^2+Q) :
      ∃ (g : ℕ) (P : Point (Q/g^2)) (hq : 0 < Q/g^2) (hr : ¬ 4 ∣ Q/g^2),
      0 < g ∧ Q = g^2*(Q/g^2) ∧ X = g*P.x ∧ Y = g*P.y ∧
      g*c _ hq hr P ∣ Q ∧ Nat.gcd (g*c _ hq hr P) (Q/(g*c _ hq hr P)) = g := by
    obtain ⟨g,P,hg,he,hX,hY⟩ := normalize hx hn
    have hq : 0 < Q/g^2 := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,mul_zero] at he
      omega
    have hr : ¬ 4 ∣ Q/g^2 := fun t => h4 (dvd_trans t ⟨g^2, by
      rw [mul_comm]; exact he⟩)
    obtain ⟨e,ht,hcop⟩ := hc _ hq hr P
    refine ⟨g,P,hq,hr,hg,he,hX,hY,recover ?_ hcop hp⟩
    exact he.trans (congrArg (g^2 * ·) ht)
  choose g P hq hr hg he hX hY hd hrec using data
  let f := fun X Y => if h : 0 < X ∧ X^2 = 2*Y^2+Q then
    g X Y h.1 h.2 * c _ (hq X Y h.1 h.2) (hr X Y h.1 h.2) (P X Y h.1 h.2) else 1
  refine ⟨f, ?_, ?_⟩
  · intro X Y hx hn
    simp only [f, dite_eq_left (And.intro hx hn)]
    exact hd X Y hx hn
  intro X Y U V hx hn hv hw hf
  simp only [f, dite_eq_left (And.intro hx hn), dite_eq_left (And.intro hv hw)] at hf
  have h1 := hrec X Y hx hn
  rw [hf,hrec] at h1
  have aux (g t : ℕ) (p : Point (Q/g^2)) (r : Point (Q/t^2))
      (hq : 0 < Q/g^2) (hr : ¬ 4 ∣ Q/g^2) (hu' : 0 < Q/t^2) (hv' : ¬ 4 ∣ Q/t^2)
      (hg : 0 < g) (he : Q = g^2*(Q/g^2)) (ht : t = g)
      (hc : g * c _ hq hr p = t * c _ hu' hv' r) :
      (g*p.x)*(t*r.y) ≡ (t*r.x)*(g*p.y) [MOD Q] := by
    subst t
    have hz := (hu _ hq hr p r (Nat.eq_of_mul_eq_mul_left hg hc)).mul_left' (g^2)
    rw [← he] at hz
    convert hz using 1 <;> ring
  have hout := aux _ _ (P X Y hx hn) (P U V hv hw) _ _ _ _ (hg X Y hx hn) (he X Y hx hn) h1 hf
  rw [← hX, ← hY, ← hX, ← hY] at hout
  exact hout

theorem overlap {m : ℕ} (ho : m % 2 = 1) :
    (A m 1 ∩ A m 2).card ≤ (2*(m^2+8)).divisors.card := by
  let Q := 2*(m^2+8)
  have hp : 0 < Q := by unfold Q; positivity
  have h4 : ¬ 4 ∣ Q := by
    have : m^2 % 2 = 1 := by rw [Nat.pow_mod,ho]
    unfold Q
    omega
  obtain ⟨f,hd,hu⟩ := codes hp h4
  let H := ↥(A m 1 ∩ A m 2 : Finset ℕ)
  have data (n : H) : ∃ X Y : ℕ, 0 < X ∧ X < 2*m ∧ Y < m ∧
      X^2 = 2*Y^2+Q ∧ 8*(n.val+2)+Y^2 = m^2 := by
    obtain ⟨h1,h2⟩ := mem_inter.mp n.property
    obtain ⟨_,v,hv,ho',he⟩ := (mem_A (by decide)).mp h1
    obtain ⟨_,w,hw,_,he'⟩ := (mem_A (by decide)).mp h2
    refine ⟨2*v,w,by omega,by omega,hw,?_,he'⟩
    unfold Q
    nlinarith only [he,he']
  choose X Y hx hb hy he hn using data
  have box (n r : H) : X n * Y r < Q := by
    have hh := Nat.mul_le_mul (hb n).le (hy r).le
    unfold Q
    nlinarith only [hh]
  apply card_le_card_of_injective (f := fun n : H =>
    (⟨f (X n) (Y n), Nat.mem_divisors.mpr ⟨hd _ _ (hx n) (he n),hp.ne'⟩⟩ : ↥Q.divisors))
  intro n r h
  have hm := hu _ _ _ _ (hx n) (he n) (hx r) (he r) (congrArg Subtype.val h)
  have eq := (bounded_norm_pair_unique hp (box n r) (box r n) (he n) (he r) hm).2
  have ht := hn n
  rw [eq] at ht
  have := hn r
  apply Subtype.ext
  omega

end Mo516332.Tenth
end
