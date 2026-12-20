module

public import ResidueCRT
import all ResidueCRT
public import SmallCoordinate
public import BaseSolution
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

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
    (residues m a).card = weight m a := Tenth.residue_formula hm ha

private theorem inj_mod {u a j : ℕ} (hj : j ≤ a) {s : Finset ℕ} (hs : s ⊆ range j) :
    Set.InjOn (fun i : ℕ => (u + i) % a) (s : Set ℕ) :=
  fun _ hi _ hk he => (Nat.ModEq.add_left_cancel' u he).eq_of_lt_of_lt
    ((mem_range.mp (hs hi)).trans_le hj) ((mem_range.mp (hs hk)).trans_le hj)

private theorem short_bounds {a j : ℕ} (S : Finset ℕ) (u : ℕ)
    (ha : 0 < a) (hS : S ⊆ range a) (hj : j ≤ a) :
    hits a S u j ≤ S.card ∧ hits a S u j ≤ j ∧
      j + S.card ≤ hits a S u j + a := by
  let p (i : ℕ) := (u + i) % a ∈ S
  have h₁ : hits a S u j ≤ S.card :=
    card_le_card_of_injOn (s := (range j).filter p) (fun i => (u + i) % a)
      (fun _ h => (mem_filter.mp h).2) (inj_mod hj (filter_subset _ _))
  have h₂ : hits a S u j ≤ j := (card_filter_le _ p).trans_eq (card_range j)
  have h₃ : ((range j).filter fun i => ¬p i).card ≤ (range a \ S).card :=
    card_le_card_of_injOn (fun i => (u + i) % a)
      (fun i h => mem_sdiff.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha), (mem_filter.mp h).2⟩)
      (inj_mod hj (filter_subset _ _))
  have he : hits a S u j + ((range j).filter fun i => ¬p i).card = j :=
    (card_filter_add_card_filter_not p).trans (card_range j)
  have hc := (card_sdiff_add_card_eq_card hS).trans (card_range a)
  exact ⟨h₁, h₂, by omega⟩

private theorem one_period {a : ℕ} {S : Finset ℕ} (u l : ℕ)
    (ha : 0 < a) (hS : S ⊆ range a) :
    hits a S u (a + l) = S.card + hits a S u l := by
  have h := short_bounds S u ha hS (le_refl a)
  have he : hits a S u a = S.card := by omega
  rw [← he]
  simp only [hits, card_filter, sum_range_add, ← add_assoc, add_right_comm u a,
    Nat.add_mod_right]

private theorem whole_periods {a : ℕ} {S : Finset ℕ} (u j q : ℕ)
    (ha : 0 < a) (hS : S ⊆ range a) :
    hits a S u (a * q + j) = q * S.card + hits a S u j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, add_comm (a * q), add_assoc, one_period _ _ ha hS, ih,
      Nat.succ_mul, add_comm (q * S.card) S.card, add_assoc]

/-- Exact count, retaining the original starting residue for the final block. -/
theorem full_periods {a : ℕ} {S : Finset ℕ} (u l : ℕ)
    (ha : 0 < a) (hS : S ⊆ range a) :
    hits a S u l = l / a * S.card + hits a S u (l % a) :=
  (congrArg (hits a S u) (Nat.div_add_mod l a).symm).trans
    (whole_periods _ _ _ ha hS)

private theorem tail_error {a r j x : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hx : 0 ≤ x)
    (hr' : r ≤ a) (h₁ : x ≤ r) (h₂ : x ≤ j) (h₃ : j + r ≤ x + a) :
    |x - j * (r / a)| ≤ r / a * (a - r) :=
  have hd : 0 ≤ r / a := div_nonneg hr ha.le
  have hu : r / a ≤ 1 := (div_le_one ha).mpr hr'
  have he := div_mul_cancel₀ r ha.ne'
  abs_le.mpr ⟨by nlinarith only [mul_le_mul_of_nonneg_left h₃ hd,
        mul_le_mul_of_nonneg_right hu hx],
    by nlinarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hu),
        mul_le_mul_of_nonneg_right h₂ hd, he]⟩

/-- A sharp bound using both the accepted and the rejected residues. -/
theorem interval_error {a : ℕ} {S : Finset ℕ} (u l : ℕ)
    (ha : 0 < a) (hS : S ⊆ range a) :
    |(hits a S u l : ℝ) - l * ((S.card : ℝ) / a)| ≤
      (S.card : ℝ) / a * ((a : ℝ) - S.card) := by
  obtain ⟨h₁, h₂, h₃⟩ := short_bounds S u ha hS (Nat.mod_lt l ha).le
  have he := tail_error (Nat.cast_pos.mpr ha : (0 : ℝ) < a)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr ((card_le_card hS).trans_eq (card_range _)))
    (Nat.cast_le.mpr h₁) (Nat.cast_le.mpr h₂) (by exact_mod_cast h₃)
  have hl : (a : ℝ) * (↑(l / a) : ℝ) + ↑(l % a) = l := by
    exact_mod_cast Nat.div_add_mod l a
  rw [full_periods u l ha hS, Nat.cast_add, Nat.cast_mul, ← hl, add_mul,
    mul_comm (a : ℝ), mul_assoc, mul_div_cancel₀ _ (Nat.cast_pos.mpr ha : (0 : ℝ) < a).ne',
    add_sub_add_left_eq_sub]
  exact he

private theorem residue_test {m a t : ℕ} (ha : 0 < a) (ht : t ≤ m) :
    t % a ∈ residues m a ↔ a ∣ t * (m - t) := by
  rw [residues, mem_filter, mem_range, and_iff_right (Nat.mod_lt _ ha),
    ← Int.natCast_dvd_natCast, Int.natCast_mul, Int.natCast_sub ht,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ZMod.natCast_mod]

private theorem length_le {m k a : ℕ} (hm : m % 2 = 1) (ha : 0 < a) :
    spanLength m k a ≤ m / 2 :=
  have hm' : 0 < m := by omega
  have hp : 0 < 4 * a * (k + a) := by positivity
  have hm2 : 0 < m ^ 2 := pow_pos hm' _
  have hr : (m ^ 2 - 4 * a * (k + a)).sqrt < m := Nat.sqrt_lt'.mpr (by omega)
  show ((m ^ 2 - 4 * a * (k + a)).sqrt + 1) / 2 ≤ m / 2 from by omega

private theorem threshold {m k a t : ℕ} (hm : m % 2 = 1) (ht : t ≤ m / 2) :
    start m k a ≤ t ↔ a * (k + a) ≤ t * (m - t) := by
  have hv : 0 < (m - 2 * t) ^ 2 := pow_pos (by omega) _
  have hf := offset_factor (m := m) (v := m - 2 * t) (t := t) (by omega)
  have hw : m - 2 * t ≤ (m ^ 2 - 4 * a * (k + a)).sqrt ↔
      a * (k + a) ≤ t * (m - t) := by
    rw [Nat.le_sqrt', mul_assoc 4 a]
    omega
  unfold start spanLength
  omega

/-- The interval counts actual heights, including when the truncated radius is zero. -/
theorem family_interval {m a : ℕ} (k : ℕ) (hm : m % 2 = 1) (ha : 0 < a) :
    (family m k a).card =
      hits a (residues m a) (start m k a) (spanLength m k a) := by
  change (offsetHeights m k a).card = _
  rw [offsetHeights_card _ _ _ hm ha, hits]
  have hlen := length_le (k := k) hm ha
  have hs : start m k a + spanLength m k a = m / 2 + 1 :=
    Nat.sub_add_cancel (Nat.le_succ_of_le hlen)
  have hpos : 1 ≤ start m k a := by omega
  symm
  refine card_bij (fun i _ => start m k a + i) ?_
    (fun _ _ _ _ h => Nat.add_left_cancel h) ?_
  · exact fun i hi =>
      have hlt := mem_range.mp (mem_filter.mp hi).1
      have ht : start m k a + i ≤ m / 2 := by omega
      mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ht⟩,
        (residue_test ha (by omega : start m k a + i ≤ m)).mp (mem_filter.mp hi).2,
        (threshold hm ht).mp (Nat.le_add_right _ _)⟩
  · exact fun t ht =>
      have hbound := (mem_Icc.mp (mem_filter.mp ht).1).2
      have hle := (threshold hm hbound).mpr (mem_filter.mp ht).2.2
      have he := Nat.add_sub_of_le hle
      have ht' := (residue_test ha (by omega : t ≤ m)).mpr (mem_filter.mp ht).2.1
      ⟨t - start m k a, mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [he]⟩, he⟩

/-- The complete periods use prime-power factors, with just one residual filter. -/
theorem family_exact {m a : ℕ} (k : ℕ) (hm : m % 2 = 1) (ha : 0 < a) :
    (family m k a).card = spanLength m k a / a * weight m a +
      hits a (residues m a) (start m k a) (spanLength m k a % a) := by
  rw [family_interval k hm ha, full_periods (S := residues m a) _ _ ha (filter_subset _ _),
    residue_count (by omega : 0 < m) ha]

private theorem round_aux {a m k r l L z : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hl : r ≤ 2 * l) (hu : 2 * l ≤ r + 1)
    (hk : L * m ^ 2 ≤ k) (hk' : k ≤ L * m ^ 2 + 1)
    (he : z ^ 2 = max (m ^ 2 * (1 - 4 * a * L)) 0)
    (h₁ : r ^ 2 = 0 ∨ r ^ 2 + 4 * a * (k + a) ≤ m ^ 2)
    (h₂ : m ^ 2 ≤ (r + 1) ^ 2 + 4 * a * (k + a)) :
    |l - z / 2| ≤ a + 1 := by
  have hlow : r ≤ z :=
    (sq_le_sq₀ hr hz).mp (h₁.elim (fun h => h.le.trans (sq_nonneg z)) (fun h =>
      le_trans (by nlinarith only [h, mul_le_mul_of_nonneg_left hk ha, sq_nonneg a] :
        r ^ 2 ≤ m ^ 2 * (1 - 4 * a * L)) ((le_max_left _ _).trans_eq he.symm)))
  have hhigh : z ≤ r + 2 * (a + 1) :=
    (sq_le_sq₀ hz (by positivity)).mp <| he.le.trans <| max_le
      (by nlinarith only [h₂, mul_le_mul_of_nonneg_left hk' ha, mul_nonneg ha hr, hr, ha])
      (sq_nonneg _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The geometric rounding bound includes an empty or clipped interval. -/
theorem length_error (m a : ℕ) {L : ℝ} (hL : 0 < L) :
    |(spanLength m (cutoff m L) a : ℝ) -
      (m : ℝ) * Real.sqrt (1 - 4 * (a : ℝ) * L) / 2| ≤ (a : ℝ) + 1 := by
  let k := cutoff m L
  let r := (m ^ 2 - 4 * a * (k + a)).sqrt
  have h₁ : r ^ 2 = 0 ∨ r ^ 2 + 4 * a * (k + a) ≤ m ^ 2 :=
    have hs : r ^ 2 ≤ m ^ 2 - 4 * a * (k + a) := Nat.sqrt_le' _
    by omega
  have h₂ : m ^ 2 ≤ (r + 1) ^ 2 + 4 * a * (k + a) :=
    have hs : m ^ 2 - 4 * a * (k + a) < (r + 1) ^ 2 := Nat.lt_succ_sqrt' _
    by omega
  exact round_aux (k := (k : ℝ)) (r := (r : ℝ)) (L := L) (m := m)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity)
    (by exact_mod_cast (show r ≤ 2 * spanLength m k a from
      show r ≤ 2 * ((r + 1) / 2) from by omega))
    (by exact_mod_cast (show 2 * spanLength m k a ≤ r + 1 from
      show 2 * ((r + 1) / 2) ≤ r + 1 from by omega))
    (Nat.le_ceil _) (Nat.ceil_lt_add_one (by positivity)).le
    (by rw [mul_pow, Real.sq_sqrt', mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero])
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)

private theorem combine {u z l a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hr' : r ≤ a)
    (hc : |u - l * (r / a)| ≤ r / a * (a - r))
    (hl : |l - z| ≤ a + 1) :
    |u - z * (r / a)| ≤ a + 1 :=
  have hd := div_nonneg hr ha.le
  have hu := (div_le_one ha).mpr hr'
  have he := div_mul_cancel₀ r ha.ne'
  have ht : |l * (r / a) - z * (r / a)| ≤ (a + 1) * (r / a) :=
    calc
      _ = |l - z| * (r / a) := by rw [← sub_mul, abs_mul, abs_of_nonneg hd]
      _ ≤ _ := mul_le_mul_of_nonneg_right hl hd
  calc
    _ ≤ _ := abs_sub_le _ (l * (r / a)) _
    _ ≤ _ := add_le_add hc ht
    _ ≤ _ := by
      nlinarith only [he, mul_nonneg (sub_nonneg.mpr hu)
        (sub_nonneg.mpr (hr'.trans (le_add_of_nonneg_right zero_le_one)))]

/-- Every positive offset is allowed, even if the cutoff leaves no possible height. -/
theorem family_error {m a : ℕ} {L : ℝ} (hm : m % 2 = 1) (ha : 0 < a) (hL : 0 < L) :
    |((family m (cutoff m L) a).card : ℝ) - mainTerm m a L| ≤ (a : ℝ) + 1 := by
  have hs : residues m a ⊆ range a := filter_subset _ _
  rw [family_interval _ hm ha, mainTerm, ← residue_count (by omega : 0 < m) ha]
  exact combine (Nat.cast_pos.mpr ha) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr ((card_le_card hs).trans_eq (card_range _)))
    (interval_error _ _ ha hs) (length_error _ _ hL)

private theorem sum_budget (B : ℕ) :
    ∑ a ∈ Icc 1 B, ((a : ℝ) + 1) = errors B := by
  induction B with
  | zero => simp [errors]
  | succ B ih =>
    rw [sum_Icc_succ_top (by omega), ih, errors, errors, Nat.cast_succ]
    ring

/-- A total over families, counted with multiplicity. -/
theorem family_sum_error {m : ℕ} {L : ℝ} (hm : m % 2 = 1) (hL : 0 < L) :
    |(∑ a ∈ Icc 1 (offsetLimit L), ((family m (cutoff m L) a).card : ℝ)) -
      totalMain m L| ≤ errors (offsetLimit L) := by
  rw [totalMain, ← sum_sub_distrib, ← sum_budget]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun _ ha => family_error hm (mem_Icc.mp ha).1 hL)

private theorem covers (m d : ℕ) {L : ℝ} (hd : 0 < d) (hL : 0 < L) :
    m ^ 2 ≤ d * (⌈1 / ((d : ℝ) * L)⌉₊ - 1 + 1) * cutoff m L := by
  have hp : 0 < (d : ℝ) * L := mul_pos (Nat.cast_pos.mpr hd) hL
  let n := ⌈1 / ((d : ℝ) * L)⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (one_div_pos.mpr hp)
  have h₁ : 1 ≤ (n : ℝ) * (d * L) := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h₂ : L * (m : ℝ) ^ 2 ≤ cutoff m L := Nat.le_ceil _
  rw [Nat.sub_add_cancel hn]
  exact_mod_cast (show (m : ℝ) ^ 2 ≤ (d : ℝ) * n * cutoff m L by
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (m : ℝ)),
      mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ d * n)])

private theorem split_odd {m : ℕ} (h : ∀ p, p.Prime → p ∣ m → p % 4 = 1) :
    m % 2 = 1 :=
  have h' : ¬2 ∣ m := fun hd => by have := h 2 Nat.prime_two hd; omega
  by omega

private theorem combine_total {S C F P : ℕ} {T E : ℝ}
    (hs : |(S : ℝ) - T| ≤ E) (hf : F ≤ S + C) (hg : S ≤ F + P) :
    |(F : ℝ) - T| ≤ E + C + P :=
  have h₁ : (F : ℝ) ≤ (S : ℝ) + C := by exact_mod_cast hf
  have h₂ : (S : ℝ) ≤ (F : ℝ) + P := by exact_mod_cast hg
  abs_le.mpr ⟨by linarith [(abs_le.mp hs).1, Nat.cast_nonneg (α := ℝ) C],
    by linarith [(abs_le.mp hs).2, Nat.cast_nonneg (α := ℝ) P]⟩

/-- An explicit error for the count of distinct exceptions to the divisor identity. -/
theorem distinct_error {m h : ℕ} {L : ℝ} (hL : 0 < L)
    (hp : ∀ p, p.Prime → p ∣ m → p % 4 = 1)
    (hh : 0 < h) (hg : offsetLimit L * h ^ 3 < m) :
    |(failures m L : ℝ) - totalMain m L| ≤
      errors (offsetLimit L) + squareLimit L +
        ((offsetLimit L ^ 2 * (2 * (m / h + 1)) : ℕ) : ℝ) := by
  have hcut : m ^ 2 ≤ 4 * (offsetLimit L + 1) * cutoff m L :=
    by simpa only [offsetLimit, Nat.cast_ofNat] using covers m 4 (by decide) hL
  have haxis : m ^ 2 ≤ 2 * (squareLimit L + 1) * cutoff m L :=
    by simpa only [squareLimit, Nat.cast_ofNat] using covers m 2 (by decide) hL
  have ho := split_odd hp
  have he := exceptional_height_count m _ _ _ h (by omega) hp hcut haxis hh hg
  have hs : (∑ a ∈ Icc 1 (offsetLimit L), (family m (cutoff m L) a).card) =
      ∑ a ∈ Icc 1 (offsetLimit L), ((Icc 1 (m / 2)).filter fun t =>
        a ∣ t * (m - t) ∧ a * (cutoff m L + a) ≤ t * (m - t)).card :=
    sum_congr rfl fun a ha => offsetHeights_card m _ a ho (mem_Icc.mp ha).1
  have ht := family_sum_error ho hL
  rw [← Nat.cast_sum, hs] at ht
  exact combine_total ht he.1 he.2

private theorem le_cube (n : ℕ) (hn : 0 < n) : n ≤ n ^ 3 :=
  (pow_one n).symm.le.trans (Nat.pow_le_pow_right hn (by decide : 1 ≤ 3))

private theorem block_size {B m : ℕ} (hm : B + 1 < m) :
    ∃ h : ℕ, 0 < h ∧ B * h ^ 3 < m ∧ (m / h + 1) ^ 3 ≤ 64 * (B + 1) * m ^ 2 :=
  let D := B + 1
  have hd : 0 < D := Nat.succ_pos _
  have hex : ∃ k : ℕ, m ≤ D * (k + 1) ^ 3 :=
    ⟨m, (Nat.le_succ m).trans ((le_cube _ (Nat.succ_pos _)).trans
      (Nat.le_mul_of_pos_left _ hd))⟩
  let h := Nat.find hex
  have hh : 0 < h := (Nat.find_pos hex).mpr (by simpa [D] using hm)
  have hs : D * h ^ 3 < m :=
    have hx : ¬ m ≤ D * (h - 1 + 1) ^ 3 :=
      Nat.find_min hex (by omega : h - 1 < h)
    lt_of_not_ge (by rwa [Nat.sub_add_cancel hh] at hx)
  have hgap := (Nat.mul_le_mul_right (h ^ 3) (Nat.le_succ B)).trans_lt hs
  have hbig : m ≤ D * (2 * h) ^ 3 :=
    (Nat.find_spec hex).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by omega : h + 1 ≤ 2 * h) _))
  have hle : h ≤ m :=
    (le_cube h hh).trans ((Nat.le_mul_of_pos_left _ hd).trans hs.le)
  let x := m / h + 1
  have hx : x * h ≤ 2 * m :=
    calc
      _ = m / h * h + h := by rw [show x = m / h + 1 from rfl, add_mul, one_mul]
      _ ≤ m + m := Nat.add_le_add (Nat.div_mul_le_self _ _) hle
      _ = _ := (two_mul _).symm
  have hc : x ^ 3 * m ≤ 64 * D * m ^ 2 * m :=
    calc
      _ ≤ x ^ 3 * (D * (2 * h) ^ 3) := Nat.mul_le_mul_left _ hbig
      _ = 8 * D * (x * h) ^ 3 := by ring
      _ ≤ 8 * D * (2 * m) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
      _ = _ := by ring
  ⟨h, hh, hgap, Nat.le_of_mul_le_mul_right hc (hd.trans hm)⟩

private theorem cube_bound {B C m x : ℕ} {z : ℝ} (hz : 0 ≤ z) (hx : 1 ≤ x)
    (hc : x ^ 3 ≤ 64 * (B + 1) * m ^ 2)
    (he : z ≤ errors B + C + ((B ^ 2 * (2 * x) : ℕ) : ℝ)) :
    z ^ 3 ≤ 64 * ((B : ℝ) + 1) * (errors B + C + 2 * (B : ℝ) ^ 2) ^ 3 * m ^ 2 :=
  let A : ℝ := errors B + C + 2 * (B : ℝ) ^ 2
  have hA : 0 ≤ A := by unfold A errors; positivity
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hc' : (x : ℝ) ^ 3 ≤ 64 * ((B : ℝ) + 1) * m ^ 2 := by exact_mod_cast hc
  have hsum : 0 ≤ errors B + C := by unfold errors; positivity
  have ht : z ≤ A * x :=
    calc
      _ ≤ _ := he
      _ = errors B + C + 2 * (B : ℝ) ^ 2 * x := by
        push_cast
        ring
      _ ≤ (errors B + C) * x + 2 * (B : ℝ) ^ 2 * x :=
        add_le_add_left (le_mul_of_one_le_right hsum hx') _
      _ = _ := (add_mul _ _ _).symm
  calc
    _ ≤ (A * x) ^ 3 := pow_le_pow_left₀ hz ht _
    _ = A ^ 3 * (x : ℝ) ^ 3 := mul_pow _ _ _
    _ ≤ A ^ 3 * (64 * ((B : ℝ) + 1) * m ^ 2) :=
      mul_le_mul_of_nonneg_left hc' (pow_nonneg hA _)
    _ = _ := by unfold A; ring

/-- A bound free of auxiliary block parameters, equivalent to an effective
    O(m^(2/3)) estimate at each fixed positive cutoff. -/
theorem distinct_cube {m : ℕ} {L : ℝ} (hL : 0 < L)
    (hp : ∀ p, p.Prime → p ∣ m → p % 4 = 1) (hm : offsetLimit L + 1 < m) :
    |(failures m L : ℝ) - totalMain m L| ^ 3 ≤ cubeConstant L * (m : ℝ) ^ 2 :=
  (block_size hm).elim fun _ ⟨hh, hg, hc⟩ =>
    cube_bound (abs_nonneg _) (Nat.succ_pos _) hc (distinct_error hL hp hh hg)

/-- The normalized error goes to zero, with the local factors allowed to vary. -/
theorem relative_error {L ε : ℝ} (hL : 0 < L) (he : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → (∀ p, p.Prime → p ∣ m → p % 4 = 1) →
      |(failures m L : ℝ) - totalMain m L| ≤ ε * m :=
  let N := ⌈cubeConstant L / ε ^ 3⌉₊
  ⟨offsetLimit L + 2 + N, fun m hm hp =>
    have hm' : offsetLimit L + 1 < m := by omega
    have hd : cubeConstant L / ε ^ 3 ≤ m :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega : N ≤ m))
    have hc : cubeConstant L ≤ m * ε ^ 3 := (div_le_iff₀ (pow_pos he _)).mp hd
    le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) <|
      calc
        _ ≤ _ := distinct_cube hL hp hm'
        _ ≤ (m * ε ^ 3) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hc (sq_nonneg _)
        _ = _ := by ring⟩

private theorem prime_five : Nat.Prime 5 := by decide
private theorem prime_thirteen : Nat.Prime 13 := by decide

private theorem split_power {p : ℕ} (hp : Nat.Prime p) (hp' : p % 4 = 1) (j : ℕ) :
    ∀ q, q.Prime → q ∣ p ^ j → q % 4 = 1 :=
  fun _ hq hd => (congrArg (fun t : ℕ => t % 4)
    (Nat.prime_eq_prime_of_dvd_pow hq hp hd)).trans hp'

private theorem first_four {a p : ℕ} (ha : a ≤ 4)
    (pp : p.Prime) (hp : 5 ≤ p) (j : ℕ) :
    weight (p ^ j) a = weight 1 a :=
  prod_congr rfl fun q hq =>
    have h : q ≤ 4 := (Nat.le_of_mem_primeFactors hq).trans ha
    have he : (p ^ j).factorization q = (1 : ℕ).factorization q :=
      (congrArg (fun f : ℕ →₀ ℕ => f q) pp.factorization_pow).trans
        ((Finsupp.single_eq_of_ne (by omega : q ≠ p)).trans
          (by simp : 0 = (1 : ℕ).factorization q))
    by rw [he]

private theorem fifth_13 (j : ℕ) : weight (13 ^ j) 5 = 2 := by
  rw [weight, prime_five.primeFactors, prod_singleton, prime_five.factorization_self,
    prime_thirteen.factorization_pow, Finsupp.single_eq_of_ne (by decide : 5 ≠ 13)]
  norm_num

private theorem fifth_5 {j : ℕ} (hj : 0 < j) : weight (5 ^ j) 5 = 1 := by
  rw [weight, prime_five.primeFactors, prod_singleton, prime_five.factorization_self,
    Nat.factorization_pow_self prime_five, ite_eq_left (by omega : 1 ≤ 2 * j)]
  norm_num

private theorem offset_five {L : ℝ} (hl : 1 / 24 ≤ L) (hu : L < 1 / 20) :
    offsetLimit L = 5 :=
  have hL : 0 < 4 * L := by linarith
  have h₁ : 5 < ⌈1 / (4 * L)⌉₊ :=
    Nat.lt_ceil.mpr ((lt_div_iff₀ hL).mpr (by norm_num; linarith))
  have h₂ : ⌈1 / (4 * L)⌉₊ ≤ 6 :=
    Nat.ceil_le.mpr ((div_le_iff₀ hL).mpr (by norm_num; linarith))
  show ⌈1 / (4 * L)⌉₊ - 1 = 5 from by omega

private theorem main_at_power {L : ℝ} {p j c : ℕ}
    (hL : offsetLimit L = 5) (hp : p.Prime) (hp' : 5 ≤ p) (hc : weight (p ^ j) 5 = c) :
    totalMain (p ^ j) L = limitValue L c * ((p ^ j : ℕ) : ℝ) := by
  have h₁ : ∑ a ∈ Icc 1 4, mainTerm (p ^ j) a L =
      ∑ a ∈ Icc 1 4, mainTerm 1 a L * ((p ^ j : ℕ) : ℝ) :=
    sum_congr rfl fun a ha => by
      rw [mainTerm, mainTerm, first_four (mem_Icc.mp ha).2 hp hp' j, Nat.cast_one]
      ring
  have h20 : 1 - 4 * ((5 : ℕ) : ℝ) * L = 1 - 20 * L := by norm_num
  rw [totalMain, hL, sum_Icc_succ_top (by decide : 1 ≤ 4 + 1), h₁,
    limitValue, add_mul, sum_mul, mainTerm, hc, h20]
  ring

private theorem norm_error {m : ℕ} {L c ε : ℝ} (hm : 0 < m)
    (h₁ : totalMain m L = c * m) (h₂ : |(failures m L : ℝ) - totalMain m L| ≤ ε * m) :
    |normalized m L - c| ≤ ε :=
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  calc
    _ = |((failures m L : ℝ) - totalMain m L) / m| := by
      rw [h₁, sub_div, mul_div_cancel_right₀ _ hm'.ne', normalized]
    _ = |(failures m L : ℝ) - totalMain m L| / m := by rw [abs_div, abs_of_pos hm']
    _ ≤ _ := (div_le_iff₀ hm').mpr h₂

/-- The two sequences of genuine failure counts have distinct normalized limits. -/
theorem two_limits {L : ℝ} (hl : 1 / 24 ≤ L) (hu : L < 1 / 20) :
    0 < Real.sqrt (1 - 20 * L) / 10 ∧
    limitValue L 2 - limitValue L 1 = Real.sqrt (1 - 20 * L) / 10 ∧
    ∀ ε : ℝ, 0 < ε → ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      |normalized (13 ^ j) L - limitValue L 2| ≤ ε ∧
      |normalized (5 ^ j) L - limitValue L 1| ≤ ε :=
  have hL : 0 < L := by linarith
  have hB := offset_five hl hu
  have hpos : 0 < 1 - 20 * L := by linarith
  ⟨div_pos (Real.sqrt_pos.2 hpos) (by norm_num), by unfold limitValue; ring,
    fun ε he => (relative_error hL he).elim fun M hM =>
      ⟨M + 1, fun j hj =>
        have hj' : 0 < j := by omega
        have ht {p c : ℕ} (hp : p.Prime) (hp' : 5 ≤ p) (hmod : p % 4 = 1)
            (hc : weight (p ^ j) 5 = c) :
            |normalized (p ^ j) L - limitValue L c| ≤ ε :=
          have hm : j < p ^ j := Nat.lt_pow_self hp.one_lt
          norm_error (pow_pos hp.pos _) (main_at_power hB hp hp' hc)
            (hM _ (by omega) (split_power hp hmod j))
        ⟨by simpa only [Nat.cast_ofNat] using
            ht prime_thirteen (by decide) (by decide) (fifth_13 j),
          by simpa only [Nat.cast_one] using
            ht prime_five (by decide) (by decide) (fifth_5 hj')⟩⟩⟩

end Mo516332.General
end
