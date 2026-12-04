module

public import DembowskiOstrom.Configurations.Cyclic
public import DembowskiOstrom.Configurations.Digits

@[expose] public section

/-!
# The digits of `x_n(z)`

Write-up: `digits.tex`, `lem:units`(c); the base-`p` digits `z_i` of `⟨z⟩` and their
cyclic rotation under multiplication by `p` are from `overview.tex`, Section
"Admissible exponents" (`sec:admissible`, paragraph before `eq:rot`).

`residueDigit p n z i` is the digit `z_i` of `⟨z⟩` at the place `i ∈ ℤ/nℤ`.
-/

namespace DembowskiOstrom

/-- The base-`p` digit `z_i` of the representative `⟨z⟩ ∈ {0, …, N_n - 1}` at the place
`i ∈ ℤ/nℤ` (write-up: `overview.tex`, Section "Admissible exponents":
`⟨z⟩ = ∑_{i=0}^{n-1} z_i p^i`). -/
def residueDigit (p n : ℕ) (z : ZMod (p ^ n - 1)) (i : ZMod n) : ℕ :=
  z.val / p ^ i.val % p

variable {p n : ℕ}

/-- Sums over `ℤ/nℤ` of functions of the representative `⟨i⟩` are sums over
`{0, …, n-1}`. -/
theorem sum_zmod_val_eq_sum_range {M : Type*} [AddCommMonoid M] [NeZero n] (f : ℕ → M) :
    ∑ i : ZMod n, f i.val = ∑ i ∈ Finset.range n, f i := by
  refine Finset.sum_nbij' (fun i ↦ i.val) (fun i ↦ (i : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro i _
    simpa using ZMod.val_lt i
  · intro i _
    simp
  · intro i _
    simp
  · intro i hi
    rw [Finset.mem_range] at hi
    simp [ZMod.val_cast_of_lt hi]
  · intro i _
    rfl

/-- The truncated base-`p` expansion: `∑_{i<m} (v / p^i mod p) p^i = v mod p^m`. -/
theorem sum_range_div_pow_mod_mul_pow (v m : ℕ) :
    ∑ i ∈ Finset.range m, v / p ^ i % p * p ^ i = v % p ^ m := by
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
      ring

/-- The digit sum through the truncated expansion: for `v < p^m`,
`(digits p v).sum = ∑_{i<m} (v / p^i mod p)`. -/
theorem digits_sum_eq_sum_range (hp : 2 ≤ p) (m : ℕ) {v : ℕ} (hv : v < p ^ m) :
    (Nat.digits p v).sum = ∑ i ∈ Finset.range m, v / p ^ i % p := by
  induction m generalizing v with
  | zero =>
      obtain rfl : v = 0 := by simpa using hv
      simp
  | succ m ih =>
      rcases Nat.eq_zero_or_pos v with rfl | hv0
      · simp
      rw [Nat.digits_def' (by omega) hv0, List.sum_cons, Finset.sum_range_succ',
        ih (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))]
      simp only [pow_zero, Nat.div_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ']

/-- The digits `z_i` are `< p`. -/
theorem residueDigit_lt (hp : 2 ≤ p) (z : ZMod (p ^ n - 1)) (i : ZMod n) :
    residueDigit p n z i < p :=
  Nat.mod_lt _ (by omega)

/-- **Multiplication by `p` on representatives** (write-up: overview.tex, paragraph before
`eq:rot`).  For `n = k + 1`, `v = ⟨z⟩ = r + p^k q` with `q < p`, `r < p^k`:
`⟨pz⟩ = q + p r` and `p v = ⟨pz⟩ + N_n q`. -/
theorem val_p_mul_eq (hp : 2 ≤ p) {k : ℕ} (z : ZMod (p ^ (k + 1) - 1)) :
    ((p : ZMod (p ^ (k + 1) - 1)) * z).val = z.val / p ^ k + p * (z.val % p ^ k) ∧
      p * z.val = ((p : ZMod (p ^ (k + 1) - 1)) * z).val + (p ^ (k + 1) - 1) * (z.val / p ^ k) := by
  have : NeZero (p ^ (k + 1) - 1) := ⟨(pow_sub_one_pos_of_neZero (n := k + 1) hp).ne'⟩
  set v := z.val with hvdef
  have hvlt : v < p ^ (k + 1) - 1 := ZMod.val_lt z
  have hpow : p ^ (k + 1) = p * p ^ k := pow_succ' p k
  have hpk : 0 < p ^ k := pow_pos (by omega) k
  set q := v / p ^ k with hq
  set r := v % p ^ k with hr
  have hvqr : r + p ^ k * q = v := Nat.mod_add_div v (p ^ k)
  have hrlt : r < p ^ k := Nat.mod_lt _ hpk
  have hqlt : q < p := by
    rw [hq, Nat.div_lt_iff_lt_mul hpk]
    have : p ^ k * p = p ^ (k + 1) := (pow_succ p k).symm
    omega
  have hw : p * v = (q + p * r) + (p ^ (k + 1) - 1) * q := by
    have h1 : (p ^ (k + 1) - 1) * q + q = p ^ (k + 1) * q := by
      have : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left q (by omega))]
    have h2 : p * v = p * r + p ^ (k + 1) * q := by
      rw [← hvqr, hpow]
      ring
    omega
  have hwlt : q + p * r < p ^ (k + 1) - 1 := by
    have hr1 : r ≤ p ^ k - 1 := by omega
    have hq1 : q ≤ p - 1 := by omega
    have hpr : p * r ≤ p * (p ^ k - 1) := Nat.mul_le_mul_left p hr1
    have hpr' : p * (p ^ k - 1) = p * p ^ k - p := by rw [Nat.mul_sub, mul_one]
    rcases lt_or_eq_of_le hr1 with hr2 | hr2
    · have : p * r + p ≤ p * (p ^ k - 1) := by
        have := Nat.mul_le_mul_left p (show r + 1 ≤ p ^ k - 1 by omega)
        rw [mul_add, mul_one] at this
        exact this
      omega
    · rcases lt_or_eq_of_le hq1 with hq2 | hq2
      · rw [hr2, hpr', ← hpow]
        have : p ≤ p * p ^ k := Nat.le_mul_of_pos_right p hpk
        omega
      · exfalso
        have : v = p ^ (k + 1) - 1 := by
          rw [← hvqr, hr2, hq2, hpow]
          have : p ^ k * (p - 1) = p * p ^ k - p ^ k := by rw [Nat.mul_sub, mul_one, mul_comm]
          have hle : p ^ k ≤ p * p ^ k := Nat.le_mul_of_pos_left _ (by omega)
          omega
        omega
  have hval : ((p : ZMod (p ^ (k + 1) - 1)) * z).val = q + p * r := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, ← hvdef, hw,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hwlt]
  exact ⟨hval, by rw [hval]; exact hw⟩

/-- **Base-`p` expansion of `⟨z⟩`** (write-up: overview.tex, Section "Admissible
exponents"): `⟨z⟩ = ∑_{i ∈ ℤ/nℤ} z_i p^{⟨i⟩}`. -/
theorem val_eq_sum_residueDigit (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    z.val = ∑ i : ZMod n, residueDigit p n z i * p ^ i.val := by
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos_of_neZero (n := n) hp).ne'⟩
  have hlt : z.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt z) (Nat.sub_le _ _)
  unfold residueDigit
  rw [sum_zmod_val_eq_sum_range (fun i ↦ z.val / p ^ i % p * p ^ i),
    sum_range_div_pow_mod_mul_pow, Nat.mod_eq_of_lt hlt]

/-- **`w_n(z)` is the sum of the digits `z_i`** (write-up: overview.tex, definition of
`w_n`): links `residueDigit` with `digitSum` (defined through `Nat.digits`). -/
theorem sum_residueDigit (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    ∑ i : ZMod n, residueDigit p n z i = digitSum p n z := by
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos_of_neZero (n := n) hp).ne'⟩
  have hlt : z.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt z) (Nat.sub_le _ _)
  unfold residueDigit digitSum
  rw [sum_zmod_val_eq_sum_range (fun i ↦ z.val / p ^ i % p), digits_sum_eq_sum_range hp n hlt]

/-- **Multiplication by `p` rotates the digits** (write-up: overview.tex, paragraph before
`eq:rot`; used in the proof of `lem:units`(c)): the digit of `⟨pz⟩` at `i` is
`z_{i-1}`. -/
theorem residueDigit_p_mul (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) (i : ZMod n) :
    residueDigit p n ((p : ZMod (p ^ n - 1)) * z) i = residueDigit p n z (i - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have : NeZero (p ^ (k + 1) - 1) := ⟨(pow_sub_one_pos_of_neZero (n := k + 1) hp).ne'⟩
  obtain ⟨hval, -⟩ := val_p_mul_eq hp z
  have hpk : 0 < p ^ k := pow_pos (by omega) k
  have hqlt : z.val / p ^ k < p := by
    rw [Nat.div_lt_iff_lt_mul hpk, mul_comm, ← pow_succ]
    exact lt_of_lt_of_le (ZMod.val_lt z) (Nat.sub_le _ _)
  unfold residueDigit
  rw [hval]
  have hi : i = ((i.val : ℕ) : ZMod (k + 1)) := (ZMod.natCast_zmod_val i).symm
  rcases Nat.eq_zero_or_pos i.val with h0 | hpos
  · have hi0 : i = 0 := by rw [hi, h0, Nat.cast_zero]
    have hm : (i - 1).val = k := by
      rw [hi0, zero_sub]
      exact ZMod.val_neg_one k
    rw [hm, h0, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hqlt]
  · obtain ⟨j, hj⟩ : ∃ j, i.val = j + 1 := ⟨i.val - 1, by omega⟩
    have hjk : j < k := by have := ZMod.val_lt i; omega
    have hm : (i - 1).val = j := by
      rw [hi, hj, Nat.cast_succ, add_sub_cancel_right]
      exact ZMod.val_cast_of_lt (by omega)
    rw [hm, hj, pow_succ' p j, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hqlt, zero_add]
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z.val,
      Nat.mod_mod_of_dvd _ (by rw [← pow_succ]; exact pow_dvd_pow p (by omega))]

/-- **Multiplication by `p^m` rotates the digits by `m`**: the digit of `⟨p^m z⟩` at `i`
is `z_{i-m}`. -/
theorem residueDigit_pow_mul (hp : 2 ≤ p) [NeZero n] (m : ℕ) (z : ZMod (p ^ n - 1))
    (i : ZMod n) :
    residueDigit p n ((p : ZMod (p ^ n - 1)) ^ m * z) i = residueDigit p n z (i - m) := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
      rw [pow_succ', mul_assoc, residueDigit_p_mul hp, ih, Nat.cast_succ, sub_sub, add_comm]

/-- The digit of `⟨p^{⟨g⟩} z⟩` at `-1` is `z_{-1-g}`. -/
theorem residueDigit_neg_one_pow_mul (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1))
    (g : ZMod n) :
    residueDigit p n ((p : ZMod (p ^ n - 1)) ^ g.val * z) (-1) = residueDigit p n z (-1 - g) := by
  rw [residueDigit_pow_mul hp, ZMod.natCast_zmod_val]

/-- The digit `D_g(x(z))` is the leading digit of `⟨p^{⟨g⟩} z⟩` (write-up: proof of
`lem:units`(c), digits.tex): `⌊p ⟨w⟩/N_n⌋ = ⌊⟨w⟩ / p^{n-1}⌋`. -/
theorem digit_toConfig_eq_neg_one (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) (g : ZMod n) :
    digit p (toConfig p n z) g =
      (residueDigit p n ((p : ZMod (p ^ n - 1)) ^ g.val * z) (-1) : ℤ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.pos n; omega⟩
  have hN := pow_sub_one_pos_of_neZero (n := k + 1) hp
  have : NeZero (p ^ (k + 1) - 1) := ⟨hN.ne'⟩
  set w := (p : ZMod (p ^ (k + 1) - 1)) ^ g.val * z
  obtain ⟨-, hmul⟩ := val_p_mul_eq hp w
  have hpk : 0 < p ^ k := pow_pos (by omega) k
  have hqlt : w.val / p ^ k < p := by
    rw [Nat.div_lt_iff_lt_mul hpk, mul_comm, ← pow_succ]
    exact lt_of_lt_of_le (ZMod.val_lt w) (Nat.sub_le _ _)
  have hneg : (-1 : ZMod (k + 1)).val = k := ZMod.val_neg_one k
  unfold residueDigit
  rw [hneg, Nat.mod_eq_of_lt hqlt]
  unfold digit
  rw [frac_toConfig hp z g, Int.floor_eq_iff]
  have hN' : (0 : ℝ) < ((p ^ (k + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hN
  have hmulR : (p : ℝ) * (w.val : ℝ) =
      (((p : ZMod (p ^ (k + 1) - 1)) * w).val : ℝ) +
        ((p ^ (k + 1) - 1 : ℕ) : ℝ) * ((w.val / p ^ k : ℕ) : ℝ) := by
    exact_mod_cast hmul
  have hlt : (((p : ZMod (p ^ (k + 1) - 1)) * w).val : ℝ) < ((p ^ (k + 1) - 1 : ℕ) : ℝ) := by
    exact_mod_cast ZMod.val_lt _
  have e : (p : ℝ) * ((w.val : ℝ) / ((p ^ (k + 1) - 1 : ℕ) : ℝ)) =
      ((w.val / p ^ k : ℕ) : ℝ) +
        (((p : ZMod (p ^ (k + 1) - 1)) * w).val : ℝ) / ((p ^ (k + 1) - 1 : ℕ) : ℝ) := by
    rw [← mul_div_assoc, hmulR]
    field_simp
    ring
  rw [e, Int.cast_natCast]
  constructor
  · have : (0 : ℝ) ≤ (((p : ZMod (p ^ (k + 1) - 1)) * w).val : ℝ) / ((p ^ (k + 1) - 1 : ℕ) : ℝ) :=
      by positivity
    linarith
  · have : (((p : ZMod (p ^ (k + 1) - 1)) * w).val : ℝ) / ((p ^ (k + 1) - 1 : ℕ) : ℝ) < 1 :=
      (div_lt_one hN').mpr hlt
    linarith

/-- **Digits of `x(z)`** (write-up: `lem:units`(c), digits.tex):
`D_g(x(z)) = z_{-1-g}`.  Used in lifting.tex and primefactors.tex. -/
theorem digit_toConfig (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) (g : ZMod n) :
    digit p (toConfig p n z) g = (residueDigit p n z (-1 - g) : ℤ) := by
  rw [← residueDigit_neg_one_pow_mul hp, digit_toConfig_eq_neg_one hp]

/-- **Elementary configurations on the cycle** (write-up: `lem:units`(c),
digits.tex): `u^{(j)} = x(p^{-1-j})` for `j ∈ ℤ/nℤ`, where `p^{-1-j} = p^{⟨-1-j⟩}`.
Used in lifting.tex. -/
theorem elementaryConfig_eq_toConfig (hp : 2 ≤ p) [NeZero n] (j : ZMod n) :
    elementaryConfig p (1 : ZMod n) j =
      toConfig p n ((p : ZMod (p ^ n - 1)) ^ (-1 - j : ZMod n).val) := by
  classical
  by_cases hN1 : p ^ n - 1 = 1
  · -- the degenerate case `p = 2`, `n = 1`: both sides vanish
    have hn1 : n = 1 := by
      by_contra hn
      have : 2 ≤ n := by have := NeZero.pos n; omega
      have : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right (by omega) this
      have : 4 ≤ p ^ 2 := by nlinarith
      omega
    subst hn1
    have hp2 : p = 2 := by simp at hN1; omega
    subst hp2
    have hsub : Subsingleton (ZMod (2 ^ 1 - 1)) := by
      rw [show 2 ^ 1 - 1 = 1 by norm_num]
      infer_instance
    funext g
    have hz : ∀ y : ZMod (2 ^ 1 - 1), toConfig 2 1 y = 0 := fun y ↦ by
      rw [Subsingleton.elim y 0, toConfig_zero]
    rw [hz]
    have hg : ∀ g' : ZMod 1, g' = j := fun g' ↦ Subsingleton.elim _ _
    unfold elementaryConfig value valueAt
    rw [Pi.zero_apply, tsum_congr (g := fun k : ℕ ↦ (1 : ℝ) * (((2 : ℕ) : ℝ) ^ (k + 1))⁻¹) ?_,
      (hasSum_mul_inv_pow_succ (le_refl 2) 1).tsum_eq,
      show (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = ((1 : ℕ) : ℝ) by norm_num, coe_natCast_unitAddCircle]
    intro k
    dsimp only
    split_ifs with h
    · simp
    · exact absurd (hg _) h
  · have hN := pow_sub_one_pos_of_neZero (n := n) hp
    have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
    have hone : (1 : ZMod (p ^ n - 1)).val = 1 := ZMod.val_one'' hN1
    have hx := toConfig_mem_configurations hp ((p : ZMod (p ^ n - 1)) ^ (-1 - j : ZMod n).val)
    rw [← value_digit hp hx]
    unfold elementaryConfig
    congr 1
    funext g
    rw [digit_toConfig hp, ← mul_one ((p : ZMod (p ^ n - 1)) ^ (-1 - j : ZMod n).val),
      residueDigit_pow_mul hp, ZMod.natCast_zmod_val]
    unfold residueDigit
    rw [hone]
    have e : -1 - g - (-1 - j) = j - g := by ring
    rw [e]
    by_cases hgj : g = j
    · subst hgj
      simp [Nat.mod_eq_of_lt (show 1 < p by omega)]
    · have hv : (j - g).val ≠ 0 := by
        rw [Ne, ZMod.val_eq_zero, sub_eq_zero]
        exact Ne.symm hgj
      rw [ite_eq_right hgj, Nat.div_eq_of_lt (Nat.one_lt_pow hv (by omega))]
      simp

end DembowskiOstrom
