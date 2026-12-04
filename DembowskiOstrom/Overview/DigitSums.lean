module

public import Mathlib.Data.Nat.Digits.Lemmas
public import DembowskiOstrom.Basic.Exponents

@[expose] public section

/-!
# Elementary identities for digit sums modulo `p^n - 1`

Write-up: `overview.tex`, Section "Admissible exponents": equation `eq:rot`
(rotation and complement), and the equivalence of (A3) with `eq:upper` under (A2)
(paragraph after `prop:reduction`).

The proofs work with base-`b` digit sums of natural numbers:
`digits_sum_add_mul_of_lt` (`s(a + b c) = a + s(c)` for `a < b`),
`digits_sum_add_pow_mul_of_lt` (`s(a + b^k c) = s(a) + s(c)` for `a < b^k`) and
`digits_sum_pow_sub_one_sub_add` (`s(b^k - 1 - v) + s(v) = k (b - 1)` for `v < b^k`).
-/

namespace DembowskiOstrom

variable {p n : ℕ}

/-- **Digit sum, one digit split off** (write-up: `eq:rot`).  For `a < b`,
`s_b(a + b c) = a + s_b(c)`. -/
theorem digits_sum_add_mul_of_lt {b : ℕ} (hb : 2 ≤ b) {a : ℕ} (ha : a < b) (c : ℕ) :
    (Nat.digits b (a + b * c)).sum = a + (Nat.digits b c).sum := by
  by_cases h0 : a = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := h0
    simp
  · have hxy : a ≠ 0 ∨ c ≠ 0 := by tauto
    rw [Nat.digits_add b (by omega) a c ha hxy, List.sum_cons]

/-- **Digit sum of a single digit** (write-up: `eq:rot`).  For `a < b`, `s_b(a) = a`. -/
theorem digits_sum_of_lt {b : ℕ} (hb : 2 ≤ b) {a : ℕ} (ha : a < b) :
    (Nat.digits b a).sum = a := by
  simpa using digits_sum_add_mul_of_lt hb ha 0

/-- **Digit sum, splitting off the lowest digit** (write-up: `eq:rot`).
`s_b(v) = (v mod b) + s_b(⌊v/b⌋)`. -/
theorem digits_sum_eq_mod_add {b : ℕ} (hb : 2 ≤ b) (v : ℕ) :
    (Nat.digits b v).sum = v % b + (Nat.digits b (v / b)).sum := by
  conv_lhs => rw [← Nat.mod_add_div v b]
  exact digits_sum_add_mul_of_lt hb (Nat.mod_lt _ (by omega)) _

/-- **Digit sum, splitting off the lowest `k` digits** (write-up: `eq:rot`).
For `a < b^k`, `s_b(a + b^k c) = s_b(a) + s_b(c)`. -/
theorem digits_sum_add_pow_mul_of_lt {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {a : ℕ} (ha : a < b ^ k)
    (c : ℕ) :
    (Nat.digits b (a + b ^ k * c)).sum = (Nat.digits b a).sum + (Nat.digits b c).sum := by
  induction k generalizing a with
  | zero =>
      obtain rfl : a = 0 := by simpa using ha
      simp
  | succ k ih =>
      have h1 : a % b < b := Nat.mod_lt _ (by omega)
      have h2 : a / b < b ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact ha
      have hsplit : a + b ^ (k + 1) * c = a % b + b * (a / b + b ^ k * c) := by
        rw [pow_succ, mul_add, ← add_assoc, Nat.mod_add_div]
        ring
      rw [hsplit, digits_sum_add_mul_of_lt hb h1, ih h2, digits_sum_eq_mod_add hb a]
      ring

/-- **Complementary digits** (write-up: `eq:rot`, second part).  For `v < b^k`, the
digits of `b^k - 1 - v` are `b - 1` minus those of `v`, so
`s_b(b^k - 1 - v) + s_b(v) = k (b - 1)`. -/
theorem digits_sum_pow_sub_one_sub_add {b : ℕ} (hb : 2 ≤ b) (k : ℕ) {v : ℕ}
    (hv : v < b ^ k) :
    (Nat.digits b (b ^ k - 1 - v)).sum + (Nat.digits b v).sum = k * (b - 1) := by
  induction k generalizing v with
  | zero =>
      obtain rfl : v = 0 := by simpa using hv
      simp
  | succ k ih =>
      have h1 : v % b < b := Nat.mod_lt _ (by omega)
      have h2 : v / b < b ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega), ← pow_succ]
        exact hv
      have hmod := Nat.mod_add_div v b
      have hpow : b ^ (k + 1) = b * b ^ k := pow_succ' b k
      have hT : b * (b ^ k - 1 - v / b) + b * (v / b) + b = b * b ^ k := by
        have e : (b ^ k - 1 - v / b) + v / b + 1 = b ^ k := by omega
        calc b * (b ^ k - 1 - v / b) + b * (v / b) + b
            = b * ((b ^ k - 1 - v / b) + v / b + 1) := by ring
          _ = b * b ^ k := by rw [e]
      have hsplit : b ^ (k + 1) - 1 - v = (b - 1 - v % b) + b * (b ^ k - 1 - v / b) := by
        rw [hpow]
        omega
      have ih' := ih h2
      rw [hsplit, digits_sum_add_mul_of_lt hb (by omega), digits_sum_eq_mod_add hb v,
        Nat.succ_mul]
      omega

/-- **The digit sum of `N - v`** (write-up: `eq:rot`).  In `ℤ/(p^n-1)ℤ`, `p ≥ 2`, `n ≥ 1`:
`N_n > 0`. -/
theorem pow_sub_one_pos (hp : 2 ≤ p) (hn : 0 < n) : 0 < p ^ n - 1 := by
  have : 1 < p ^ n := Nat.one_lt_pow hn.ne' (by omega)
  omega

/-- `w(pz) = w(z)` (write-up: `eq:rot`, first part): multiplication by `p`
rotates the base-`p` digits of `⟨z⟩` cyclically. -/
theorem digitSum_p_mul (hp : 2 ≤ p) (hn : 0 < n) (z : ZMod (p ^ n - 1)) :
    digitSum p n ((p : ZMod (p ^ n - 1)) * z) = digitSum p n z := by
  have hN := pow_sub_one_pos hp hn
  have : NeZero (p ^ n - 1) := ⟨hN.ne'⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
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
  -- the rotated representative `w = q + p r`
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
  unfold digitSum
  rw [hval, ← hvdef, digits_sum_add_mul_of_lt hp hqlt, ← hvqr,
    digits_sum_add_pow_mul_of_lt hp k hrlt, digits_sum_of_lt hp hqlt]
  ring

/-- `w(-z) = n(p-1) - w(z)` for `z ≠ 0` (write-up: `eq:rot`, second part). -/
theorem digitSum_neg (hp : 2 ≤ p) (hn : 0 < n) {z : ZMod (p ^ n - 1)} (hz : z ≠ 0) :
    digitSum p n (-z) + digitSum p n z = n * (p - 1) := by
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos hp hn).ne'⟩
  have : NeZero z := ⟨hz⟩
  have hvlt : z.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt z) (Nat.sub_le _ _)
  unfold digitSum
  rw [ZMod.val_neg_of_ne_zero]
  exact digits_sum_pow_sub_one_sub_add hp n hvlt

/-- `w(z) ≤ n(p-1)`. -/
theorem digitSum_le (hp : 2 ≤ p) (hn : 0 < n) (z : ZMod (p ^ n - 1)) :
    digitSum p n z ≤ n * (p - 1) := by
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos hp hn).ne'⟩
  have hvlt : z.val < p ^ n := lt_of_lt_of_le (ZMod.val_lt z) (Nat.sub_le _ _)
  have h := digits_sum_pow_sub_one_sub_add hp n hvlt
  unfold digitSum
  omega

/-- `w(z) = 0 ↔ z = 0`. -/
theorem digitSum_eq_zero_iff (z : ZMod (p ^ n - 1)) :
    digitSum p n z = 0 ↔ z = 0 := by
  rw [← ZMod.val_eq_zero z]
  unfold digitSum
  constructor
  · intro h
    by_contra hv
    have hne : Nat.digits p z.val ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hv
    have hlast := Nat.getLast_digit_ne_zero p hv
    have hmem := List.getLast_mem hne
    exact hlast ((List.sum_eq_zero_iff.mp h) _ hmem)
  · intro h
    rw [h, Nat.digits_zero, List.sum_nil]

/-- Under (A2), (A3) is equivalent to the upper bound `eq:upper`
(write-up: paragraph after `prop:reduction`).  For `dz ≠ 0` the two inequalities are
equivalent by `eq:rot`; by (A2), `dz = 0` with `z ≠ 0` forces `2z = 0`, i.e. `-z = z`,
and then `2 w(z) = n(p-1)`.  (Oddness of `p` is not needed.) -/
theorem satisfiesA3_iff_satisfiesUpperBound (hp : 3 ≤ p) (_hp2 : Odd p) (hn : 0 < n)
    {d : ZMod (p ^ n - 1)} (h2 : SatisfiesA2 p n d) :
    SatisfiesA3 p n d ↔ SatisfiesUpperBound p n d := by
  have hp2' : 2 ≤ p := by omega
  have : NeZero (p ^ n - 1) := ⟨(pow_sub_one_pos hp2' hn).ne'⟩
  -- under (A2), `d z = 0` implies `2 z = 0`
  have htwo : ∀ z : ZMod (p ^ n - 1), d * z = 0 → z + z = 0 := by
    intro z hz
    have hg := Nat.gcd_eq_gcd_ab d.val (p ^ n - 1)
    rw [h2] at hg
    have hcast : ((2 : ℕ) : ZMod (p ^ n - 1)) =
        d * ((Nat.gcdA d.val (p ^ n - 1) : ℤ) : ZMod (p ^ n - 1)) := by
      have := congrArg (fun t : ℤ ↦ (t : ZMod (p ^ n - 1))) hg
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero, ZMod.natCast_zmod_val] using this
    calc z + z = ((2 : ℕ) : ZMod (p ^ n - 1)) * z := by push_cast; ring
      _ = d * ((Nat.gcdA d.val (p ^ n - 1) : ℤ) : ZMod (p ^ n - 1)) * z := by rw [hcast]
      _ = 0 := by rw [mul_comm d, mul_assoc, hz, mul_zero]
  constructor
  · intro h3 z
    by_cases hz : z = 0
    · simp [hz, digitSum]
    by_cases hdz : d * z = 0
    · rw [hdz]
      simp [digitSum]
    · have h := h3 z hz
      have hneg := digitSum_neg hp2' hn hdz
      generalize n * (p - 1) = M at *
      omega
  · intro hu z hz
    have h := hu z
    by_cases hdz : d * z = 0
    · have hzz := htwo z hdz
      have hnegz : -z = z := by rw [neg_eq_iff_add_eq_zero]; exact hzz
      have hneg := digitSum_neg hp2' hn hz
      rw [hnegz] at hneg
      rw [hdz, neg_zero]
      simp only [digitSum, ZMod.val_zero, Nat.digits_zero, List.sum_nil, add_zero]
      change n * (p - 1) ≤ 2 * digitSum p n z
      omega
    · have hneg := digitSum_neg hp2' hn hdz
      generalize n * (p - 1) = M at *
      omega

/-- An admissible exponent satisfies `eq:upper`. -/
theorem IsAdmissible.satisfiesUpperBound (hp : 3 ≤ p) (hp2 : Odd p) (hn : 0 < n)
    {d : ZMod (p ^ n - 1)} (hd : IsAdmissible p n d) : SatisfiesUpperBound p n d :=
  (satisfiesA3_iff_satisfiesUpperBound hp hp2 hn hd.a2).1 hd.a3

end DembowskiOstrom
