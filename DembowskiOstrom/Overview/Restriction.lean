module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.GeomSum
public import DembowskiOstrom.Basic.Exponents
public import DembowskiOstrom.Overview.DigitSums

@[expose] public section

/-!
# Restriction to divisors and minimal counterexamples

Write-up: `overview.tex`, Section "Minimal counterexamples": `lem:restriction`
and `lem:minimal`.

For `n = h r` the map `μ : ℤ/N_hℤ → ℤ/N_nℤ` is multiplication by
`M = N_n / N_h = ∑_{i<r} p^{h i}` (`blockMultiplier`) on representatives
(`blockInflate`).  The base-`p` expansion of `M ⟨z⟩` consists of `r` copies of that of
`⟨z⟩`, so `w_n(μ z) = r w_h(z)` (`digitSum_blockInflate`), and `d μ(z) = μ(d' z)`
(`mul_blockInflate`).  These are proved here directly (rather than through `inflate`
of `Configurations/Cyclic.lean`).
-/

namespace DembowskiOstrom

/-- **The multiplier `M = N_n / N_h`** (write-up: proof of `lem:restriction`):
`M = ∑_{i<r} p^{h i}` for `n = h r`. -/
def blockMultiplier (p h r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range r, p ^ (h * i)

/-- **Recursion for `M`** (write-up: proof of `lem:restriction`):
`∑_{i<r+1} p^{hi} = 1 + p^h ∑_{i<r} p^{hi}`. -/
theorem blockMultiplier_succ (p h r : ℕ) :
    blockMultiplier p h (r + 1) = 1 + p ^ h * blockMultiplier p h r := by
  unfold blockMultiplier
  rw [Finset.sum_range_succ', Finset.mul_sum, mul_zero, pow_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_add, mul_one, pow_add, mul_comm]

/-- **`M N_h = N_n`** (write-up: proof of `lem:restriction`):
`(∑_{i<r} p^{hi}) (p^h - 1) = p^{hr} - 1`. -/
theorem blockMultiplier_mul (p h r : ℕ) (hp : 0 < p) :
    blockMultiplier p h r * (p ^ h - 1) = p ^ (h * r) - 1 := by
  induction r with
  | zero => simp [blockMultiplier]
  | succ r ih =>
      have hX : 1 ≤ p ^ h := Nat.one_le_pow _ _ hp
      have hY : 1 ≤ p ^ (h * r) := Nat.one_le_pow _ _ hp
      have hXY : p ^ (h * (r + 1)) = p ^ h * p ^ (h * r) := by
        rw [mul_add, mul_one, pow_add, mul_comm]
      have hle : p ^ h ≤ p ^ h * p ^ (h * r) := Nat.le_mul_of_pos_right _ hY
      have hsub : p ^ h * (p ^ (h * r) - 1) = p ^ h * p ^ (h * r) - p ^ h :=
        Nat.mul_sub_one _ _
      have hexp : (1 + p ^ h * blockMultiplier p h r) * (p ^ h - 1) =
          (p ^ h - 1) + p ^ h * (blockMultiplier p h r * (p ^ h - 1)) := by ring
      rw [blockMultiplier_succ, hexp, ih, hXY, hsub]
      omega

/-- **`M` is positive** for `r ≥ 1`. -/
theorem blockMultiplier_pos (p h : ℕ) {r : ℕ} (hr : 0 < r) : 0 < blockMultiplier p h r := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  rw [blockMultiplier_succ]
  omega

/-- **Digits of `M v`** (write-up: proof of `lem:restriction`).  For `v < p^h` the
base-`p` expansion of `M v` consists of `r` copies of that of `v`, so
`s_p(M v) = r s_p(v)`. -/
theorem digits_sum_blockMultiplier_mul (hp : 2 ≤ p) (h r : ℕ) {v : ℕ} (hv : v < p ^ h) :
    (Nat.digits p (blockMultiplier p h r * v)).sum = r * (Nat.digits p v).sum := by
  induction r with
  | zero => simp [blockMultiplier]
  | succ r ih =>
      rw [blockMultiplier_succ, add_mul, one_mul, mul_assoc,
        digits_sum_add_pow_mul_of_lt hp h hv, ih]
      ring

/-- **The map `μ`** (write-up: proof of `lem:restriction`):
`μ(z) = M ⟨z⟩ ∈ ℤ/N_nℤ` for `z ∈ ℤ/N_hℤ`, `n = h r`. -/
def blockInflate (p h r : ℕ) (z : ZMod (p ^ h - 1)) : ZMod (p ^ (h * r) - 1) :=
  ((blockMultiplier p h r * z.val : ℕ) : ZMod (p ^ (h * r) - 1))

/-- **The representative of `μ(z)`** (write-up: proof of `lem:restriction`):
`⟨μ(z)⟩ = M ⟨z⟩` (for `r ≥ 1`). -/
theorem val_blockInflate (hp : 2 ≤ p) {h r : ℕ} (hh : 0 < h) (hr : 0 < r)
    (z : ZMod (p ^ h - 1)) :
    (blockInflate p h r z).val = blockMultiplier p h r * z.val := by
  have hNh : 0 < p ^ h - 1 := pow_sub_one_pos hp hh
  have : NeZero (p ^ h - 1) := ⟨hNh.ne'⟩
  unfold blockInflate
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  rw [← blockMultiplier_mul p h r (by omega)]
  exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt z) (blockMultiplier_pos p h hr)

/-- **Digit sum of `μ(z)`** (write-up: proof of `lem:restriction`):
`w_n(μ z) = (n/h) w_h(z)`. -/
theorem digitSum_blockInflate (hp : 2 ≤ p) {h r : ℕ} (hh : 0 < h) (hr : 0 < r)
    (z : ZMod (p ^ h - 1)) :
    digitSum p (h * r) (blockInflate p h r z) = r * digitSum p h z := by
  have hNh : 0 < p ^ h - 1 := pow_sub_one_pos hp hh
  have : NeZero (p ^ h - 1) := ⟨hNh.ne'⟩
  have hv : z.val < p ^ h := lt_of_lt_of_le (ZMod.val_lt z) (Nat.sub_le _ _)
  unfold digitSum
  rw [val_blockInflate hp hh hr, digits_sum_blockMultiplier_mul hp h r hv]

/-- **`μ` is compatible with multiplication by `d`** (write-up: proof of
`lem:restriction`): for `d ∈ ℤ/N_nℤ` with image `d'` in `ℤ/N_hℤ`,
`d μ(z) = μ(d' z)`. -/
theorem mul_blockInflate (hp : 2 ≤ p) {h r : ℕ} (hh : 0 < h) (hr : 0 < r)
    (d : ZMod (p ^ (h * r) - 1)) (z : ZMod (p ^ h - 1)) :
    d * blockInflate p h r z =
      blockInflate p h r (reduceExponent p (h * r) h d * z) := by
  have hNh : 0 < p ^ h - 1 := pow_sub_one_pos hp hh
  have : NeZero (p ^ h - 1) := ⟨hNh.ne'⟩
  have : NeZero (p ^ (h * r) - 1) := ⟨(pow_sub_one_pos hp (Nat.mul_pos hh hr)).ne'⟩
  have hMN : blockMultiplier p h r * (p ^ h - 1) = p ^ (h * r) - 1 :=
    blockMultiplier_mul p h r (by omega)
  -- `M (x mod N_h) = M x` in `ℤ/N_nℤ`
  have hmod : ∀ x : ℕ,
      ((blockMultiplier p h r * (x % (p ^ h - 1)) : ℕ) : ZMod (p ^ (h * r) - 1)) =
        ((blockMultiplier p h r * x : ℕ) : ZMod (p ^ (h * r) - 1)) := by
    intro x
    conv_rhs => rw [← Nat.mod_add_div x (p ^ h - 1)]
    rw [mul_add, ← mul_assoc, hMN, Nat.cast_add, Nat.cast_mul (p ^ (h * r) - 1),
      ZMod.natCast_self, zero_mul, add_zero]
  unfold blockInflate reduceExponent
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, hmod]
  conv_lhs => rw [← ZMod.natCast_zmod_val d]
  push_cast
  ring

/-- **Restriction** (write-up: `lem:restriction`).  If `h ∣ n` and
`d ∈ ℤ/N_nℤ` is admissible, then its image in `ℤ/N_hℤ` is admissible. -/
theorem IsAdmissible.reduceExponent {p n h : ℕ} (hp : p.Prime) (hp2 : Odd p)
    (hh : 0 < h) (hdvd : h ∣ n) (hn : 0 < n) {d : ZMod (p ^ n - 1)}
    (hd : IsAdmissible p n d) :
    IsAdmissible p h (reduceExponent p n h d) := by
  have hp2' : 2 ≤ p := hp.two_le
  have hNh : 0 < p ^ h - 1 := pow_sub_one_pos hp2' hh
  have : NeZero (p ^ h - 1) := ⟨hNh.ne'⟩
  have hdvdN : p ^ h - 1 ∣ p ^ n - 1 := by
    obtain ⟨r, rfl⟩ := hdvd
    simpa [pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ h) 1 r
  have hval : (DembowskiOstrom.reduceExponent p n h d).val = d.val % (p ^ h - 1) := by
    unfold DembowskiOstrom.reduceExponent
    rw [ZMod.val_natCast]
  refine ⟨?_, ?_, ?_⟩
  · -- (A1): `p - 1 ∣ N_h`
    have h1 := hd.a1
    unfold SatisfiesA1 at h1 ⊢
    rw [hval, ← h1, ZMod.natCast_eq_natCast_iff]
    refine (Nat.mod_modEq _ _).of_dvd ?_
    simpa using Nat.sub_dvd_pow_sub_pow p 1 h
  · -- (A2): `gcd(d, N_h)` divides `gcd(d, N_n) = 2` and is even
    have h2 := hd.a2
    unfold SatisfiesA2 at h2 ⊢
    rw [hval, ← Nat.gcd_rec]
    apply Nat.dvd_antisymm
    · rw [← h2, Nat.gcd_comm d.val]
      exact Nat.gcd_dvd_gcd_of_dvd_left _ hdvdN
    · apply Nat.dvd_gcd
      · exact even_iff_two_dvd.mp (Nat.Odd.sub_odd (Odd.pow hp2) odd_one)
      · exact h2 ▸ Nat.gcd_dvd_left _ _
  · -- (A3)
    obtain ⟨r, rfl⟩ := hdvd
    have hr : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    intro z hz
    have hZ : blockInflate p h r z ≠ 0 := by
      intro h0
      have hv := val_blockInflate hp2' hh hr z
      rw [h0, ZMod.val_zero] at hv
      have hz' : z.val ≠ 0 := (ZMod.val_ne_zero z).mpr hz
      have hM := blockMultiplier_pos p h hr
      have : blockMultiplier p h r * z.val ≠ 0 := Nat.mul_ne_zero hM.ne' hz'
      exact this hv.symm
    have h3 := hd.a3 _ hZ
    rw [mul_blockInflate hp2' hh hr, digitSum_blockInflate hp2' hh hr] at h3
    set y := DembowskiOstrom.reduceExponent p (h * r) h d * z
    have hneg : digitSum p (h * r) (-blockInflate p h r y) = r * digitSum p h (-y) := by
      by_cases hy : y = 0
      · simp [hy, blockInflate, digitSum]
      · have hY : blockInflate p h r y ≠ 0 := by
          intro h0
          have hv := val_blockInflate hp2' hh hr y
          rw [h0, ZMod.val_zero] at hv
          have hy' : y.val ≠ 0 := (ZMod.val_ne_zero y).mpr hy
          exact (Nat.mul_ne_zero (blockMultiplier_pos p h hr).ne' hy') hv.symm
        have e1 := digitSum_neg hp2' (Nat.mul_pos hh hr) hY
        have e2 := digitSum_neg hp2' hh hy
        rw [digitSum_blockInflate hp2' hh hr] at e1
        have e3 : r * digitSum p h (-y) + r * digitSum p h y = r * (h * (p - 1)) := by
          rw [← mul_add, e2]
        have e4 : h * r * (p - 1) = r * (h * (p - 1)) := by ring
        omega
    rw [hneg] at h3
    have h4 : r * (h * (p - 1)) ≤ r * (2 * (digitSum p h z + digitSum p h (-y))) := by
      have e : h * r * (p - 1) = r * (h * (p - 1)) := by ring
      have e' : 2 * (r * digitSum p h z + r * digitSum p h (-y)) =
          r * (2 * (digitSum p h z + digitSum p h (-y))) := by ring
      rw [e, e'] at h3
      exact h3
    exact Nat.le_of_mul_le_mul_left h4 hr

/-- **Minimal counterexamples, degree** (write-up: `lem:minimal`):
a minimal counterexample has degree `n ≥ 2`.  For `n = 1`, (A1) says `d = 2 = p^0 + p^0`. -/
theorem IsMinimalCounterexample.two_le {p n : ℕ} (hp : p.Prime) (hp2 : Odd p)
    {d : ZMod (p ^ n - 1)} (hd : IsMinimalCounterexample p n d) : 2 ≤ n := by
  obtain ⟨⟨hn, hadm, hnotDO⟩, -⟩ := hd
  by_contra hlt
  obtain rfl : n = 1 := by omega
  apply hnotDO
  have hp3 : 3 ≤ p := by
    rcases hp2 with ⟨k, hk⟩
    have := hp.two_le
    omega
  have : NeZero (p ^ 1 - 1) := ⟨by rw [pow_one]; omega⟩
  have h1 := hadm.a1
  unfold SatisfiesA1 at h1
  have hmod : d.val ≡ 2 [MOD p - 1] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simpa using h1
  refine ⟨0, 0, le_rfl, Nat.one_pos, ?_⟩
  rw [pow_zero, one_add_one_eq_two, ← ZMod.natCast_zmod_val d]
  have h2 : ((d.val : ℕ) : ZMod (p ^ 1 - 1)) = ((2 : ℕ) : ZMod (p ^ 1 - 1)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    have key : ∀ m v : ℕ, m = p - 1 → v ≡ 2 [MOD p - 1] → v ≡ 2 [MOD m] := by
      rintro m v rfl hv
      exact hv
    exact key _ _ (by rw [pow_one]) hmod
  rw [h2]
  norm_num

/-- **Minimal counterexamples, smaller degrees** (write-up:
`lem:minimal`): every admissible exponent of degree `n' < n` is a DO exponent. -/
theorem IsMinimalCounterexample.isDOExponent_of_lt {p n : ℕ}
    {d : ZMod (p ^ n - 1)} (hd : IsMinimalCounterexample p n d)
    {n' : ℕ} (hn' : 0 < n') (hlt : n' < n) {d' : ZMod (p ^ n' - 1)}
    (hd' : IsAdmissible p n' d') : IsDOExponent p n' d' := by
  by_contra hDO
  exact hd.2 n' hlt d' ⟨hn', hd', hDO⟩

/-- **Minimal counterexamples, proper divisors** (write-up:
`lem:minimal`): for every proper divisor `h` of `n` the image of `d` in `ℤ/N_hℤ`
is a DO exponent. -/
theorem IsMinimalCounterexample.isDOExponent_reduceExponent {p n : ℕ} (hp : p.Prime)
    (hp2 : Odd p) {d : ZMod (p ^ n - 1)} (hd : IsMinimalCounterexample p n d)
    {h : ℕ} (hh : 0 < h) (hdvd : h ∣ n) (hlt : h < n) :
    IsDOExponent p h (reduceExponent p n h d) :=
  hd.isDOExponent_of_lt hh hlt (hd.1.2.1.reduceExponent hp hp2 hh hdvd hd.1.1)

end DembowskiOstrom
