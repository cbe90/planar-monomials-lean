module

public import DembowskiOstrom.Configurations.DigitsCyclic
public import DembowskiOstrom.Configurations.FracIneq
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Heights of configurations and subadditivity of digit sums

Write-up: `digits.tex`, Section "Heights" (`sec:heights`): `def:heightconf`
(`familyHeight`, defined in `Basic/Configurations`), `lem:heights`, `cor:heightineq`,
`eq:subadditive`; and the identity `eq:height` of `overview.tex`, Section "Admissible exponents"
(`w(z)/(p-1) = ∑_i {p^i ⟨z⟩/N}`), formulated with `toConfig`.

`lem:fracineq` is in `Configurations/FracIneq`.
-/

namespace DembowskiOstrom

section General

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- The height is nonnegative (write-up: `def:heightconf`, `ht(x) ∈ [0,1)`). -/
theorem familyHeight_nonneg (x : G → UnitAddCircle) : 0 ≤ familyHeight x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ frac_nonneg _) (Nat.cast_nonneg _)

/-- The height is less than `1` (write-up: `def:heightconf`, `ht(x) ∈ [0,1)`). -/
theorem familyHeight_lt_one (x : G → UnitAddCircle) : familyHeight x < 1 := by
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  unfold familyHeight
  rw [div_lt_one hcard]
  calc ∑ g, frac (x g) < ∑ _g : G, (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ ↦ frac_lt_one _
    _ = Fintype.card G := by simp

/-- **Shift invariance of the height** (write-up: `lem:heights`(a), digits.tex):
`ht(S^a x) = ht(x)`. -/
theorem familyHeight_shift (a : G) (x : G → UnitAddCircle) :
    familyHeight (shift a x) = familyHeight x := by
  unfold familyHeight shift
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight a) _ _ fun g => rfl

/-- **Means are preserved by pullback along a surjection** (write-up: step in proof of
`lem:heights`(b), digits.tex, "every fibre of `π` has `|G|/|G'|` elements"; reused in
the proof of `lem:defectzero`(c) for lower and upper heights).  For any function
`f`, `|G|⁻¹ ∑_g f(x'_{π g}) = |G'|⁻¹ ∑_{g'} f(x'_{g'})`. -/
theorem sum_comp_pullback_div_card {G' α : Type*} [AddCommGroup G'] [Fintype G']
    {π : G →+ G'} (hπ : Function.Surjective π) (f : α → ℝ) (x' : G' → α) :
    (∑ g, f (pullback π x' g)) / (Fintype.card G : ℝ) =
      (∑ g', f (x' g')) / (Fintype.card G' : ℝ) := by
  classical
  set c := (Finset.univ.filter fun g : G ↦ π g = 0).card with hc
  have hfib : ∀ g' : G', (Finset.univ.filter fun g : G ↦ π g = g').card = c := fun g' ↦
    AddMonoidHom.card_fiber_eq_of_mem_range π (hπ g') ⟨0, map_zero π⟩
  have hcpos : 0 < c := Finset.card_pos.mpr ⟨0, by simp⟩
  have hsum : ∑ g, f (pullback π x' g) = (c : ℝ) * ∑ g', f (x' g') := by
    rw [← Finset.sum_fiberwise Finset.univ π (fun g ↦ f (pullback π x' g)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ ↦ ?_
    rw [Finset.sum_congr rfl (g := fun _ ↦ f (x' g')) (fun g hg ↦ by
      rw [← (Finset.mem_filter.mp hg).2]
      rfl), Finset.sum_const, nsmul_eq_mul, hfib]
  have hcard : Fintype.card G = c * Fintype.card G' := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [hsum, hcard, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_pos.mpr hcpos).ne']

/-- **Pullbacks preserve heights** (write-up: `lem:heights`(b), digits.tex):
`ht(π^* x') = ht(x')` for a surjective homomorphism `π` of finite abelian groups. -/
theorem familyHeight_pullback {G' : Type*} [AddCommGroup G'] [Fintype G']
    {π : G →+ G'} (hπ : Function.Surjective π) (x' : G' → UnitAddCircle) :
    familyHeight (pullback π x') = familyHeight x' :=
  sum_comp_pullback_div_card hπ frac x'

/-- **Sum of digits** (write-up: proof of `lem:heights`(c), digits.tex): for a
configuration, `∑_g D_g(x) = (p-1) ∑_g {x_g}`. -/
theorem sum_digit_eq {p : ℕ} (hp : 2 ≤ p) {σ : G} {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) :
    ∑ g, (digit p x g : ℝ) = ((p : ℝ) - 1) * ∑ g, frac (x g) := by
  rw [Finset.sum_congr rfl fun g _ ↦ digit_eq_sub hp hx g, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Fintype.sum_equiv (Equiv.addRight σ) (fun g ↦ frac (x (g + σ)))
      (fun g ↦ frac (x g)) fun g ↦ rfl]
  ring

/-- **Height and digits** (write-up: `lem:heights`(c), digits.tex): for a configuration,
`ht(x) = (∑_g D_g(x)) / ((p-1)|G|)`. -/
theorem familyHeight_eq_sum_digit {p : ℕ} (hp : 2 ≤ p) {σ : G} {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) :
    familyHeight x = (∑ g, (digit p x g : ℝ)) / (((p : ℝ) - 1) * Fintype.card G) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [sum_digit_eq hp hx, mul_div_mul_left _ _ hp1]
  rfl

end General

section Cyclic

variable {p n : ℕ}

/-- **Digit sum of `x_n(z)`** (write-up: proof of `lem:heights`(d), digits.tex):
`∑_g D_g(x(z)) = ∑_g z_{-1-g} = w_n(z)`. -/
theorem sum_digit_toConfig (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    ∑ g : ZMod n, (digit p (toConfig p n z) g : ℝ) = digitSum p n z := by
  rw [← sum_residueDigit hp z, Nat.cast_sum]
  rw [Finset.sum_congr rfl fun g _ ↦ by rw [digit_toConfig hp z g, Int.cast_natCast]]
  exact Fintype.sum_equiv (Equiv.subLeft (-1)) _ _ fun g ↦ rfl

/-- **Height of `x_n(z)`** (write-up: `lem:heights`(d), digits.tex):
`ht(x_n(z)) = ht_n(z) = w_n(z)/(n(p-1))`.  Used in fourier.tex (`eq:htx`), lifting.tex
(proof of `lem:cancellation`), smallradical.tex. -/
theorem familyHeight_toConfig (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    familyHeight (toConfig p n z) = height p n z := by
  rw [familyHeight_eq_sum_digit hp (toConfig_mem_configurations hp z), sum_digit_toConfig hp z,
    ZMod.card, height, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, mul_comm]

/-- **The identity `eq:height` for `x_n(z)`** (write-up: `eq:height`,
overview.tex, in the form given by `lem:heights`(d)):
`∑_{g ∈ ℤ/nℤ} {x_n(z)_g} = w_n(z)/(p-1)`.  Used in smallradical.tex (`lem:periodoneiso`(c)),
fourier.tex. -/
theorem sum_frac_toConfig (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1)) :
    ∑ g : ZMod n, frac (toConfig p n z g) = (digitSum p n z : ℝ) / ((p : ℝ) - 1) := by
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  rw [eq_div_iff hp1, mul_comm, ← sum_digit_eq hp (toConfig_mem_configurations hp z),
    sum_digit_toConfig hp z]

/-- **The identity `eq:height`** (write-up: `eq:height`, overview.tex):
`w(z)/(p-1) = ∑_{i=0}^{n-1} {p^i ⟨z⟩ / N}`, with real fractional parts. -/
theorem digitSum_div_eq_sum_fract (hp : 2 ≤ p) (hn : 0 < n) (z : ZMod (p ^ n - 1)) :
    (digitSum p n z : ℝ) / ((p : ℝ) - 1) =
      ∑ i ∈ Finset.range n,
        Int.fract ((p : ℝ) ^ i * (z.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ)) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [← sum_frac_toConfig hp z,
    ← sum_zmod_val_eq_sum_range (fun i ↦ Int.fract ((p : ℝ) ^ i * (z.val : ℝ) /
      ((p ^ n - 1 : ℕ) : ℝ)))]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  unfold toConfig
  rw [frac_coe]

end Cyclic

section HeightIneq

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- **Subadditivity of the height** (write-up: `cor:heightineq`(a), digits.tex):
`ht(x + x') ≤ ht(x) + ht(x')` for all families `x, x' ∈ (ℝ/ℤ)^G`. -/
theorem familyHeight_add_le (x x' : G → UnitAddCircle) :
    familyHeight (x + x') ≤ familyHeight x + familyHeight x' := by
  unfold familyHeight
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun g _ ↦ frac_add_le (x g) (x' g)

/-- **Height of a sum of two shifts** (write-up: `cor:heightineq`(b), digits.tex):
`ht(S^a x + S^b x) ≤ ht(x) + 1/2` for all families `x` and all `a, b ∈ G`. -/
theorem familyHeight_shift_add_shift_le (a b : G) (x : G → UnitAddCircle) :
    familyHeight (shift a x + shift b x) ≤ familyHeight x + 1 / 2 := by
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hsa : ∑ g, frac (x (g + a)) = ∑ g, frac (x g) :=
    Fintype.sum_equiv (Equiv.addRight a) _ _ fun g ↦ rfl
  have hsb : ∑ g, frac (x (g + b)) = ∑ g, frac (x g) :=
    Fintype.sum_equiv (Equiv.addRight b) _ _ fun g ↦ rfl
  have hle : ∑ g, frac ((shift a x + shift b x) g) ≤
      ∑ g, ((frac (x (g + a)) + frac (x (g + b))) / 2 + 1 / 2) :=
    Finset.sum_le_sum fun g _ ↦ frac_add_le_half (x (g + a)) (x (g + b))
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib, hsa, hsb,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  unfold familyHeight
  rw [div_le_iff₀ hcard, add_mul, div_mul_cancel₀ _ hcard.ne']
  linarith

omit [AddCommGroup G] in
/-- The height of the zero family is `0`. -/
theorem familyHeight_zero : familyHeight (0 : G → UnitAddCircle) = 0 := by
  simp [familyHeight, frac_zero]

omit [AddCommGroup G] in
/-- **Subadditivity for multiples** (write-up: proof of `cor:heightineq`(c), digits.tex):
`ht(m x) ≤ m ht(x)` for `m ∈ ℕ`. -/
theorem familyHeight_nsmul_le (m : ℕ) (x : G → UnitAddCircle) :
    familyHeight (m • x) ≤ m * familyHeight x := by
  induction m with
  | zero => simp [familyHeight_zero]
  | succ m ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (familyHeight_add_le _ _).trans (by linarith)

omit [AddCommGroup G] in
/-- **Subadditivity for finite sums** (write-up: proof of `cor:heightineq`(c), digits.tex):
`ht(∑_{k ∈ s} x_k) ≤ ∑_{k ∈ s} ht(x_k)`. -/
theorem familyHeight_sum_le {ι : Type*} (s : Finset ι) (x : ι → G → UnitAddCircle) :
    familyHeight (∑ k ∈ s, x k) ≤ ∑ k ∈ s, familyHeight (x k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [familyHeight_zero]
  | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (familyHeight_add_le _ _).trans (by linarith)

omit [Fintype G] in
/-- Elementary configurations are configurations (write-up: `def:elementary`,
digits.tex, `u^{(j)} = Λ(δ^{(j)}) ∈ H_{G,σ}`). -/
theorem elementaryConfig_mem_configurations {p : ℕ} (hp : 2 ≤ p) (σ j : G) :
    elementaryConfig p σ j ∈ configurations p σ := by
  unfold elementaryConfig
  exact value_mem_configurations hp ⟨1, fun g ↦ by split_ifs <;> simp⟩

/-- **Height of an elementary configuration** (write-up: step in proof of
`cor:heightineq`(c), digits.tex): `ht(u^{(j)}) = 1/((p-1)|G|)`. -/
theorem familyHeight_elementaryConfig {p : ℕ} (hp : 3 ≤ p) (σ j : G) :
    familyHeight (elementaryConfig p σ j) = 1 / (((p : ℝ) - 1) * Fintype.card G) := by
  have hsum : ∑ g, (digit p (elementaryConfig p σ j) g : ℝ) = 1 := by
    rw [Finset.sum_eq_single j]
    · rw [digit_elementaryConfig_self hp]
      simp
    · intro g _ hg
      rw [digit_elementaryConfig_of_ne hp hg]
      simp
    · intro h
      exact absurd (Finset.mem_univ j) h
  rw [familyHeight_eq_sum_digit (by omega) (elementaryConfig_mem_configurations (by omega) σ j),
    hsum]

/-- **Height of a value** (write-up: `cor:heightineq`(c), digits.tex): for a family `a`
of nonnegative integers, `ht(Λ(a)) ≤ (∑_j a_j)/((p-1)|G|)`. -/
theorem familyHeight_value_le {p : ℕ} (hp : 3 ≤ p) (σ : G) {a : G → ℤ}
    (ha : ∀ j, 0 ≤ a j) :
    familyHeight (value p σ a) ≤ (∑ j, (a j : ℝ)) / (((p : ℝ) - 1) * Fintype.card G) := by
  rw [value_eq_sum_elementaryConfig (by omega), Finset.sum_div]
  refine (familyHeight_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (ha j)
  rw [hm, natCast_zsmul, Int.cast_natCast, div_eq_mul_one_div (m : ℝ),
    ← familyHeight_elementaryConfig hp σ j]
  exact familyHeight_nsmul_le m _

end HeightIneq

section Subadditive

variable {p n : ℕ}

/-- **Subadditivity of digit sums** (write-up: `eq:subadditive`, first
inequality, digits.tex): `w(z + z') ≤ w(z) + w(z')`.  Used in fourier.tex. -/
theorem digitSum_add_le (hp : 2 ≤ p) (hn : 0 < n) (z z' : ZMod (p ^ n - 1)) :
    digitSum p n (z + z') ≤ digitSum p n z + digitSum p n z' := by
  have : NeZero n := ⟨hn.ne'⟩
  have hpos : (0 : ℝ) < ((n * (p - 1) : ℕ) : ℝ) := by
    have : 0 < p - 1 := by omega
    positivity
  have h := familyHeight_add_le (toConfig p n z) (toConfig p n z')
  rw [← toConfig_add hp, familyHeight_toConfig hp, familyHeight_toConfig hp,
    familyHeight_toConfig hp] at h
  unfold height at h
  rw [← add_div, div_le_div_iff_of_pos_right hpos] at h
  exact_mod_cast h

/-- **Digit sum of a combination of powers of `p`, arbitrary exponents**
(write-up: `eq:subadditive`, second inequality, in the form used in localization.tex
and primefactors.tex, where exponents are not reduced modulo `n`):
`w(∑_{k ∈ s} a_k p^{e_k}) ≤ ∑_{k ∈ s} a_k`. -/
theorem digitSum_finset_sum_le (hp : 3 ≤ p) (hn : 0 < n) {ι : Type*} (s : Finset ι)
    (a e : ι → ℕ) :
    digitSum p n (∑ k ∈ s, (a k : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ e k) ≤
      ∑ k ∈ s, a k := by
  have : NeZero n := ⟨hn.ne'⟩
  have hp2 : 2 ≤ p := by omega
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let φ : ZMod (p ^ n - 1) →+ (ZMod n → UnitAddCircle) :=
    { toFun := toConfig p n
      map_zero' := toConfig_zero
      map_add' := toConfig_add hp2 }
  have hφ : toConfig p n (∑ k ∈ s, (a k : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ e k) =
      ∑ k ∈ s, a k • toConfig p n ((p : ZMod (p ^ n - 1)) ^ e k) := by
    change φ _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← nsmul_eq_mul, map_nsmul]
    rfl
  have hht : ∀ m : ℕ, familyHeight (toConfig p n ((p : ZMod (p ^ n - 1)) ^ m)) =
      1 / (((p : ℝ) - 1) * n) := by
    intro m
    rw [pow_eq_pow_val_zmod (by omega) (rfl : ((m : ℕ) : ZMod n) = (m : ZMod n))]
    have h := elementaryConfig_eq_toConfig hp2 (-1 - (m : ZMod n))
    rw [show (-1 - (-1 - (m : ZMod n)) : ZMod n) = (m : ZMod n) by ring] at h
    rw [← h, familyHeight_elementaryConfig hp, ZMod.card]
  have h2 : familyHeight (toConfig p n
      (∑ k ∈ s, (a k : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ e k)) ≤
      (∑ k ∈ s, (a k : ℝ)) / (((p : ℝ) - 1) * n) := by
    rw [hφ, Finset.sum_div]
    refine (familyHeight_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [div_eq_mul_one_div (a k : ℝ), ← hht (e k)]
    exact familyHeight_nsmul_le _ _
  have hc : ((n * (p - 1) : ℕ) : ℝ) = ((p : ℝ) - 1) * n := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, mul_comm]
  rw [familyHeight_toConfig hp2, height, hc,
    div_le_div_iff_of_pos_right (mul_pos hp1 hnR)] at h2
  exact_mod_cast h2

/-- **Digit sum of a combination of powers of `p`** (write-up:
`eq:subadditive`, second inequality, digits.tex): for nonnegative integers `a_i`,
`i ∈ ℤ/nℤ`, `w(∑_i a_i p^i) ≤ ∑_i a_i`.  Used in fourier.tex, localization.tex,
primefactors.tex. -/
theorem digitSum_sum_le (hp : 3 ≤ p) [NeZero n] (a : ZMod n → ℕ) :
    digitSum p n (∑ i : ZMod n, (a i : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ i.val) ≤
      ∑ i, a i :=
  digitSum_finset_sum_le hp (NeZero.pos n) Finset.univ a fun i ↦ i.val

end Subadditive

end DembowskiOstrom
