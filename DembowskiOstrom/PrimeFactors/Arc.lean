module

public import DembowskiOstrom.Fourier.Majorant
public import DembowskiOstrom.Fourier.OutputHeight

@[expose] public section

/-!
# Trigonometric polynomials bounding the indicator function of an arc

Write-up: `primefactors.tex`, Section "Random elements with small Fourier coefficients"
(`sec:equidistribution`): `def:onevariable` (norm and realness) and `lem:arc` with its proof.

Modelling choices (continuing `Fourier/Majorant.lean`).

* A one-variable trigonometric polynomial of degree at most `r` is a coefficient function
  `V : ℤ → ℂ`; its value is `oneVarEval r V ξ = ∑_{|l| ≤ r} V(l) e(lξ)` and `V^{(g)}` is
  `TrigPoly.ofOneVar r V g` (both in `Fourier/Majorant.lean`).  The norm
  `‖V‖₁ = ∑_{|l| ≤ r} |V(l)|` is `oneVarNorm r V`.
* "`V` is real of degree at most `r`" is `IsRealOneVarPoly r V`: `V(l) = 0` for `|l| > r`,
  `V(-l) = conj V(l)`, and the values are real.
* `λ` (a Lean keyword) is called `lam`; `𝒥_λ = {ξ : {ξ} ≥ 1 - λ}` and its indicator
  function is `arcIndicator lam`.
* The trigonometric polynomials `U⁻`, `V⁺`, `V⁻` of the proof of `lem:arc` are given by their
  coefficients: `fracMinorantCoeff U`, `arcUpper U lam`, `arcLower U lam`.  The lemma is
  stated for these explicit polynomials, built from any `U` with `IsFracMajorant r U`
  (`lem:majorant`, `exists_isFracMajorant`).
-/

namespace DembowskiOstrom

/-- The norm `‖V‖₁ = ∑_{|l| ≤ r} |V̂(l)|` of a one-variable trigonometric polynomial of degree
at most `r` (write-up: `def:onevariable`). -/
noncomputable def oneVarNorm (r : ℕ) (V : ℤ → ℂ) : ℝ :=
  ∑ l ∈ Finset.Icc (-(r : ℤ)) r, ‖V l‖

/-- `V` is a real trigonometric polynomial of degree at most `r` on `ℝ/ℤ` (write-up:
`def:onevariable`): its coefficients vanish outside `[-r, r]`, satisfy
`V̂(-l) = conj V̂(l)`, and its values are real. -/
structure IsRealOneVarPoly (r : ℕ) (V : ℤ → ℂ) : Prop where
  coeff_eq_zero : ∀ l : ℤ, (r : ℤ) < |l| → V l = 0
  coeff_neg : ∀ l : ℤ, V (-l) = (starRingEnd ℂ) (V l)
  im_eval : ∀ ξ : UnitAddCircle, (oneVarEval r V ξ).im = 0

/-- The indicator function `1_{𝒥_λ}` of the arc `𝒥_λ = {ξ ∈ ℝ/ℤ : {ξ} ≥ 1 - λ}`
(write-up: `lem:arc`). -/
noncomputable def arcIndicator (lam : ℝ) (ξ : UnitAddCircle) : ℝ :=
  if 1 - lam ≤ frac ξ then 1 else 0

/-- The coefficients of `U⁻(ξ) = 1 - U(-ξ)`: `Û⁻(0) = 1 - Û(0)` and `Û⁻(l) = -Û(-l)` for
`l ≠ 0` (write-up: proof of `lem:arc`). -/
noncomputable def fracMinorantCoeff (U : ℤ → ℂ) (l : ℤ) : ℂ :=
  if l = 0 then 1 - U 0 else -U (-l)

/-- The coefficients of `V⁺(ξ) = λ + U(ξ + λ) - U⁻(ξ)` (write-up: proof of `lem:arc`); the
coefficients of `ξ ↦ U(ξ + λ)` are `Û(l) e(lλ)`. -/
noncomputable def arcUpper (U : ℤ → ℂ) (lam : ℝ) (l : ℤ) : ℂ :=
  (if l = 0 then (lam : ℂ) else 0) + U l * circleExp (l • (lam : UnitAddCircle)) -
    fracMinorantCoeff U l

/-- The coefficients of `V⁻(ξ) = λ + U⁻(ξ + λ) - U(ξ)` (write-up: proof of `lem:arc`). -/
noncomputable def arcLower (U : ℤ → ℂ) (lam : ℝ) (l : ℤ) : ℂ :=
  (if l = 0 then (lam : ℂ) else 0) +
    fracMinorantCoeff U l * circleExp (l • (lam : UnitAddCircle)) - U l

variable {r : ℕ} {U : ℤ → ℂ}

/-! ### Values of `U⁻`, `V⁺`, `V⁻` -/

/-- `∑_{|l| ≤ r} f(-l) = ∑_{|l| ≤ r} f(l)`. -/
theorem sum_Icc_comp_neg {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℤ → M) :
    ∑ l ∈ Finset.Icc (-(r : ℤ)) r, f (-l) = ∑ l ∈ Finset.Icc (-(r : ℤ)) r, f l := by
  refine Finset.sum_nbij' (fun l => -l) (fun l => -l) ?_ ?_ ?_ ?_ ?_
  · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
  · intro l hl; simp only [Finset.mem_Icc] at hl ⊢; omega
  · intro l _; simp
  · intro l _; simp
  · intro l _; rfl

/-- The coefficients of `U⁻` in closed form: `Û⁻(l) = [l = 0] - Û(-l)`. -/
theorem fracMinorantCoeff_eq (U : ℤ → ℂ) (l : ℤ) :
    fracMinorantCoeff U l = (if l = 0 then 1 else 0) - U (-l) := by
  unfold fracMinorantCoeff
  split_ifs with h
  · rw [h, neg_zero]
  · rw [zero_sub]

/-- `∑_{|l| ≤ r} [l = 0] c e(lξ) = c`. -/
theorem sum_Icc_ite_zero_mul (r : ℕ) (c : ℂ) (ξ : UnitAddCircle) :
    ∑ l ∈ Finset.Icc (-(r : ℤ)) r, (if l = 0 then c else 0) * circleExp (l • ξ) = c := by
  rw [Finset.sum_eq_single 0]
  · simp [circleExp_zero]
  · intro l _ hl; simp [hl]
  · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0

/-- `U⁻(ξ) = 1 - U(-ξ)` (write-up: proof of `lem:arc`). -/
theorem oneVarEval_fracMinorantCoeff (U : ℤ → ℂ) (ξ : UnitAddCircle) :
    oneVarEval r (fracMinorantCoeff U) ξ = 1 - oneVarEval r U (-ξ) := by
  unfold oneVarEval
  simp_rw [fracMinorantCoeff_eq, sub_mul, Finset.sum_sub_distrib]
  rw [sum_Icc_ite_zero_mul]
  congr 1
  rw [← sum_Icc_comp_neg r (fun l => U l * circleExp (l • -ξ))]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [neg_smul, smul_neg, neg_neg]

/-- `V⁺(ξ) = λ + U(ξ + λ) - U⁻(ξ)` (write-up: proof of `lem:arc`). -/
theorem oneVarEval_arcUpper (U : ℤ → ℂ) (lam : ℝ) (ξ : UnitAddCircle) :
    oneVarEval r (arcUpper U lam) ξ =
      (lam : ℂ) + oneVarEval r U (ξ + (lam : UnitAddCircle)) -
        oneVarEval r (fracMinorantCoeff U) ξ := by
  unfold oneVarEval arcUpper
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_Icc_ite_zero_mul]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, ← circleExp_add, smul_add, add_comm (l • (lam : UnitAddCircle))]

/-- `V⁻(ξ) = λ + U⁻(ξ + λ) - U(ξ)` (write-up: proof of `lem:arc`). -/
theorem oneVarEval_arcLower (U : ℤ → ℂ) (lam : ℝ) (ξ : UnitAddCircle) :
    oneVarEval r (arcLower U lam) ξ =
      (lam : ℂ) + oneVarEval r (fracMinorantCoeff U) (ξ + (lam : UnitAddCircle)) -
        oneVarEval r U ξ := by
  unfold oneVarEval arcLower
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_Icc_ite_zero_mul]
  congr 2
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, ← circleExp_add, smul_add, add_comm (l • (lam : UnitAddCircle))]

/-- **The indicator of the arc via `H(ξ) = 1 - {ξ}`** (write-up: `eq:arcindicator`):
`1_{𝒥_λ}(ξ) = λ + H(ξ + λ) - H(ξ)` for `0 < λ < 1`. -/
theorem arcIndicator_eq {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (ξ : UnitAddCircle) :
    arcIndicator lam ξ = lam + (1 - frac (ξ + (lam : UnitAddCircle))) - (1 - frac ξ) := by
  induction ξ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← AddCircle.coe_add, frac_coe, frac_coe]
    unfold arcIndicator
    rw [frac_coe]
    have h0 := Int.fract_nonneg x
    have h1 := Int.fract_lt_one x
    split_ifs with h
    · -- `{x + λ} = {x} + λ - 1`
      have : Int.fract (x + lam) = Int.fract x + lam - 1 := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊x⌋ + 1, ?_⟩
        push_cast
        have := Int.self_sub_floor x
        linarith [Int.floor_add_fract x]
      rw [this]; ring
    · have : Int.fract (x + lam) = Int.fract x + lam := by
        rw [Int.fract_eq_iff]
        refine ⟨by linarith, by linarith, ⌊x⌋, ?_⟩
        linarith [Int.floor_add_fract x]
      rw [this]; ring

/-- **`U⁻ ≤ H ≤ U`** (write-up: proof of `lem:arc`): `U⁻(ξ) ≤ 1 - {ξ} ≤ U(ξ)`, the values
of `U⁻` being real. -/
theorem fracMinorant_le_and_im (hU : IsFracMajorant r U) (ξ : UnitAddCircle) :
    (oneVarEval r (fracMinorantCoeff U) ξ).im = 0 ∧
      (oneVarEval r (fracMinorantCoeff U) ξ).re ≤ 1 - frac ξ := by
  rw [oneVarEval_fracMinorantCoeff]
  refine ⟨by simp [hU.im_eval (-ξ)], ?_⟩
  have h1 := hU.le_eval (-ξ)
  have h2 := frac_neg_le_one_sub_frac ξ
  simp only [Complex.sub_re, Complex.one_re]
  linarith

/-! ### `lem:arc` -/

/-- `|Û(0)| ≤ 1` and `|1 - Û(0)| ≤ 1` (for `r ≥ 1`). -/
theorem IsFracMajorant.norm_coeff_zero_le (hr1 : 1 ≤ r) (hU : IsFracMajorant r U) :
    ‖U 0‖ ≤ 1 ∧ ‖1 - U 0‖ ≤ 1 := by
  have h := hU.coeff_zero
  have hr : 1 / ((r : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith
  constructor
  · calc ‖U 0‖ = ‖(U 0 - 1 / 2) + 1 / 2‖ := by ring_nf
      _ ≤ ‖U 0 - 1 / 2‖ + ‖(1 / 2 : ℂ)‖ := norm_add_le _ _
      _ ≤ 1 := by rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith
  · calc ‖1 - U 0‖ = ‖1 / 2 - (U 0 - 1 / 2)‖ := by ring_nf
      _ ≤ ‖(1 / 2 : ℂ)‖ + ‖U 0 - 1 / 2‖ := norm_sub_le _ _
      _ ≤ 1 := by rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith

/-- `∑_{1 ≤ |l| ≤ r} |Û(l)| ≤ 3 + ln r` (write-up: proof of `lem:arc`). -/
theorem IsFracMajorant.sum_norm_coeff_le (hr : 1 ≤ r) (hU : IsFracMajorant r U) :
    ∑ k ∈ Finset.Icc 1 r, (‖U k‖ + ‖U (-(k : ℤ))‖) ≤ 3 + Real.log r := by
  have hpi := Real.two_le_pi
  have hR0 : (0 : ℝ) < r + 1 := by positivity
  have hR1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hharm : ∑ k ∈ Finset.Icc 1 r, (1 : ℝ) / k ≤ 1 + Real.log r := by
    have := harmonic_le_one_add_log r
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hneg : ∀ k : ℕ, ‖U (-(k : ℤ))‖ = ‖U k‖ := fun k => by
    rw [hU.coeff_neg, Complex.norm_conj]
  have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hR1
  calc ∑ k ∈ Finset.Icc 1 r, (‖U k‖ + ‖U (-(k : ℤ))‖)
      ≤ ∑ k ∈ Finset.Icc 1 r, 2 * (1 / (2 * Real.pi * k) + 1 / ((r : ℝ) + 1)) :=
        Finset.sum_le_sum fun k hk => by
          rw [Finset.mem_Icc] at hk
          rw [hneg]
          have := (hU.im_le_and_norm_le hk.1 hk.2).2
          linarith
    _ = 1 / Real.pi * ∑ k ∈ Finset.Icc 1 r, (1 : ℝ) / k + 2 * ((r : ℝ) / ((r : ℝ) + 1)) := by
        have e : ∀ k ∈ Finset.Icc 1 r, 2 * (1 / (2 * Real.pi * k) + 1 / ((r : ℝ) + 1)) =
            1 / Real.pi * (1 / (k : ℝ)) + 2 / ((r : ℝ) + 1) := by
          intro k hk
          have hk0 : (k : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
          field_simp
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
    _ ≤ 1 / Real.pi * (1 + Real.log r) + 2 * 1 := by
        gcongr
        rw [div_le_one hR0]; linarith
    _ ≤ 3 + Real.log r := by
        have : 1 / Real.pi * (1 + Real.log r) ≤ 1 + Real.log r := by
          rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
          nlinarith
        linarith

/-- **Norm of the majorant** (write-up: `lem:arc`, first assertion):
`‖U‖₁ ≤ 4 + ln r`. -/
theorem oneVarNorm_le_of_isFracMajorant (hr : 1 ≤ r) (hU : IsFracMajorant r U) :
    oneVarNorm r U ≤ 4 + Real.log r := by
  unfold oneVarNorm
  rw [sum_Icc_neg_eq]
  have h0 := (hU.norm_coeff_zero_le hr).1
  have h1 := hU.sum_norm_coeff_le hr
  linarith

/-- `‖U⁻‖₁ ≤ 4 + ln r` (write-up: proof of `lem:arc`). -/
theorem oneVarNorm_fracMinorantCoeff_le (hr : 1 ≤ r) (hU : IsFracMajorant r U) :
    oneVarNorm r (fracMinorantCoeff U) ≤ 4 + Real.log r := by
  unfold oneVarNorm
  rw [sum_Icc_neg_eq]
  have e : ∀ k ∈ Finset.Icc 1 r, ‖fracMinorantCoeff U k‖ + ‖fracMinorantCoeff U (-(k : ℤ))‖ =
      ‖U k‖ + ‖U (-(k : ℤ))‖ := by
    intro k hk
    have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp [fracMinorantCoeff, hk0, add_comm]
  rw [Finset.sum_congr rfl e]
  have h0 : ‖fracMinorantCoeff U 0‖ = ‖1 - U 0‖ := by simp [fracMinorantCoeff]
  rw [h0]
  have h1 := (hU.norm_coeff_zero_le hr).2
  have h2 := hU.sum_norm_coeff_le hr
  linarith

/-- `Û(0)` is real. -/
theorem IsFracMajorant.conj_coeff_zero (hU : IsFracMajorant r U) :
    (starRingEnd ℂ) (U 0) = U 0 := by
  have := hU.coeff_neg 0
  rw [neg_zero] at this
  exact this.symm

/-- **`V⁺` is real of degree at most `r`** (write-up: `lem:arc`, "real trigonometric
polynomials `V⁺` and `V⁻` of degree at most `r`"). -/
theorem isRealOneVarPoly_arcUpper (hU : IsFracMajorant r U) (lam : ℝ) :
    IsRealOneVarPoly r (arcUpper U lam) where
  coeff_eq_zero l hl := by
    have hl0 : l ≠ 0 := by rintro rfl; simp at hl; omega
    have h1 := hU.coeff_eq_zero l hl
    have h2 := hU.coeff_eq_zero (-l) (by rwa [abs_neg])
    simp [arcUpper, fracMinorantCoeff, hl0, h1, h2]
  coeff_neg l := by
    unfold arcUpper fracMinorantCoeff
    by_cases hl : l = 0
    · subst hl
      simp [hU.conj_coeff_zero, circleExp_zero]
    · have hl' : -l ≠ 0 := neg_ne_zero.mpr hl
      simp only [hl, hl', ↓reduceIte, neg_neg]
      rw [hU.coeff_neg l, neg_smul, circleExp_neg]
      simp
  im_eval ξ := by
    rw [oneVarEval_arcUpper]
    simp [hU.im_eval, (fracMinorant_le_and_im hU ξ).1]

/-- **`V⁻` is real of degree at most `r`** (write-up: `lem:arc`). -/
theorem isRealOneVarPoly_arcLower (hU : IsFracMajorant r U) (lam : ℝ) :
    IsRealOneVarPoly r (arcLower U lam) where
  coeff_eq_zero l hl := by
    have hl0 : l ≠ 0 := by rintro rfl; simp at hl; omega
    have h1 := hU.coeff_eq_zero l hl
    have h2 := hU.coeff_eq_zero (-l) (by rwa [abs_neg])
    simp [arcLower, fracMinorantCoeff, hl0, h1, h2]
  coeff_neg l := by
    unfold arcLower fracMinorantCoeff
    by_cases hl : l = 0
    · subst hl
      simp [hU.conj_coeff_zero, circleExp_zero]
    · have hl' : -l ≠ 0 := neg_ne_zero.mpr hl
      simp only [hl, hl', ↓reduceIte, neg_neg]
      rw [hU.coeff_neg l, neg_smul, circleExp_neg]
      simp
  im_eval ξ := by
    rw [oneVarEval_arcLower]
    simp [hU.im_eval, (fracMinorant_le_and_im hU (ξ + (lam : UnitAddCircle))).1]

/-- **`V⁻ ≤ 1_{𝒥_λ}`** (write-up: `lem:arc`(a), first inequality). -/
theorem arcLower_le_arcIndicator (hU : IsFracMajorant r U) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (ξ : UnitAddCircle) :
    (oneVarEval r (arcLower U lam) ξ).re ≤ arcIndicator lam ξ := by
  rw [oneVarEval_arcLower, arcIndicator_eq hlam0 hlam1]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  have h1 := (fracMinorant_le_and_im hU (ξ + (lam : UnitAddCircle))).2
  have h2 := hU.le_eval ξ
  linarith

/-- **`1_{𝒥_λ} ≤ V⁺`** (write-up: `lem:arc`(a), second inequality). -/
theorem arcIndicator_le_arcUpper (hU : IsFracMajorant r U) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1) (ξ : UnitAddCircle) :
    arcIndicator lam ξ ≤ (oneVarEval r (arcUpper U lam) ξ).re := by
  rw [oneVarEval_arcUpper, arcIndicator_eq hlam0 hlam1]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
  have h1 := (fracMinorant_le_and_im hU ξ).2
  have h2 := hU.le_eval (ξ + (lam : UnitAddCircle))
  linarith

/-- **Mean values** (write-up: `lem:arc`(b)): `V̂⁺(0) - V̂⁻(0) ≤ 4/(r+1)`;
both numbers are real (`IsRealOneVarPoly.coeff_neg` at `l = 0`). -/
theorem arcUpper_zero_sub_arcLower_zero_le (hU : IsFracMajorant r U) (lam : ℝ) :
    (arcUpper U lam 0).re - (arcLower U lam 0).re ≤ 4 / ((r : ℝ) + 1) := by
  have h1 := Complex.re_le_norm (U 0 - 1 / 2)
  have h2 := hU.coeff_zero
  have h3 : (U 0 - 1 / 2).re = (U 0).re - 1 / 2 := by simp
  have h4 : (4 : ℝ) / ((r : ℝ) + 1) = 4 * (1 / ((r : ℝ) + 1)) := by ring
  simp [arcUpper, arcLower, fracMinorantCoeff, circleExp_zero]
  linarith

/-- `‖V⁺‖₁, ‖V⁻‖₁ ≤ λ + ‖U‖₁ + ‖U⁻‖₁`, through a termwise bound. -/
theorem norm_ite_add_mul_sub_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (l : ℤ)
    (x y : ℂ) (u : UnitAddCircle) :
    ‖(if l = 0 then (lam : ℂ) else 0) + x * circleExp u - y‖ ≤
      (if l = 0 then 1 else 0) + ‖x‖ + ‖y‖ := by
  calc ‖(if l = 0 then (lam : ℂ) else 0) + x * circleExp u - y‖
      ≤ ‖(if l = 0 then (lam : ℂ) else 0) + x * circleExp u‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ ‖(if l = 0 then (lam : ℂ) else 0)‖ + ‖x * circleExp u‖ + ‖y‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ (if l = 0 then 1 else 0) + ‖x‖ + ‖y‖ := by
        rw [norm_mul, norm_circleExp, mul_one]
        gcongr
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam0]; exact hlam1.le
        · simp

/-- `∑_{|l| ≤ r} [l = 0] = 1`. -/
theorem sum_Icc_ite_zero_one (r : ℕ) :
    ∑ l ∈ Finset.Icc (-(r : ℤ)) r, (if l = 0 then (1 : ℝ) else 0) = 1 := by
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Icc, ite_eq_left_iff, not_and, not_le]
  intro h; omega

/-- **Norm of `V⁺`** (write-up: `lem:arc`(c)): `‖V⁺‖₁ ≤ 9 + 2 ln r`. -/
theorem oneVarNorm_arcUpper_le (hr : 1 ≤ r) (hU : IsFracMajorant r U) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    oneVarNorm r (arcUpper U lam) ≤ 9 + 2 * Real.log r := by
  have h1 := oneVarNorm_le_of_isFracMajorant hr hU
  have h2 := oneVarNorm_fracMinorantCoeff_le hr hU
  unfold oneVarNorm at h1 h2 ⊢
  calc ∑ l ∈ Finset.Icc (-(r : ℤ)) r, ‖arcUpper U lam l‖
      ≤ ∑ l ∈ Finset.Icc (-(r : ℤ)) r,
          ((if l = 0 then (1 : ℝ) else 0) + ‖U l‖ + ‖fracMinorantCoeff U l‖) :=
        Finset.sum_le_sum fun l _ => norm_ite_add_mul_sub_le hlam0 hlam1 l _ _ _
    _ = 1 + ∑ l ∈ Finset.Icc (-(r : ℤ)) r, ‖U l‖ +
          ∑ l ∈ Finset.Icc (-(r : ℤ)) r, ‖fracMinorantCoeff U l‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Icc_ite_zero_one]
    _ ≤ 9 + 2 * Real.log r := by linarith

/-- **Norm of `V⁻`** (write-up: `lem:arc`(c)): `‖V⁻‖₁ ≤ 9 + 2 ln r`. -/
theorem oneVarNorm_arcLower_le (hr : 1 ≤ r) (hU : IsFracMajorant r U) {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    oneVarNorm r (arcLower U lam) ≤ 9 + 2 * Real.log r := by
  have h1 := oneVarNorm_le_of_isFracMajorant hr hU
  have h2 := oneVarNorm_fracMinorantCoeff_le hr hU
  unfold oneVarNorm at h1 h2 ⊢
  calc ∑ l ∈ Finset.Icc (-(r : ℤ)) r, ‖arcLower U lam l‖
      ≤ ∑ l ∈ Finset.Icc (-(r : ℤ)) r,
          ((if l = 0 then (1 : ℝ) else 0) + ‖fracMinorantCoeff U l‖ + ‖U l‖) :=
        Finset.sum_le_sum fun l _ => norm_ite_add_mul_sub_le hlam0 hlam1 l _ _ _
    _ = 1 + ∑ l ∈ Finset.Icc (-(r : ℤ)) r, ‖fracMinorantCoeff U l‖ +
          ∑ l ∈ Finset.Icc (-(r : ℤ)) r, ‖U l‖ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_Icc_ite_zero_one]
    _ ≤ 9 + 2 * Real.log r := by linarith

/-- `|V(ξ)| ≤ ‖V‖₁` (write-up: after `def:onevariable`). -/
theorem norm_oneVarEval_le_oneVarNorm (V : ℤ → ℂ) (ξ : UnitAddCircle) :
    ‖oneVarEval r V ξ‖ ≤ oneVarNorm r V := by
  unfold oneVarEval oneVarNorm
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [norm_mul, norm_circleExp, mul_one]

end DembowskiOstrom
