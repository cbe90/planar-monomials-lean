module

public import DembowskiOstrom.Fourier.TrigPoly
public import DembowskiOstrom.Fourier.Vaaler
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# A trigonometric majorant of `ξ ↦ 1 - {ξ}`

Write-up: `fourier.tex`, Section "The height of the modified element", `lem:majorant`
(deduced from Vaaler's theorem, `exists_vaaler_approx` in `Fourier/Vaaler.lean`).  The notion of a
one-variable trigonometric polynomial of degree at most `r` (`def:onevariable` of
`primefactors.tex`) is represented by a coefficient function `V : ℤ → ℂ`, of which only
the values at `|h| ≤ r` are used; `oneVarEval r V ξ = ∑_{|h| ≤ r} V(h) e(hξ)`.

`IsFracMajorant r U` collects the properties (a), (b) of `lem:majorant`; in addition it
records that `U(h) = 0` for `|h| > r` and the conjugate symmetry `U(-h) = conj U(h)`,
which is equivalent to `U` being real (by uniqueness of Fourier coefficients) and is
what the applications use.

`oneVarEval` and `TrigPoly.ofOneVar` are in `Fourier/TrigPoly.lean`.

Proof of `exists_isFracMajorant` (as in the write-up): `U = 1/2 - ς* + 𝓕_r/(2r+2)`.  Off `0`,
`U ≥ 1/2 - ς = 1 - {·}` by Vaaler's bound, and `U(0) ≥ 1` by continuity.  With
`H(t) = 1 - t` on `(0, 1)`, `0 ≤ U - H ≤ 𝓕_r/(r+1)` there, so `0 ≤ ∫_0^1 (U - H) ≤ 1/(r+1)`;
the Fourier coefficients of `U` (`integral_oneVarEval_mul_exp`) and of `H`
(`integral_one_sub_id`, `integral_one_sub_mul_exp`) therefore differ by at most `1/(r+1)`.
-/

namespace DembowskiOstrom

open Real MeasureTheory Filter Topology Set

/-- `U` is a majorant of `ξ ↦ 1 - {ξ}` of degree `r` with the properties of `lem:majorant`:
(a) `U` is real and `U(ξ) ≥ 1 - {ξ}`; (b) `|Û(0) - 1/2| ≤ 1/(r+1)` and
`|Û(h) - 1/(2πih)| ≤ 1/(r+1)` for `1 ≤ |h| ≤ r`.  Also `Û(h) = 0` for `|h| > r` and
`Û(-h) = conj Û(h)`. -/
structure IsFracMajorant (r : ℕ) (U : ℤ → ℂ) : Prop where
  coeff_eq_zero : ∀ h : ℤ, (r : ℤ) < |h| → U h = 0
  coeff_neg : ∀ h : ℤ, U (-h) = (starRingEnd ℂ) (U h)
  im_eval : ∀ ξ : UnitAddCircle, (oneVarEval r U ξ).im = 0
  le_eval : ∀ ξ : UnitAddCircle, 1 - frac ξ ≤ (oneVarEval r U ξ).re
  coeff_zero : ‖U 0 - 1 / 2‖ ≤ 1 / ((r : ℝ) + 1)
  coeff_ne_zero : ∀ h : ℤ, h ≠ 0 → |h| ≤ r →
    ‖U h - 1 / (2 * Real.pi * Complex.I * h)‖ ≤ 1 / ((r : ℝ) + 1)

/-! ### Integrals over `[0, 1]` -/

/-- `∫_0^1 e^{2πimt} dt = [m = 0]` for an integer `m` (write-up: proof of `lem:majorant`). -/
theorem integral_exp_two_pi_I_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * π * Complex.I * (m : ℂ) * (t : ℂ)) =
      if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hc : (2 * π * Complex.I * (m : ℂ) : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * (m : ℂ)) = 1 := by
      rw [show (2 * π * Complex.I * (m : ℂ) : ℂ) = m * (2 * π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [h1]

/-- `‖e^{2πimt}‖ = 1` (write-up: proof of `lem:majorant`). -/
theorem norm_exp_two_pi_I_int_mul (m : ℤ) (t : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * (m : ℂ) * (t : ℂ))‖ = 1 := by
  rw [show (2 * π * Complex.I * (m : ℂ) * (t : ℂ) : ℂ) = ((2 * π * m * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- **Fourier coefficients of a trigonometric polynomial**: `∫_0^1 V(t) e^{-2πiht} dt = V̂(h)`
for `|h| ≤ r` (write-up: `lem:majorant`, `def:onevariable`). -/
theorem integral_oneVarEval_mul_exp (r : ℕ) (V : ℤ → ℂ) {h : ℤ}
    (hh : h ∈ Finset.Icc (-(r : ℤ)) r) :
    ∫ t in (0 : ℝ)..1, oneVarEval r V (t : UnitAddCircle) *
      Complex.exp (2 * π * Complex.I * ((-h : ℤ) : ℂ) * (t : ℂ)) = V h := by
  simp_rw [oneVarEval_coe, trigSum, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ k ∈ Finset.Icc (-(r : ℤ)) r,
        ∫ t in (0 : ℝ)..1, V k * Complex.exp (2 * π * Complex.I * (k : ℂ) * (t : ℂ)) *
          Complex.exp (2 * π * Complex.I * ((-h : ℤ) : ℂ) * (t : ℂ)) =
        V k * (if k - h = 0 then 1 else 0) := by
      intro k _
      rw [← integral_exp_two_pi_I_int (k - h), ← intervalIntegral.integral_const_mul]
      congr 1
      ext t
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm]
    simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]
    simp only [Finset.sum_ite_eq', hh, ↓reduceIte]
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `∫_0^1 (1 - t) e^{-2πiht} dt = 1/(2πih)` for `h ≠ 0` (write-up: proof of
`lem:majorant`, the Fourier coefficients of `1 - {·}`). -/
theorem integral_one_sub_mul_exp {h : ℤ} (hh : h ≠ 0) :
    ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) *
      Complex.exp (2 * π * Complex.I * ((-h : ℤ) : ℂ) * (t : ℂ)) =
      1 / (2 * π * Complex.I * h) := by
  set a : ℂ := 2 * π * Complex.I * ((-h : ℤ) : ℂ) with ha
  have ha0 : a ≠ 0 := by
    have : ((-h : ℤ) : ℂ) ≠ 0 := by exact_mod_cast neg_ne_zero.mpr hh
    simp [ha, Real.pi_ne_zero, Complex.I_ne_zero, hh]
  have hexp : ∀ z : ℂ, HasDerivAt (fun w : ℂ => Complex.exp (a * w))
      (Complex.exp (a * z) * a) z := fun z =>
    ((hasDerivAt_id z).const_mul a).cexp.congr_deriv (by simp)
  set G : ℂ → ℂ := fun z => (1 - z) * Complex.exp (a * z) / a + Complex.exp (a * z) / a ^ 2
    with hG
  have hGd : ∀ z : ℂ, HasDerivAt G ((1 - z) * Complex.exp (a * z)) z := by
    intro z
    have h1 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
    have := ((h1.mul (hexp z)).div_const a).add ((hexp z).div_const (a ^ 2))
    refine this.congr_deriv ?_
    field_simp
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => G t) (f' := fun t : ℝ => ((1 - t : ℝ) : ℂ) * Complex.exp (a * t))
    (a := 0) (b := 1) (fun t _ => by
      have := (hGd t).comp_ofReal
      push_cast
      exact this)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hFTC]
  have hexpa : Complex.exp a = 1 := by
    rw [ha, show (2 * π * Complex.I * ((-h : ℤ) : ℂ) : ℂ) = ((-h : ℤ) : ℂ) * (2 * π * Complex.I) by
      ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  simp only [hG, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, sub_self,
    zero_div, zero_add, Complex.exp_zero, hexpa, sub_zero]
  rw [ha]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- `∫_0^1 (1 - t) dt = 1/2` (write-up: proof of `lem:majorant`, `Ĥ(0) = 1/2`). -/
theorem integral_one_sub_id : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
    integral_id]
  simp
  norm_num

/-! ### Reality -/

/-- A conjugate-symmetric coefficient function gives a real trigonometric polynomial
(write-up: `lem:majorant`(a), `U` is real). -/
theorem im_oneVarEval_eq_zero {r : ℕ} {V : ℤ → ℂ} (hV : ∀ h, V (-h) = (starRingEnd ℂ) (V h))
    (ξ : UnitAddCircle) : (oneVarEval r V ξ).im = 0 := by
  have hconj : (starRingEnd ℂ) (oneVarEval r V ξ) = oneVarEval r V ξ := by
    unfold oneVarEval
    rw [map_sum, ← sum_Icc_neg_reindex r]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, hV, Complex.conj_conj, neg_zsmul, circleExp_neg, Complex.conj_conj]
  exact Complex.conj_eq_iff_im.mp hconj

/-- The Fejér coefficients are conjugate-symmetric (write-up: proof of `lem:majorant`). -/
theorem fejerCoeff_neg (r : ℕ) (h : ℤ) : fejerCoeff r (-h) = (starRingEnd ℂ) (fejerCoeff r h) := by
  unfold fejerCoeff
  rw [abs_neg]
  split_ifs
  · simp [Complex.conj_ofReal]
  · simp

/-- `𝓕̂_r(0) = 1`, i.e. `∫ 𝓕_r = 1` (write-up: proof of `lem:majorant`). -/
theorem fejerCoeff_zero (r : ℕ) : fejerCoeff r 0 = 1 := by
  simp [fejerCoeff]

/-! ### The majorant -/

/-- **Trigonometric majorant of `1 - {ξ}`** (write-up: `lem:majorant`).  For
every integer `r ≥ 1` there is a trigonometric polynomial `U` of degree at most `r` with
`U ≥ 1 - {·}` and Fourier coefficients within `1/(r+1)` of those of `1 - {·}`.
Proof (write-up): from Vaaler's theorem `exists_vaaler_approx`
(`Fourier/Vaaler.lean`): `U = 1/2 - ς* + 𝓕_r/(2r+2)`, using `1 - {ξ} ≤ 1/2 - ς(ξ)` and the
coefficients of the Fejér kernel. -/
theorem exists_isFracMajorant (r : ℕ) (hr : 1 ≤ r) : ∃ U : ℤ → ℂ, IsFracMajorant r U := by
  obtain ⟨S, hS0, hSneg, hS⟩ := exists_vaaler_approx r hr
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set c : ℝ := 1 / (2 * (r : ℝ) + 2) with hc
  have hc2 : 2 * c = 1 / ((r : ℝ) + 1) := by rw [hc]; field_simp
  set U : ℤ → ℂ := fun h => (if h = 0 then (1 / 2 : ℂ) else 0) - S h + (c : ℂ) * fejerCoeff r h
    with hU
  have hmem0 : (0 : ℤ) ∈ Finset.Icc (-(r : ℤ)) r := by rw [Finset.mem_Icc]; omega
  -- coefficients
  have hUneg : ∀ h, U (-h) = (starRingEnd ℂ) (U h) := by
    intro h
    simp only [hU, neg_eq_zero, map_add, map_sub, map_mul, Complex.conj_ofReal, hSneg,
      fejerCoeff_neg]
    split_ifs <;> simp [map_ofNat]
  have hUzero : ∀ h : ℤ, (r : ℤ) < |h| → U h = 0 := by
    intro h hh
    have hh0 : h ≠ 0 := by rintro rfl; rw [abs_zero] at hh; omega
    have hf : fejerCoeff r h = 0 := by simp [fejerCoeff, not_le.mpr hh]
    simp [hU, hh0, hS0 h hh, hf]
  -- the value of `U`
  have hevalU : ∀ ξ, oneVarEval r U ξ =
      1 / 2 - oneVarEval r S ξ + (c : ℂ) * oneVarEval r (fejerCoeff r) ξ := by
    intro ξ
    unfold oneVarEval
    simp only [hU, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ite_mul,
      zero_mul, mul_assoc, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq', hmem0, ↓reduceIte, zero_smul, circleExp_zero, mul_one]
  have hreU : ∀ ξ, (oneVarEval r U ξ).re =
      1 / 2 - (oneVarEval r S ξ).re + c * (oneVarEval r (fejerCoeff r) ξ).re := by
    intro ξ
    rw [hevalU, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
    norm_num
  have him : ∀ ξ, (oneVarEval r U ξ).im = 0 := im_oneVarEval_eq_zero hUneg
  -- the lower bound off `0`
  have hle_ne : ∀ ξ, ξ ≠ 0 → 1 - frac ξ ≤ (oneVarEval r U ξ).re := by
    intro ξ hξ
    have h1 := hS ξ
    simp only [centredFrac, hξ, ↓reduceIte] at h1
    rw [abs_le] at h1
    rw [hreU]
    have : (oneVarEval r (fejerCoeff r) ξ).re / (2 * (r : ℝ) + 2) =
        c * (oneVarEval r (fejerCoeff r) ξ).re := by rw [hc]; ring
    linarith [h1.1]
  -- continuity and the value at `0`
  set u : ℝ → ℝ := fun t => (oneVarEval r U (t : UnitAddCircle)).re with hu
  have hu_tp : IsTrigPolyLE r u := ⟨U, fun t => by simp only [hu, oneVarEval_coe]⟩
  have hfrac : ∀ t ∈ Ioo (0 : ℝ) 1, frac (t : UnitAddCircle) = t :=
    fun t ht => frac_eq_of_mem_Ico ht.1.le ht.2 rfl
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1, (t : UnitAddCircle) ≠ 0 := by
    intro t ht h0
    have := hfrac t ht
    rw [h0, frac_zero] at this
    linarith [ht.1]
  have hle_u : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ≤ u t := by
    intro t ht
    have := hle_ne _ (hne t ht)
    rwa [hfrac t ht] at this
  have hle0 : 1 ≤ (oneVarEval r U 0).re := by
    have hu0 : u 0 = (oneVarEval r U 0).re := by simp [hu]
    have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝 1) := by
      have hc1 : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
      have := (hc1.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have h2 : Tendsto u (𝓝[>] 0) (𝓝 (u 0)) :=
      (hu_tp.continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : (fun t : ℝ => 1 - t) ≤ᶠ[𝓝[>] 0] u := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      exact hle_u t ht
    rw [← hu0]
    exact le_of_tendsto_of_tendsto h1 h2 h3
  have hle : ∀ ξ, 1 - frac ξ ≤ (oneVarEval r U ξ).re := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ
      rw [frac_zero, sub_zero]
      exact hle0
    · exact hle_ne ξ hξ
  -- integrals
  set F : ℝ → ℝ := fun t => (oneVarEval r (fejerCoeff r) (t : UnitAddCircle)).re with hF
  have hF_tp : IsTrigPolyLE r F := ⟨fejerCoeff r, fun t => by simp only [hF, oneVarEval_coe]⟩
  have hU_real : ∀ t : ℝ, oneVarEval r U (t : UnitAddCircle) = (u t : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr (him _))).symm
  have hF_real : ∀ t : ℝ, oneVarEval r (fejerCoeff r) (t : UnitAddCircle) = (F t : ℂ) := fun t =>
    (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
      (im_oneVarEval_eq_zero (fejerCoeff_neg r) _))).symm
  have hint_real : ∀ (g : ℝ → ℝ) (V : ℤ → ℂ),
      (∀ t : ℝ, oneVarEval r V (t : UnitAddCircle) = (g t : ℂ)) →
      ∫ t in (0 : ℝ)..1, g t = (V 0).re := by
    intro g V hgV
    have := integral_oneVarEval_mul_exp r V hmem0
    simp only [neg_zero, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, hgV,
      intervalIntegral.integral_ofReal] at this
    rw [← this, Complex.ofReal_re]
  have hint_u : ∫ t in (0 : ℝ)..1, u t = (U 0).re := hint_real u U hU_real
  have hint_F : ∫ t in (0 : ℝ)..1, F t = 1 := by
    rw [hint_real F (fejerCoeff r) hF_real, fejerCoeff_zero, Complex.one_re]
  have hD_le : ∀ t ∈ Ioo (0 : ℝ) 1, u t - (1 - t) ≤ F t / ((r : ℝ) + 1) := by
    intro t ht
    have h1 := hS (t : UnitAddCircle)
    simp only [centredFrac, hne t ht, ↓reduceIte, hfrac t ht] at h1
    rw [abs_le] at h1
    simp only [hu, hF]
    rw [hreU]
    have : (oneVarEval r (fejerCoeff r) (t : UnitAddCircle)).re / (2 * (r : ℝ) + 2) =
        c * (oneVarEval r (fejerCoeff r) (t : UnitAddCircle)).re := by rw [hc]; ring
    have h2 : (oneVarEval r (fejerCoeff r) (t : UnitAddCircle)).re / ((r : ℝ) + 1) =
        2 * c * (oneVarEval r (fejerCoeff r) (t : UnitAddCircle)).re := by rw [hc2]; ring
    rw [h2]
    linarith [h1.2]
  have hu_int : IntervalIntegrable u volume 0 1 := hu_tp.continuous.intervalIntegrable _ _
  have hD_int : IntervalIntegrable (fun t => u t - (1 - t)) volume 0 1 :=
    (hu_tp.continuous.sub (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have h1t : IntervalIntegrable (fun t : ℝ => 1 - t) volume 0 1 :=
    (continuous_const.sub continuous_id).intervalIntegrable _ _
  have hint_D : ∫ t in (0 : ℝ)..1, (u t - (1 - t)) = (U 0).re - 1 / 2 := by
    rw [intervalIntegral.integral_sub hu_int h1t, hint_u, integral_one_sub_id]
  have hint_D_le : ∫ t in (0 : ℝ)..1, (u t - (1 - t)) ≤ 1 / ((r : ℝ) + 1) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one hD_int
      ((hF_tp.continuous.div_const _).intervalIntegrable _ _) hD_le
    rwa [intervalIntegral.integral_div, hint_F] at this
  have hint_D_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (u t - (1 - t)) := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
      (f := fun _ => (0 : ℝ)) intervalIntegrable_const hD_int
      (fun t ht => sub_nonneg.mpr (hle_u t ht))
    simpa using this
  -- `U(0)` is real
  have hU0 : U 0 = ((U 0).re : ℂ) := by
    have := hUneg 0
    rw [neg_zero] at this
    exact (Complex.conj_eq_iff_re.mp this.symm).symm
  refine ⟨U, ⟨hUzero, hUneg, him, hle, ?_, ?_⟩⟩
  · -- `|Û(0) - 1/2| ≤ 1/(r+1)`
    rw [hU0, show ((U 0).re : ℂ) - 1 / 2 = (((U 0).re - 1 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · -- `|Û(h) - 1/(2πih)| ≤ 1/(r+1)`
    intro h hh0 hhr
    have hmem : h ∈ Finset.Icc (-(r : ℤ)) r := by
      rw [Finset.mem_Icc]; constructor <;> [linarith [neg_abs_le h]; linarith [le_abs_self h]]
    have h1 := integral_oneVarEval_mul_exp r U hmem
    have h2 := integral_one_sub_mul_exp hh0
    have hdiff : U h - 1 / (2 * π * Complex.I * h) =
        ∫ t in (0 : ℝ)..1, ((u t - (1 - t) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * ((-h : ℤ) : ℂ) * (t : ℂ)) := by
      rw [← h1, ← h2, ← intervalIntegral.integral_sub]
      · congr 1
        ext t
        rw [hU_real]
        push_cast
        ring
      · exact Continuous.intervalIntegrable (by
          simp only [hU_real]; exact (Complex.continuous_ofReal.comp hu_tp.continuous).mul
            (by fun_prop)) _ _
      · exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hdiff]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
    refine le_trans ?_ hint_D_le
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ?_ hD_int ?_
    · have hDc : Continuous (fun t => u t - (1 - t)) :=
        hu_tp.continuous.sub (continuous_const.sub continuous_id)
      exact Continuous.intervalIntegrable
        ((Complex.continuous_ofReal.comp hDc).mul (by fun_prop)).norm _ _
    · intro t ht
      rw [norm_mul, norm_exp_two_pi_I_int_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hle_u t ht))]

end DembowskiOstrom
