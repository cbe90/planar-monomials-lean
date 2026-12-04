module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import DembowskiOstrom.Fourier.TrigPoly
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

@[expose] public section

/-!
# Integrals of trigonometric polynomials over `𝕋_n`; the sixth moment

Write-up: `fourier.tex`, Section "Trigonometric polynomials in several variables"
(`def:trigpol`: `P̂(W) = ∫ P(u) e(-W·u) du`; `lem:trig`(b): `P̂(0) = ∫ P`; `lem:sixth`).

Integrals over `𝕋_n = Torus n` are taken with respect to `volume`, the product of the
Haar probability measures of `UnitAddCircle`.
-/

namespace DembowskiOstrom

open CyclicPoly MeasureTheory

variable {p n : ℕ}

/-- `ξ ↦ e(ξ)` is continuous. -/
theorem continuous_circleExp : Continuous circleExp :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

/-- `u ↦ W · u` is continuous. -/
theorem continuous_dotT [NeZero n] (W : CyclicPoly n) : Continuous (dotT W) := by
  unfold dotT
  exact continuous_finsetSum _ fun a _ => (continuous_zsmul (W.coeff a)).comp (continuous_apply a)

/-- Continuous functions on `𝕋_n` are integrable. -/
theorem integrable_of_continuous_torus [NeZero n] {E : Type*} [NormedAddCommGroup E]
    {f : Torus n → E} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (IsClosed.isCompact (isClosed_tsupport f))

/-- `e(t mod 1) = exp(2πit)` written as `exp((2πi) t)`. -/
theorem circleExp_coe_eq_exp_mul (t : ℝ) :
    circleExp (t : UnitAddCircle) = Complex.exp ((2 * Real.pi * Complex.I) * t) := by
  rw [circleExp_coe]

/-- **Integrals of characters of `ℝ/ℤ`**: `∫ e(kξ) dξ = [k = 0]`. -/
theorem integral_circleExp_zsmul (k : ℤ) :
    ∫ ξ : UnitAddCircle, circleExp (k • ξ) = if k = 0 then 1 else 0 := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [zero_add]
  have h : ∀ t : ℝ, circleExp (k • (t : UnitAddCircle)) =
      Complex.exp (((2 * Real.pi * Complex.I) * k) * t) := by
    intro t
    rw [← AddCircle.coe_zsmul, circleExp_coe_eq_exp_mul, zsmul_eq_mul]
    push_cast
    ring_nf
  simp_rw [h]
  split_ifs with hk
  · subst hk
    simp
  · have hc : (2 * Real.pi * Complex.I) * k ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, this]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I) * k) = 1 := by
      rw [show (2 * Real.pi * Complex.I) * k = k * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [h1]

/-- `e(∑_a ξ_a) = ∏_a e(ξ_a)`. -/
theorem circleExp_sum {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle) :
    circleExp (∑ i ∈ s, f i) = ∏ i ∈ s, circleExp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleExp_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, circleExp_add, ih]

/-- **Integrals of characters of `𝕋_n`**: `∫ e(W · u) du = [W = 0]`. -/
theorem integral_circleExp_dotT [NeZero n] (W : CyclicPoly n) :
    ∫ u : Torus n, circleExp (dotT W u) = if W = 0 then 1 else 0 := by
  have h : ∀ u : Torus n, circleExp (dotT W u) = ∏ a, circleExp (W.coeff a • u a) := by
    intro u
    rw [dotT, circleExp_sum]
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (fun a (ξ : UnitAddCircle) =>
    circleExp (W.coeff a • ξ))]
  simp_rw [integral_circleExp_zsmul]
  rw [Finset.prod_boole]
  have hW : (∀ a ∈ (Finset.univ : Finset (ZMod n)), W.coeff a = 0) ↔ W = 0 := by
    constructor
    · intro h
      exact AddMonoidAlgebra.ext (Finsupp.ext fun a => by simpa using h a (Finset.mem_univ a))
    · rintro rfl a _
      simp
  simp only [hW]

namespace TrigPoly

/-- **The coefficients are determined by the function** (write-up:
`def:trigpol`): `P̂(W) = ∫_{𝕋_n} P(u) e(-W·u) du`. -/
theorem integral_eval_mul_circleExp_neg [NeZero n] (P : TrigPoly n) (W : CyclicPoly n) :
    ∫ u : Torus n, P.eval u * circleExp (-dotT W u) = P.coeff W := by
  classical
  have h : ∀ u : Torus n, P.eval u * circleExp (-dotT W u) =
      ∑ V ∈ P.coeff.support, P.coeff V * circleExp (dotT (V - W) u) := by
    intro u
    rw [eval, Finsupp.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [sub_eq_add_neg, dotT_add, mul_assoc, ← circleExp_add]
    congr 3
    have := dotT_add W (-W) u
    rw [add_neg_cancel, dotT_zero] at this
    exact (eq_neg_of_add_eq_zero_right this.symm).symm
  simp_rw [h]
  rw [integral_finsetSum _ fun V _ => integrable_of_continuous_torus
    (f := fun u : Torus n => P.coeff V * circleExp (dotT (V - W) u))
    (continuous_const.mul (continuous_circleExp.comp (continuous_dotT _)))]
  simp_rw [integral_const_mul, integral_circleExp_dotT, sub_eq_zero]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with hW
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hW).symm

/-- `∫_{𝕋_n} P(u) du = P̂(0)` (write-up: `def:trigpol`, `lem:trig`(b)). -/
theorem integral_eval [NeZero n] (P : TrigPoly n) :
    ∫ u : Torus n, P.eval u = P.coeff 0 := by
  have := integral_eval_mul_circleExp_neg P 0
  simpa [dotT_zero, circleExp_zero] using this

end TrigPoly

/-- `sin(2πu) = Im e(u)` at `u = t mod 1`. -/
theorem sinT_coe (t : ℝ) : sinT (t : UnitAddCircle) = Real.sin (2 * Real.pi * t) := by
  rw [sinT, circleExp_coe, show (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- `|sin(2πu)| ≤ 1`. -/
theorem abs_sinT_le_one (u : UnitAddCircle) : |sinT u| ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  exact (sinT_coe t).symm ▸ Real.abs_sin_le_one _

/-- `u ↦ sin(2πu)` is continuous. -/
theorem continuous_sinT : Continuous sinT :=
  Complex.continuous_im.comp continuous_circleExp

/-- **The one-variable exponential moment**: `∫ exp(a sin 2πξ) dξ ≤ exp(a²/2)`
(write-up: proof of `lem:sixth`). -/
theorem integral_exp_mul_sinT_le (a : ℝ) :
    ∫ ξ : UnitAddCircle, Real.exp (a * sinT ξ) ≤ Real.exp (a ^ 2 / 2) := by
  rw [← UnitAddCircle.intervalIntegral_preimage 0]
  simp only [zero_add, sinT_coe]
  set F : ℝ → ℝ → ℝ := fun b t => Real.exp (b * Real.sin (2 * Real.pi * t))
  have hcont : ∀ b, Continuous (F b) := fun b =>
    Real.continuous_exp.comp (continuous_const.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hsym : ∫ t in (0 : ℝ)..1, F a t = ∫ t in (0 : ℝ)..1, F (-a) t := by
    have := intervalIntegral.integral_comp_sub_left (F a) (a := 0) (b := 1) 1
    simp only [sub_self, sub_zero] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [F]
    congr 1
    rw [show 2 * Real.pi * (1 - t) = -(2 * Real.pi * t) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_neg]
    ring
  have hcosh : ∫ t in (0 : ℝ)..1, F a t =
      ∫ t in (0 : ℝ)..1, Real.cosh (a * Real.sin (2 * Real.pi * t)) := by
    have hadd := intervalIntegral.integral_add
      ((hcont a).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
      ((hcont (-a)).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    have hdiv := intervalIntegral.integral_div (a := 0) (b := 1) (μ := MeasureTheory.volume)
      (2 : ℝ) (fun x => F a x + F (-a) x)
    have hc : ∫ t in (0 : ℝ)..1, Real.cosh (a * Real.sin (2 * Real.pi * t)) =
        ∫ t in (0 : ℝ)..1, (F a t + F (-a) t) / 2 := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [F, Real.cosh_eq, neg_mul]
    rw [hc, hdiv, hadd]
    linarith [hsym]
  rw [show (fun t : ℝ => Real.exp (a * Real.sin (2 * Real.pi * t))) = F a from rfl, hcosh]
  calc ∫ t in (0 : ℝ)..1, Real.cosh (a * Real.sin (2 * Real.pi * t))
      ≤ ∫ t in (0 : ℝ)..1, Real.exp (a ^ 2 / 2) := by
        refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun t _ => ?_
        · exact (Real.continuous_cosh.comp (continuous_const.mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
        · exact intervalIntegrable_const
        · refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
          have hs : Real.sin (2 * Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
          have : (a * Real.sin (2 * Real.pi * t)) ^ 2 ≤ a ^ 2 := by
            rw [mul_pow]
            nlinarith [sq_nonneg a]
          linarith
    _ = Real.exp (a ^ 2 / 2) := by simp

/-- **The exponential moment of `φ`** (write-up: proof of `lem:sixth`):
`∫ exp(s φ(u)) du ≤ exp(s² ∑ r_g²/2)` for `φ(u) = ∑_g r_g sin(2π u_g)`. -/
theorem integral_exp_mul_sum_sinT_le [NeZero n] (r : ZMod n → ℝ) (s : ℝ) :
    ∫ u : Torus n, Real.exp (s * ∑ g, r g * sinT (u g)) ≤
      Real.exp (s ^ 2 * ∑ g, r g ^ 2 / 2) := by
  have h : ∀ u : Torus n, Real.exp (s * ∑ g, r g * sinT (u g)) =
      ∏ g, Real.exp (s * r g * sinT (u g)) := by
    intro u
    rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun g _ => by ring_nf
  simp_rw [h]
  rw [integral_fintype_prod_volume_eq_prod (fun g (ξ : UnitAddCircle) =>
    Real.exp (s * r g * sinT ξ))]
  calc ∏ g, ∫ ξ : UnitAddCircle, Real.exp (s * r g * sinT ξ)
      ≤ ∏ g, Real.exp ((s * r g) ^ 2 / 2) := by
        refine Finset.prod_le_prod₀ (fun g _ => integral_nonneg fun ξ => (Real.exp_pos _).le)
          fun g _ => integral_exp_mul_sinT_le (s * r g)
    _ = Real.exp (s ^ 2 * ∑ g, r g ^ 2 / 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun g _ => by ring

/-- The constant `C₂ = 6! · 2 e^{3/2}` of `lem:sixth`. -/
noncomputable def fourierC₂ : ℝ :=
  (Nat.factorial 6 : ℝ) * 2 * Real.exp (3 / 2)

/-- **Sixth moment of a sine sum** (write-up: `lem:sixth`).  If
`∑_g r_g² ≤ 1` and `φ(u) = ∑_g r_g sin(2π u_g)`, then `∫_{𝕋_n} (1 + φ)^6 ≤ C₂`. -/
theorem integral_one_add_sum_sinT_pow_six_le [NeZero n] (r : ZMod n → ℝ)
    (hr : ∑ g, r g ^ 2 ≤ 1) :
    ∫ u : Torus n, (1 + ∑ g, r g * sinT (u g)) ^ 6 ≤ fourierC₂ := by
  set φ : Torus n → ℝ := fun u => ∑ g, r g * sinT (u g) with hφ
  have hφc : Continuous φ := continuous_finsetSum _ fun g _ =>
    continuous_const.mul (continuous_sinT.comp (continuous_apply g))
  -- pointwise bound
  have hpt : ∀ u, (1 + φ u) ^ 6 ≤
      (Nat.factorial 6 : ℝ) * Real.exp 1 * (Real.exp (φ u) + Real.exp (-φ u)) := by
    intro u
    have h1 : |1 + φ u| ^ 6 / (Nat.factorial 6 : ℝ) ≤ Real.exp |1 + φ u| :=
      Real.pow_div_factorial_le_exp _ (abs_nonneg _) 6
    have h2 : Real.exp |1 + φ u| ≤ Real.exp 1 * (Real.exp (φ u) + Real.exp (-φ u)) := by
      have h3 : |1 + φ u| ≤ 1 + |φ u| := (abs_add_le _ _).trans (by simp)
      have h4 : Real.exp |φ u| ≤ Real.exp (φ u) + Real.exp (-φ u) := by
        rcases abs_choice (φ u) with h | h <;> rw [h] <;> linarith [Real.exp_pos (φ u),
          Real.exp_pos (-φ u)]
      calc Real.exp |1 + φ u| ≤ Real.exp (1 + |φ u|) := Real.exp_le_exp.mpr h3
        _ = Real.exp 1 * Real.exp |φ u| := Real.exp_add _ _
        _ ≤ _ := by gcongr
    have h6 : (1 + φ u) ^ 6 = |1 + φ u| ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
    have hf : (0 : ℝ) < Nat.factorial 6 := by positivity
    rw [h6]
    rw [div_le_iff₀ hf] at h1
    nlinarith [h1, h2]
  have hexp : ∀ s : ℝ, s ^ 2 = 1 → ∫ u : Torus n, Real.exp (s * φ u) ≤ Real.exp (1 / 2) := by
    intro s hs
    refine (integral_exp_mul_sum_sinT_le r s).trans (Real.exp_le_exp.mpr ?_)
    rw [hs, one_mul, ← Finset.sum_div]
    linarith
  have hi1 : Integrable fun u : Torus n => Real.exp (φ u) :=
    integrable_of_continuous_torus (Real.continuous_exp.comp hφc)
  have hi2 : Integrable fun u : Torus n => Real.exp (-φ u) :=
    integrable_of_continuous_torus (Real.continuous_exp.comp hφc.neg)
  calc ∫ u : Torus n, (1 + φ u) ^ 6
      ≤ ∫ u : Torus n, (Nat.factorial 6 : ℝ) * Real.exp 1 *
          (Real.exp (φ u) + Real.exp (-φ u)) := by
        refine integral_mono (integrable_of_continuous_torus
          ((continuous_const.add hφc).pow 6)) ((hi1.add hi2).const_mul _) hpt
    _ = (Nat.factorial 6 : ℝ) * Real.exp 1 *
          ((∫ u : Torus n, Real.exp (φ u)) + ∫ u : Torus n, Real.exp (-φ u)) := by
        rw [integral_const_mul, integral_add hi1 hi2]
    _ ≤ (Nat.factorial 6 : ℝ) * Real.exp 1 * (Real.exp (1 / 2) + Real.exp (1 / 2)) := by
        have e1 := hexp 1 (by norm_num)
        have e2 := hexp (-1) (by norm_num)
        simp only [one_mul, neg_one_mul] at e1 e2
        gcongr
    _ = fourierC₂ := by
        rw [fourierC₂, show Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) by
          rw [← Real.exp_add]; norm_num]
        ring

end DembowskiOstrom
