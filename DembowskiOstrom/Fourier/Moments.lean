module

public import DembowskiOstrom.Fourier.Weights
public import DembowskiOstrom.Fourier.TrigIntegral
public import DembowskiOstrom.PrimeFactors.DigitsSetup
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-!
# The functions `q_l`, `F_l`; comparison with the uniform distribution; moments

Write-up: `fourier.tex`, Section "The modified random element", first part
(`q_l`, `F_l` and their norms, `lem:comparison`, `lem:moments`).

Throughout, `Z = Y₀ + t` for a fixed `t ∈ ℤ/Nℤ`, i.e. the function `X ↦ d X(p) + t` of the
value `X` of `Ξ`, and expectations are over `Ξ` (`FinDist.expect`).
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly MeasureTheory

variable {p n : ℕ}

/-! ### Complex-valued expectations -/

namespace FinDist

variable {α : Type*}

/-- `𝔼(c f) = c 𝔼 f` for complex-valued `f`. -/
theorem expect_mul_left_complex (X : FinDist α) (c : ℂ) (f : α → ℂ) :
    X.expect (fun a => c * f a) = c * X.expect f := by
  simp only [FinDist.expect, Finset.mul_sum, mul_smul_comm]

/-- Linearity of the expectation over finite sums, for any real vector space of values. -/
theorem expect_finsetSum {M : Type*} [AddCommMonoid M] [Module ℝ M] {ι : Type*}
    (X : FinDist α) (s : Finset ι) (f : ι → α → M) :
    X.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, X.expect (f i) := by
  simp only [FinDist.expect, Finset.smul_sum]
  exact Finset.sum_comm

/-- The expectation of the constant `1 ∈ ℂ`. -/
theorem expect_one_complex (X : FinDist α) : X.expect (fun _ => (1 : ℂ)) = 1 := by
  simp only [FinDist.expect, ← Finset.sum_smul, X.sum_wt, one_smul]

end FinDist

namespace TrigPoly

/-- `(P^j)(u) = P(u)^j`. -/
theorem eval_pow [NeZero n] (P : TrigPoly n) (j : ℕ) (u : Torus n) :
    (P ^ j).eval u = P.eval u ^ j := by
  induction j with
  | zero => simp [eval_one]
  | succ j ih => rw [pow_succ, eval_mul, ih, pow_succ]

end TrigPoly

/-- The frequency `f = h p^g ∈ ℤ/Nℤ` for `h ∈ ℤ`, `g ∈ ℤ/nℤ`. -/
noncomputable def fourierFreq (p n : ℕ) (h : ℤ) (g : ZMod n) : ZMod (p ^ n - 1) :=
  (h : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ g.val

/-- **Comparison with the uniform distribution** (write-up: `lem:comparison`).  Let
`t ∈ ℤ/Nℤ`, `Z = Y₀ + t`, `P` a trigonometric polynomial with `deg P ≤ 6`, and `f = h p^g`
with `|h| ≤ R`.  Then `|𝔼(e(fZ/N) P(x(Z))) - c_f(P)| ≤ E^{-4} ‖P‖₁`. -/
theorem FourierSetup.norm_expect_sub_gridCoeff_le [NeZero n] (S : FourierSetup p n)
    (t : ZMod (p ^ n - 1)) (P : TrigPoly n) (hP : P.deg ≤ 6) (h : ℤ) (hh : |h| ≤ S.R)
    (g : ZMod n) :
    ‖S.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (S.Y₀ X + t))) *
        P.eval (toConfig p n (S.Y₀ X + t))) - gridCoeff p n (fourierFreq p n h g) P‖ ≤
      (S.E ^ 4)⁻¹ * P.norm1 := by
  have hp : 2 ≤ p := by have := S.eleven_le; omega
  set f := fourierFreq p n h g with hf
  have h1 : ∀ X, circleExp (divN p n (f * (S.Y₀ X + t))) * P.eval (toConfig p n (S.Y₀ X + t)) =
      ∑ W ∈ P.coeff.support,
        P.coeff W * circleExp (divN p n ((f + evalAtP p n W) * (S.Y₀ X + t))) := by
    intro X
    rw [eval, Finsupp.mul_sum]
    refine Finset.sum_congr rfl fun W _ => ?_
    dsimp only
    rw [circleExp_dotT_toConfig hp, add_mul, divN_add hp, circleExp_add]
    ring
  simp_rw [h1]
  rw [FinDist.expect_finsetSum, gridCoeff_eq_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [norm1_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun W hW => ?_
  rw [FinDist.expect_mul_left_complex]
  by_cases hW0 : evalAtP p n W = -f
  · simp only [hW0, ↓reduceIte, add_neg_cancel, zero_mul]
    rw [show divN p n 0 = 0 by simp [divN], circleExp_zero, FinDist.expect_one_complex, mul_one,
      sub_self, norm_zero]
    positivity
  · rw [ite_eq_right hW0, sub_zero, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    set a := f + evalAtP p n W with ha
    have hshift : ∀ X, circleExp (divN p n (a * (S.Y₀ X + t))) =
        circleExp (divN p n (a * t)) * circleExp (divN p n (a * (S.d * evalAtP p n X))) := by
      intro X
      rw [mul_add, divN_add hp, circleExp_add, mul_comm (circleExp _)]
      rfl
    simp_rw [hshift]
    rw [FinDist.expect_mul_left_complex, norm_mul, norm_circleExp, one_mul]
    have hA : monomial g h + W ∈ classA n (⌈S.E⌉₊ : ℝ) := by
      refine ⟨h, ?_, g, W, (l1Norm_le_deg hW).trans hP, rfl⟩
      have : (|h| : ℤ) ≤ (⌈S.E⌉₊ : ℤ) := hh
      exact_mod_cast this
    have hAp : evalAtP p n (monomial g h + W) = a := by
      rw [evalAtP_add, evalAtP_monomial, ha, hf]
      rfl
    have hne : evalAtP p n (monomial g h + W) ≠ 0 := by
      rw [hAp, ha]
      intro h0
      apply hW0
      linear_combination h0
    have := S.smallCoeff _ hA hne
    rw [hAp] at this
    exact this

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- `q_l = P_l / (4 E^{1/3})`, a trigonometric polynomial. -/
noncomputable def q (l : ZMod n) : TrigPoly n :=
  (((4 * W.E ^ ((1 : ℝ) / 3))⁻¹ : ℝ) : ℂ) • W.trigP l

/-- The (real) values of `q_l`. -/
noncomputable def qR (l : ZMod n) (u : Torus n) : ℝ := ((W.q l).eval u).re

/-- `F_l = min(1, q_l)`. -/
noncomputable def F (l : ZMod n) (u : Torus n) : ℝ := min 1 (W.qR l u)

/-- The constant `C₅ = (C₂ + 729)/64` of `lem:moments`. -/
noncomputable def _root_.DembowskiOstrom.fourierC₅ : ℝ := (fourierC₂ + 729) / 64

/-- `E^{1/3} > 0`. -/
theorem E_rpow_pos (x : ℝ) : 0 < W.E ^ x := Real.rpow_pos_of_pos (by linarith [W.two_le_E]) x

/-- The value `q_l(u) = (1 + φ_l(u))² / (4E^{1/3})`. -/
theorem qR_eq (l : ZMod n) (u : Torus n) :
    W.qR l u = (1 + ∑ g, W.beta (g + l) * sinT (u g)) ^ 2 / (4 * W.E ^ ((1 : ℝ) / 3)) := by
  rw [qR, q, eval_smul, eval_trigP]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- `q_l` is real and nonnegative: `q_l(u) = qR_l(u) ≥ 0`. -/
theorem eval_q (l : ZMod n) (u : Torus n) :
    (W.q l).eval u = (W.qR l u : ℂ) ∧ 0 ≤ W.qR l u := by
  have hE := W.E_rpow_pos ((1 : ℝ) / 3)
  refine ⟨?_, ?_⟩
  · rw [qR_eq, q, eval_smul, eval_trigP, ← Complex.ofReal_mul]
    congr 1
    ring
  · rw [qR_eq]
    positivity

/-- `0 ≤ F_l ≤ 1`. -/
theorem F_mem_Icc (l : ZMod n) (u : Torus n) : 0 ≤ W.F l u ∧ W.F l u ≤ 1 :=
  ⟨le_min zero_le_one (W.eval_q l u).2, min_le_left _ _⟩

/-- `q_l` has degree `≤ 2` and `‖q_l‖₁ ≤ 3E^{2/3}`; `q_l q_{l'}` has degree `≤ 4` and
`‖q_l q_{l'}‖₁ ≤ 9E^{4/3}` (write-up: beginning of `sec:update`). -/
theorem q_deg_norm1 (l l' : ZMod n) :
    (W.q l).deg ≤ 2 ∧ (W.q l).norm1 ≤ 3 * W.E ^ ((2 : ℝ) / 3) ∧
      (W.q l * W.q l').deg ≤ 4 ∧ (W.q l * W.q l').norm1 ≤ 9 * W.E ^ ((4 : ℝ) / 3) := by
  have hE := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  have hc := W.E_rpow_pos ((1 : ℝ) / 3)
  -- the scalar `(4E^{1/3})⁻¹`
  have hdeg : ∀ l, (W.q l).deg ≤ 2 := fun l =>
    (deg_smul_le_and_norm1_smul _ _).1.trans (W.deg_norm1_one_add_phi_pow l 2).1
  have hnorm : ∀ l, (W.q l).norm1 ≤ 9 / 4 * W.E ^ ((2 : ℝ) / 3) := by
    intro l
    rw [q, (deg_smul_le_and_norm1_smul _ _).2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have h1 := (W.deg_norm1_one_add_phi_pow l 2).2
    have h2 : (3 * Real.sqrt W.E) ^ 2 = 9 * W.E := by
      rw [mul_pow, Real.sq_sqrt hE0.le]; ring
    rw [h2] at h1
    have h3 : W.E = W.E ^ ((1 : ℝ) / 3) * W.E ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hE0]; norm_num
    calc (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ * (W.trigP l).norm1
        ≤ (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ * (9 * W.E) := by
          gcongr
          exact h1
      _ = (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ * (9 * (W.E ^ ((1 : ℝ) / 3) * W.E ^ ((2 : ℝ) / 3))) := by
          rw [← h3]
      _ = 9 / 4 * W.E ^ ((2 : ℝ) / 3) := by
          field_simp
  have hE23 := W.E_rpow_pos ((2 : ℝ) / 3)
  refine ⟨hdeg l, (hnorm l).trans (by linarith), (deg_mul_le _ _).trans (by
    have := hdeg l; have := hdeg l'; omega), ?_⟩
  refine (norm1_mul_le _ _).trans ?_
  have h4 : W.E ^ ((4 : ℝ) / 3) = W.E ^ ((2 : ℝ) / 3) * W.E ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hE0]; norm_num
  rw [h4]
  have := hnorm l
  have := hnorm l'
  have h0 := norm1_nonneg (W.q l)
  have h0' := norm1_nonneg (W.q l')
  nlinarith

/-- `q_l³ = (1 + φ_l)⁶ / (64 E)`. -/
theorem qR_cube_eq (l : ZMod n) (u : Torus n) :
    W.qR l u ^ 3 = (1 + ∑ g, W.beta (g + l) * sinT (u g)) ^ 6 / (64 * W.E) := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  have h3 : (W.E ^ ((1 : ℝ) / 3)) ^ 3 = W.E := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE0.le]; norm_num
  rw [qR_eq, div_pow, mul_pow, h3]
  ring

/-- **Third moment of `q_l`** (write-up: `lem:moments`(a)): `𝔼 q_l(x(Z))³ ≤ C₅ E⁻¹`. -/
theorem expect_qR_cube_le (t : ZMod (p ^ n - 1)) (l : ZMod n) :
    W.Xi.expect (fun X => W.qR l (toConfig p n (W.Y₀ X + t)) ^ 3) ≤ fourierC₅ / W.E := by
  have hE := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  have hp : 11 ≤ p := W.eleven_le
  set φ : Torus n → ℝ := fun u => ∑ g, W.beta (g + l) * sinT (u g) with hφ
  set P6 := (1 + W.phi l) ^ 6 with hP6
  have hP6eval : ∀ u, P6.eval u = (((1 + φ u) ^ 6 : ℝ) : ℂ) := by
    intro u
    rw [hP6, eval_pow, eval_add, eval_one, eval_phi]
    simp [hφ]
  have hdeg := (W.deg_norm1_one_add_phi_pow l 6).1
  have hnorm := (W.deg_norm1_one_add_phi_pow l 6).2
  have hnorm' : P6.norm1 ≤ 729 * W.E ^ 3 := by
    refine hnorm.trans (le_of_eq ?_)
    rw [mul_pow, show (Real.sqrt W.E) ^ 6 = (Real.sqrt W.E ^ 2) ^ 3 by ring,
      Real.sq_sqrt hE0.le]
    norm_num
  -- comparison with `h = 0`
  have hcmp := W.toFourierSetup.norm_expect_sub_gridCoeff_le t P6 hdeg 0 (by simp) 0
  have hf0 : fourierFreq p n 0 0 = 0 := by simp [fourierFreq]
  simp only [hf0, zero_mul, show divN p n 0 = 0 by simp [divN], circleExp_zero, one_mul] at hcmp
  -- `c_0(P6) = ∫ P6 ≤ C₂`
  have hc0 : gridCoeff p n 0 P6 = (((∫ u : Torus n, (1 + φ u) ^ 6) : ℝ) : ℂ) := by
    rw [gridCoeff_zero_of_deg_le_eight hp (hdeg.trans (by norm_num)), ← TrigPoly.integral_eval]
    exact (integral_congr_ae (Filter.Eventually.of_forall hP6eval)).trans integral_ofReal
  have hint : ∫ u : Torus n, (1 + φ u) ^ 6 ≤ fourierC₂ := by
    have hr : ∑ g, W.beta (g + l) ^ 2 ≤ 1 := by
      rw [W.sum_shift l (fun t => t ^ 2), W.sum_beta_sq]
    exact integral_one_add_sum_sinT_pow_six_le _ hr
  rw [hc0] at hcmp
  simp_rw [hP6eval] at hcmp
  rw [FinDist.expect_ofReal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcmp
  have hbound : W.Xi.expect (fun X => (1 + φ (toConfig p n (W.Y₀ X + t))) ^ 6) ≤
      fourierC₂ + 729 / W.E := by
    have h1 := (abs_le.mp hcmp).2
    have h2 : (W.E ^ 4)⁻¹ * P6.norm1 ≤ 729 / W.E := by
      calc (W.E ^ 4)⁻¹ * P6.norm1 ≤ (W.E ^ 4)⁻¹ * (729 * W.E ^ 3) := by gcongr
        _ = 729 / W.E := by field_simp
    linarith
  simp_rw [qR_cube_eq]
  have hexp : W.Xi.expect (fun X => (1 + φ (toConfig p n (W.Y₀ X + t))) ^ 6 / (64 * W.E)) =
      W.Xi.expect (fun X => (1 + φ (toConfig p n (W.Y₀ X + t))) ^ 6) / (64 * W.E) := by
    simp_rw [div_eq_mul_inv]
    rw [show (fun X => (1 + φ (toConfig p n (W.Y₀ X + t))) ^ 6 * (64 * W.E)⁻¹) =
      (fun X => (64 * W.E)⁻¹ * (1 + φ (toConfig p n (W.Y₀ X + t))) ^ 6) from
      funext fun X => mul_comm _ _, FinDist.expect_const_mul]
    ring
  rw [hexp, fourierC₅, div_le_div_iff₀ (by positivity) hE0]
  have h729 : 729 / W.E ≤ 729 := by
    rw [div_le_iff₀ hE0]; nlinarith
  nlinarith [fourierC₂]

/-- **Truncation error** (write-up: `lem:moments`(c), first part):
`0 ≤ q_l - F_l ≤ q_l³` pointwise. -/
theorem qR_sub_F_bounds (l : ZMod n) (u : Torus n) :
    0 ≤ W.qR l u - W.F l u ∧ W.qR l u - W.F l u ≤ W.qR l u ^ 3 := by
  have hq := (W.eval_q l u).2
  unfold F
  rcases le_total (W.qR l u) 1 with h | h
  · rw [min_eq_right h]
    have := pow_nonneg hq 3
    constructor <;> linarith
  · rw [min_eq_left h]
    have h2 : W.qR l u ≤ W.qR l u ^ 2 := by nlinarith
    have h3 : W.qR l u ^ 2 ≤ W.qR l u ^ 3 := by nlinarith
    constructor <;> linarith

/-- `0 ≤ q - min(1, q) ≤ q²` (write-up: proof of `lem:moments`(c)). -/
theorem qR_sub_F_le_sq (l : ZMod n) (u : Torus n) : W.qR l u - W.F l u ≤ W.qR l u ^ 2 := by
  have hq := (W.eval_q l u).2
  unfold F
  rcases le_total (W.qR l u) 1 with h | h
  · rw [min_eq_right h]
    have := sq_nonneg (W.qR l u)
    linarith
  · rw [min_eq_left h]
    have h2 : W.qR l u ≤ W.qR l u ^ 2 := by nlinarith
    linarith

/-- **Truncation error for products** (write-up: `lem:moments`(c), second part):
`0 ≤ q_l q_{l'} - F_l F_{l'} ≤ q_l³ + q_{l'}³` pointwise. -/
theorem qR_mul_sub_F_mul_bounds (l l' : ZMod n) (u : Torus n) :
    0 ≤ W.qR l u * W.qR l' u - W.F l u * W.F l' u ∧
      W.qR l u * W.qR l' u - W.F l u * W.F l' u ≤ W.qR l u ^ 3 + W.qR l' u ^ 3 := by
  have hq := (W.eval_q l u).2
  have hq' := (W.eval_q l' u).2
  have hF := W.F_mem_Icc l u
  have hF' := W.F_mem_Icc l' u
  have h1 := (W.qR_sub_F_bounds l u).1
  have h1' := (W.qR_sub_F_bounds l' u).1
  have h2 := W.qR_sub_F_le_sq l u
  have h2' := W.qR_sub_F_le_sq l' u
  set q := W.qR l u
  set q' := W.qR l' u
  set F := W.F l u
  set F' := W.F l' u
  have e : q * q' - F * F' = (q - F) * q' + F * (q' - F') := by ring
  constructor
  · rw [e]
    exact add_nonneg (mul_nonneg h1 hq') (mul_nonneg hF.1 h1')
  · rw [e]
    have hFq : F ≤ q := by linarith
    calc (q - F) * q' + F * (q' - F') ≤ q ^ 2 * q' + q * q' ^ 2 := by
          gcongr
      _ ≤ q ^ 3 + q' ^ 3 := by nlinarith [mul_nonneg (add_nonneg hq hq') (sq_nonneg (q - q'))]

/-- **First moments** (write-up: `lem:moments`(b)):
`𝔼 F_l(x(Z)) ≤ 𝔼 q_l(x(Z)) ≤ C₅^{1/3} E^{-1/3}`. -/
theorem expect_F_le_expect_qR_le (t : ZMod (p ^ n - 1)) (l : ZMod n) :
    W.Xi.expect (fun X => W.F l (toConfig p n (W.Y₀ X + t))) ≤
        W.Xi.expect (fun X => W.qR l (toConfig p n (W.Y₀ X + t))) ∧
      W.Xi.expect (fun X => W.qR l (toConfig p n (W.Y₀ X + t))) ≤
        fourierC₅ ^ ((1 : ℝ) / 3) * W.E ^ (-(1 : ℝ) / 3) := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  constructor
  · exact W.Xi.expect_mono fun X _ => by
      have := (W.qR_sub_F_bounds l (toConfig p n (W.Y₀ X + t))).1
      linarith
  · obtain ⟨e, he⟩ : ∃ e, e = W.Xi.expect (fun X => W.qR l (toConfig p n (W.Y₀ X + t))) :=
      ⟨_, rfl⟩
    rw [← he]
    have he0 : 0 ≤ e := by
      rw [he]
      have := W.Xi.expect_mono (f := fun _ => (0 : ℝ))
        (g := fun X => W.qR l (toConfig p n (W.Y₀ X + t)))
        (fun X _ => (W.eval_q l _).2)
      rw [FinDist.expect_const] at this
      exact this
    -- Jensen: `e³ ≤ 𝔼 q³ ≤ C₅/E`
    have hjensen : e ^ 3 ≤ W.Xi.expect (fun X => W.qR l (toConfig p n (W.Y₀ X + t)) ^ 3) := by
      rw [he]
      have := Real.pow_arith_mean_le_arith_mean_pow W.Xi.supp W.Xi.wt
        (fun X => W.qR l (toConfig p n (W.Y₀ X + t))) W.Xi.wt_nonneg W.Xi.sum_wt
        (fun X _ => (W.eval_q l _).2) 3
      simpa [FinDist.expect, smul_eq_mul] using this
    have h3 := hjensen.trans (W.expect_qR_cube_le t l)
    have hC5 : 0 ≤ fourierC₅ := by
      unfold fourierC₅ fourierC₂; positivity
    -- `e ≤ (C₅/E)^{1/3}`
    have hrhs : fourierC₅ ^ ((1 : ℝ) / 3) * W.E ^ (-(1 : ℝ) / 3) =
        (fourierC₅ / W.E) ^ ((1 : ℝ) / 3) := by
      rw [Real.div_rpow hC5 hE0.le, show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring,
        Real.rpow_neg hE0.le]
      exact (div_eq_mul_inv _ _).symm
    rw [hrhs]
    have h4 : e = (e ^ 3) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul he0]; norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)

/-- **Triple products** (write-up: `lem:moments`(d)):
`𝔼 F_l F_{l'} F_{l''}(x(Z)) ≤ C₅ E⁻¹`. -/
theorem expect_F_mul_F_mul_F_le (t : ZMod (p ^ n - 1)) (l l' l'' : ZMod n) :
    W.Xi.expect (fun X => W.F l (toConfig p n (W.Y₀ X + t)) *
        W.F l' (toConfig p n (W.Y₀ X + t)) * W.F l'' (toConfig p n (W.Y₀ X + t))) ≤
      fourierC₅ / W.E := by
  have hpt : ∀ u, W.F l u * W.F l' u * W.F l'' u ≤
      (W.qR l u ^ 3 + W.qR l' u ^ 3 + W.qR l'' u ^ 3) / 3 := by
    intro u
    have hq := (W.eval_q l u).2
    have hq' := (W.eval_q l' u).2
    have hq'' := (W.eval_q l'' u).2
    have hF := W.F_mem_Icc l u
    have hF' := W.F_mem_Icc l' u
    have hF'' := W.F_mem_Icc l'' u
    have h1 := (W.qR_sub_F_bounds l u).1
    have h1' := (W.qR_sub_F_bounds l' u).1
    have h1'' := (W.qR_sub_F_bounds l'' u).1
    set a := W.qR l u
    set b := W.qR l' u
    set c := W.qR l'' u
    calc W.F l u * W.F l' u * W.F l'' u ≤ a * b * c := by
          apply mul_le_mul (mul_le_mul (by linarith) (by linarith) hF'.1 hq) (by linarith)
            hF''.1 (mul_nonneg hq hq')
      _ ≤ (a ^ 3 + b ^ 3 + c ^ 3) / 3 := by
          nlinarith [mul_nonneg (add_nonneg (add_nonneg hq hq') hq'')
            (add_nonneg (add_nonneg (sq_nonneg (a - b)) (sq_nonneg (b - c))) (sq_nonneg (c - a)))]
  calc W.Xi.expect (fun X => W.F l (toConfig p n (W.Y₀ X + t)) *
        W.F l' (toConfig p n (W.Y₀ X + t)) * W.F l'' (toConfig p n (W.Y₀ X + t)))
      ≤ W.Xi.expect (fun X => (W.qR l (toConfig p n (W.Y₀ X + t)) ^ 3 +
          W.qR l' (toConfig p n (W.Y₀ X + t)) ^ 3 + W.qR l'' (toConfig p n (W.Y₀ X + t)) ^ 3) / 3) :=
        W.Xi.expect_mono fun X _ => hpt _
    _ = (W.Xi.expect (fun X => W.qR l (toConfig p n (W.Y₀ X + t)) ^ 3) +
          W.Xi.expect (fun X => W.qR l' (toConfig p n (W.Y₀ X + t)) ^ 3) +
          W.Xi.expect (fun X => W.qR l'' (toConfig p n (W.Y₀ X + t)) ^ 3)) / 3 := by
        simp_rw [div_eq_mul_inv]
        rw [show (fun X => (W.qR l (toConfig p n (W.Y₀ X + t)) ^ 3 +
            W.qR l' (toConfig p n (W.Y₀ X + t)) ^ 3 + W.qR l'' (toConfig p n (W.Y₀ X + t)) ^ 3) *
            3⁻¹) = (fun X => 3⁻¹ * (W.qR l (toConfig p n (W.Y₀ X + t)) ^ 3 +
            W.qR l' (toConfig p n (W.Y₀ X + t)) ^ 3 + W.qR l'' (toConfig p n (W.Y₀ X + t)) ^ 3))
            from funext fun X => mul_comm _ _, FinDist.expect_const_mul, FinDist.expect_add,
          FinDist.expect_add]
        ring
    _ ≤ (fourierC₅ / W.E + fourierC₅ / W.E + fourierC₅ / W.E) / 3 := by
        gcongr <;> exact W.expect_qR_cube_le t _
    _ = fourierC₅ / W.E := by ring

end FourierWeights

end DembowskiOstrom
