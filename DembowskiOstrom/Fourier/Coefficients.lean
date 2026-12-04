module

public import DembowskiOstrom.Fourier.FourTerms
public import DembowskiOstrom.Fourier.SecondOrder

@[expose] public section

/-!
# The Fourier coefficients of the modified element: `Σ₁`, `Σ₂` and the conclusion

Write-up: `fourier.tex`, Section "The modified random element", proof of
`prop:coefficients` (the terms `Σ₁` and `Σ₂`) and `prop:coefficients`(a), (b).  The
notation (`χ_g(h)`, `τ_l`, `v_l`, `Σ₀`–`Σ₃`, `Δ`) is defined in `Fourier/FourTerms.lean`.
The explicit constant `C₆` (`fourierC₆`), which the write-up leaves implicit, is the sum
of the constants of the estimates of `Σ₀`, …, `Σ₃` (with `𝓛 ≥ 1` and `E⁻⁴ ≤ Δ`).
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-- `‖𝔼 f‖ ≤ 𝔼 ‖f‖` for complex-valued `f`. -/
theorem FinDist.norm_expect_le {α : Type*} (X : FinDist α) (f : α → ℂ) :
    ‖X.expect f‖ ≤ X.expect (fun a => ‖f a‖) := by
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun a ha => ?_))
  rw [norm_smul, Real.norm_of_nonneg (X.wt_nonneg a ha), smul_eq_mul]

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

theorem inputExpect_const_mul (c : ℂ) (Φ : CyclicPoly n → Finset (ZMod n) → ℂ) :
    W.inputExpect (fun X I => c * Φ X I) = c * W.inputExpect Φ := by
  unfold inputExpect
  simp only [Finset.mul_sum, mul_smul_comm]

/-- `∑_l τ_l = S_h`. -/
theorem sum_tau_eq_Sh (h : ℤ) (g : ZMod n) : ∑ l, W.tau h g l = W.Sh W.ν h := by
  unfold tau FourierSetup.Sh
  exact Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun _ => rfl)

theorem tau_mem_Icc (h : ℤ) (g l : ZMod n) : 0 ≤ W.tau h g l ∧ W.tau h g l ≤ 2 :=
  W.sh_mem_Icc W.ν h (g + l)

/-- `𝓛 = ln(2E) ≥ 1`. -/
theorem one_le_logE : 1 ≤ W.logE := by
  have hE := W.two_le_E
  unfold FourierSetup.logE
  rw [← Real.log_exp 1]
  refine Real.log_le_log (Real.exp_pos 1) ?_
  have := Real.exp_one_lt_d9
  linarith

/-- `θ E^{-1/3} = ρ`. -/
theorem theta_mul_inv_rpow : W.theta * (W.E ^ ((1 : ℝ) / 3))⁻¹ = W.rho := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  unfold FourierSetup.theta FourierSetup.rho
  rw [← Real.rpow_neg hE0.le, ← Real.rpow_neg_one, ← Real.rpow_add hE0]
  norm_num

/-- `(θ·(4E^{1/3})⁻¹)` written with `ρ`. -/
theorem theta_mul_qcoeff : W.theta * (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ = W.rho / 4 := by
  rw [mul_inv, ← W.theta_mul_inv_rpow]
  ring

/-- `|h| ≤ R` and `2h < N` for `1 ≤ h ≤ R`. -/
theorem two_mul_lt_of_le_R {h : ℤ} (hR : h ≤ W.R) : 2 * h < ((p ^ n - 1 : ℕ) : ℤ) := by
  have := (W.toFourierSetup.R_bounds).2.1
  have : 2 * (W.R : ℤ) < ((p ^ n - 1 : ℕ) : ℤ) := by exact_mod_cast this
  omega

/-- **The approximation of `𝔼 e(fZ/N) F_l(x(Z))`** (write-up: proof of `prop:coefficients`,
term `Σ₁`). -/
theorem norm_expect_F_sub_gridCoeff_le (t : ZMod (p ^ n - 1)) {h : ℤ} (hh : |h| ≤ W.R)
    (g l : ZMod n) :
    ‖W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        (W.F l (toConfig p n (W.Y₀ X + t)) : ℂ)) - gridCoeff p n (fourierFreq p n h g) (W.q l)‖ ≤
      (fourierC₅ + 3) / W.E := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  have hqd := W.q_deg_norm1 l l
  have hcmp := W.toFourierSetup.norm_expect_sub_gridCoeff_le t (W.q l) (by omega) h hh g
  set Z := fun X => W.Y₀ X + t
  have hsplit : W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        (W.F l (toConfig p n (W.Y₀ X + t)) : ℂ)) - gridCoeff p n (fourierFreq p n h g) (W.q l) =
      W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        ((W.F l (toConfig p n (W.Y₀ X + t)) - W.qR l (toConfig p n (W.Y₀ X + t)) : ℝ) : ℂ)) +
      (W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        (W.q l).eval (toConfig p n (W.Y₀ X + t))) - gridCoeff p n (fourierFreq p n h g) (W.q l)) := by
    rw [add_sub_assoc', ← sub_add_cancel (W.Xi.expect _) (W.Xi.expect fun X =>
      circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        (W.q l).eval (toConfig p n (W.Y₀ X + t)))]
    congr 2
    unfold FinDist.expect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only
    rw [← smul_sub, (W.eval_q l _).1]
    push_cast
    congr 1
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
      ((W.F l (toConfig p n (W.Y₀ X + t)) - W.qR l (toConfig p n (W.Y₀ X + t)) : ℝ) : ℂ))‖ ≤
      fourierC₅ / W.E := by
    refine (FinDist.norm_expect_le _ _).trans ?_
    refine le_trans (W.Xi.expect_mono fun X _ => ?_) (W.expect_qR_cube_le t l)
    rw [norm_mul, norm_circleExp, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (W.qR_sub_F_bounds l _).1]
    exact (W.qR_sub_F_bounds l _).2
  have h2 : (W.E ^ 4)⁻¹ * (W.q l).norm1 ≤ 3 / W.E := by
    have hE1 : (1 : ℝ) ≤ W.E := by linarith [W.two_le_E]
    have h23 : W.E ^ ((2 : ℝ) / 3) ≤ W.E ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
    calc (W.E ^ 4)⁻¹ * (W.q l).norm1 ≤ (W.E ^ 4)⁻¹ * (3 * W.E ^ 3) := by
          gcongr
          linarith [hqd.2.1]
      _ = 3 / W.E := by field_simp
  have : (fourierC₅ + 3) / W.E = fourierC₅ / W.E + 3 / W.E := by ring
  linarith [hcmp]

/-- **Step 4a: the term `Σ₁`, approximation** (write-up: proof of `prop:coefficients`):
for `1 ≤ h ≤ R`, `|Σ₁ - θ ∑_l τ_l c_f(q_l)| ≤ C₃ (C₅ + 3) 𝓛/E`. -/
theorem norm_sigmaOne_sub_le (g : ZMod n) {h : ℤ} (h1 : 1 ≤ h) (hR : h ≤ W.R) :
    ‖W.sigmaOne h g - (W.theta : ℂ) *
        ∑ l, (W.tau h g l : ℂ) * gridCoeff p n (fourierFreq p n h g) (W.q l)‖ ≤
      fourierC₃ * (fourierC₅ + 3) * W.logE / W.E := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  have hhR : |h| ≤ W.R := by rw [abs_of_pos (by omega)]; exact hR
  set f := fourierFreq p n h g with hf
  set Φ : ZMod n → ZMod (p ^ n - 1) → ℂ := fun l z =>
    circleExp (divN p n (f * z)) * (W.F l (toConfig p n z) : ℂ) with hΦ
  have hdecomp : W.sigmaOne h g = ∑ l, ((W.tau h g l / 2 : ℝ) : ℂ) *
      W.inputExpect (fun X I => if {l} ⊆ I then Φ l (W.Y X I) else 0) := by
    simp_rw [← inputExpect_const_mul]
    rw [sigmaOne, ← inputExpect_finsetSum]
    congr 1
    funext X I
    have hite : ∀ l, ((W.tau h g l / 2 : ℝ) : ℂ) * (if {l} ⊆ I then Φ l (W.Y X I) else 0) =
        if l ∈ I then ((W.tau h g l / 2 : ℝ) : ℂ) * Φ l (W.Y X I) else 0 := by
      intro l
      simp only [Finset.singleton_subset_iff]
      split_ifs <;> simp
    simp_rw [hite]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [hΦ, v]
    push_cast
    ring
  have hmain : (W.theta : ℂ) * ∑ l, (W.tau h g l : ℂ) * gridCoeff p n f (W.q l) =
      ∑ l, ((W.tau h g l / 2 : ℝ) : ℂ) * (((2 * W.theta) ^ ({l} : Finset (ZMod n)).card : ℝ) *
        gridCoeff p n f (W.q l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Finset.card_singleton, pow_one]
    push_cast
    ring
  rw [hdecomp, hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ l, ‖((W.tau h g l / 2 : ℝ) : ℂ) *
      W.inputExpect (fun X I => if {l} ⊆ I then Φ l (W.Y X I) else 0) -
      ((W.tau h g l / 2 : ℝ) : ℂ) * (((2 * W.theta) ^ ({l} : Finset (ZMod n)).card : ℝ) *
        gridCoeff p n f (W.q l))‖ ≤ W.tau h g l * W.theta * ((fourierC₅ + 3) / W.E) := by
    intro l
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by
      linarith [(W.tau_mem_Icc h g l).1])]
    have := W.norm_inputExpect_indicator_sub_le {l} (Φ l) (gridCoeff p n f (W.q l))
      ((fourierC₅ + 3) / W.E) (fun t => W.norm_expect_F_sub_gridCoeff_le t hhR g l)
    simp only [Finset.card_singleton, pow_one] at this ⊢
    calc W.tau h g l / 2 * ‖W.inputExpect (fun X I => if {l} ⊆ I then Φ l (W.Y X I) else 0) -
          ((2 * W.theta : ℝ) : ℂ) * gridCoeff p n f (W.q l)‖
        ≤ W.tau h g l / 2 * (2 * W.theta * ((fourierC₅ + 3) / W.E)) := by
          gcongr
          linarith [(W.tau_mem_Icc h g l).1]
      _ = _ := by ring
  refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, W.sum_tau_eq_Sh]
  have hSh := W.toFourierSetup.Sh_le W.ν W.one_le_ν W.ν_le h (by omega) hhR
  have hθ : W.theta * W.Sh W.ν h ≤ fourierC₃ * W.logE := by
    unfold FourierSetup.theta
    rw [inv_mul_le_iff₀ hE0]
    linarith
  have hC : 0 ≤ (fourierC₅ + 3) / W.E := by
    have : 0 ≤ fourierC₅ := by unfold fourierC₅ fourierC₂; positivity
    positivity
  calc W.Sh W.ν h * W.theta * ((fourierC₅ + 3) / W.E)
      = (W.theta * W.Sh W.ν h) * ((fourierC₅ + 3) / W.E) := by ring
    _ ≤ (fourierC₃ * W.logE) * ((fourierC₅ + 3) / W.E) := by gcongr
    _ = fourierC₃ * (fourierC₅ + 3) * W.logE / W.E := by ring

/-- `c_f(q_l) = (4E^{1/3})⁻¹ c_f(P_l)`. -/
theorem gridCoeff_q (f : ZMod (p ^ n - 1)) (l : ZMod n) :
    gridCoeff p n f (W.q l) =
      (((4 * W.E ^ ((1 : ℝ) / 3))⁻¹ : ℝ) : ℂ) * gridCoeff p n f (W.trigP l) := by
  rw [q, gridCoeff_smul]

/-- **Step 4b: the main term for `h = 1`** (write-up: proof of `prop:coefficients`, from
`lem:firstorder`(a) and `eq:beta`): `θ ∑_l τ_l c_{p^g}(q_l) = ¼ i ρ Q`. -/
theorem sigmaOne_main_eq_of_one (g : ZMod n) :
    (W.theta : ℂ) * ∑ l, (W.tau 1 g l : ℂ) * gridCoeff p n (fourierFreq p n 1 g) (W.q l) =
      Complex.I / 4 * ((W.rho * W.Q : ℝ) : ℂ) := by
  have hf : fourierFreq p n 1 g = (p : ZMod (p ^ n - 1)) ^ g.val := by
    simp [fourierFreq]
  simp_rw [hf, gridCoeff_q, gridCoeff_pow_trigP]
  have hQ := (W.sum_beta_mul_sh).1
  have hsum : ∑ l, W.tau 1 g l * W.beta (g + l) = W.Q := by
    rw [← hQ]
    unfold tau
    exact Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun l => by rw [Equiv.coe_addLeft]; ring)
  have : (W.theta : ℂ) * ∑ l, (W.tau 1 g l : ℂ) * ((((4 * W.E ^ ((1 : ℝ) / 3))⁻¹ : ℝ) : ℂ) *
      (Complex.I * (W.beta (g + l) : ℂ))) = Complex.I *
        (((W.theta * (4 * W.E ^ ((1 : ℝ) / 3))⁻¹) * ∑ l, W.tau 1 g l * W.beta (g + l) : ℝ) :
          ℂ) := by
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [this, hsum, W.theta_mul_qcoeff]
  push_cast
  ring

/-- **Step 4c: the main term for `h` not a power of `p`** (write-up: proof of
`prop:coefficients`, from `eq:notpure` and `lem:firstorder`(b)):
`|θ ∑_l τ_l c_f(q_l)| ≤ ρ/4 ≤ E⁻¹`. -/
theorem norm_sigmaOne_main_le_of_not_pow (g : ZMod n) {h : ℤ} (h1 : 1 ≤ h) (hR : h ≤ W.R)
    (hpow : ¬ ∃ c : ℕ, h = (p : ℤ) ^ c) :
    ‖(W.theta : ℂ) * ∑ l, (W.tau h g l : ℂ) * gridCoeff p n (fourierFreq p n h g) (W.q l)‖ ≤
      W.E⁻¹ := by
  have hp := W.eleven_le
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  have h2 := W.two_mul_lt_of_le_R hR
  have hf0 := fourierFreq_ne_zero (n := n) (by omega) h1 h2 g
  have hfp := fourierFreq_ne_pm_pow (n := n) (by omega) h1 h2 hpow g
  have hb := W.sum_mul_norm_gridCoeff_trigP_le hf0 hfp (W.tau h g) (W.tau_mem_Icc h g)
  simp_rw [gridCoeff_q]
  have hc : 0 < (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ := by
    have := W.E_rpow_pos ((1 : ℝ) / 3); positivity
  have hθ : 0 ≤ W.theta := by unfold FourierSetup.theta; positivity
  calc ‖(W.theta : ℂ) * ∑ l, (W.tau h g l : ℂ) * ((((4 * W.E ^ ((1 : ℝ) / 3))⁻¹ : ℝ) : ℂ) *
        gridCoeff p n (fourierFreq p n h g) (W.trigP l))‖
      ≤ W.theta * ∑ l, W.tau h g l * ((4 * W.E ^ ((1 : ℝ) / 3))⁻¹ *
          ‖gridCoeff p n (fourierFreq p n h g) (W.trigP l)‖) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hθ]
        gcongr
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun l _ => ?_))
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (W.tau_mem_Icc h g l).1, Real.norm_of_nonneg hc.le]
    _ = W.theta * (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ *
          ∑ l, W.tau h g l * ‖gridCoeff p n (fourierFreq p n h g) (W.trigP l)‖ := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ W.theta * (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ * 1 := by gcongr
    _ = W.rho / 4 := by rw [mul_one, W.theta_mul_qcoeff]
    _ ≤ W.E⁻¹ := by
        have hE1 : (1 : ℝ) ≤ W.E := by linarith [W.two_le_E]
        unfold FourierSetup.rho
        have : W.E ^ (-(4 : ℝ) / 3) ≤ W.E ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
        rw [Real.rpow_neg_one] at this
        have h0 : 0 ≤ W.E ^ (-(4 : ℝ) / 3) := (W.E_rpow_pos _).le
        linarith

/-- **The approximation of `𝔼 e(fZ/N) F_l F_{l'}(x(Z))`** (write-up: proof of
`prop:coefficients`, term `Σ₂`). -/
theorem norm_expect_FF_sub_gridCoeff_le (t : ZMod (p ^ n - 1)) {h : ℤ} (hh : |h| ≤ W.R)
    (g l l' : ZMod n) :
    ‖W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        ((W.F l (toConfig p n (W.Y₀ X + t)) * W.F l' (toConfig p n (W.Y₀ X + t)) : ℝ) : ℂ)) -
        gridCoeff p n (fourierFreq p n h g) (W.q l * W.q l')‖ ≤
      (2 * fourierC₅ + 9) / W.E := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  have hqd := W.q_deg_norm1 l l'
  have hcmp := W.toFourierSetup.norm_expect_sub_gridCoeff_le t (W.q l * W.q l') (by omega)
    h hh g
  have heval : ∀ u, (W.q l * W.q l').eval u = ((W.qR l u * W.qR l' u : ℝ) : ℂ) := by
    intro u
    rw [eval_mul, (W.eval_q l u).1, (W.eval_q l' u).1]
    push_cast
    ring
  have hsplit : W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        ((W.F l (toConfig p n (W.Y₀ X + t)) * W.F l' (toConfig p n (W.Y₀ X + t)) : ℝ) : ℂ)) -
        gridCoeff p n (fourierFreq p n h g) (W.q l * W.q l') =
      W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        ((W.F l (toConfig p n (W.Y₀ X + t)) * W.F l' (toConfig p n (W.Y₀ X + t)) -
          W.qR l (toConfig p n (W.Y₀ X + t)) * W.qR l' (toConfig p n (W.Y₀ X + t)) : ℝ) : ℂ)) +
      (W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        (W.q l * W.q l').eval (toConfig p n (W.Y₀ X + t))) -
          gridCoeff p n (fourierFreq p n h g) (W.q l * W.q l')) := by
    rw [add_sub_assoc', ← sub_add_cancel (W.Xi.expect _) (W.Xi.expect fun X =>
      circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
        (W.q l * W.q l').eval (toConfig p n (W.Y₀ X + t)))]
    congr 2
    unfold FinDist.expect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun X _ => ?_
    dsimp only
    rw [← smul_sub, heval]
    push_cast
    congr 1
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖W.Xi.expect (fun X => circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
      ((W.F l (toConfig p n (W.Y₀ X + t)) * W.F l' (toConfig p n (W.Y₀ X + t)) -
        W.qR l (toConfig p n (W.Y₀ X + t)) * W.qR l' (toConfig p n (W.Y₀ X + t)) : ℝ) : ℂ))‖ ≤
      2 * fourierC₅ / W.E := by
    refine (FinDist.norm_expect_le _ _).trans ?_
    calc W.Xi.expect (fun X => ‖circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) *
          ((W.F l (toConfig p n (W.Y₀ X + t)) * W.F l' (toConfig p n (W.Y₀ X + t)) -
            W.qR l (toConfig p n (W.Y₀ X + t)) * W.qR l' (toConfig p n (W.Y₀ X + t)) : ℝ) : ℂ)‖)
        ≤ W.Xi.expect (fun X => W.qR l (toConfig p n (W.Y₀ X + t)) ^ 3 +
            W.qR l' (toConfig p n (W.Y₀ X + t)) ^ 3) := by
          refine W.Xi.expect_mono fun X _ => ?_
          rw [norm_mul, norm_circleExp, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_sub_comm, abs_of_nonneg (W.qR_mul_sub_F_mul_bounds l l' _).1]
          exact (W.qR_mul_sub_F_mul_bounds l l' _).2
      _ ≤ fourierC₅ / W.E + fourierC₅ / W.E := by
          rw [FinDist.expect_add]
          exact add_le_add (W.expect_qR_cube_le t l) (W.expect_qR_cube_le t l')
      _ = 2 * fourierC₅ / W.E := by ring
  have h2 : (W.E ^ 4)⁻¹ * (W.q l * W.q l').norm1 ≤ 9 / W.E := by
    have hE1 : (1 : ℝ) ≤ W.E := by linarith [W.two_le_E]
    have h43 : W.E ^ ((4 : ℝ) / 3) ≤ W.E ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
    calc (W.E ^ 4)⁻¹ * (W.q l * W.q l').norm1 ≤ (W.E ^ 4)⁻¹ * (9 * W.E ^ 3) := by
          gcongr
          linarith [hqd.2.2.2]
      _ = 9 / W.E := by field_simp
  have : (2 * fourierC₅ + 9) / W.E = 2 * fourierC₅ / W.E + 9 / W.E := by ring
  linarith [hcmp]

/-- **Step 5a: the term `Σ₂`, approximation** (write-up: proof of `prop:coefficients`):
for `1 ≤ h ≤ R`,
`|Σ₂ - θ² ∑_{{l,l'}} τ_l τ_{l'} c_f(q_l q_{l'})| ≤ C₃² (C₅ + 5) 𝓛²/E`. -/
theorem norm_sigmaTwo_sub_le (g : ZMod n) {h : ℤ} (h1 : 1 ≤ h) (hR : h ≤ W.R) :
    ‖W.sigmaTwo h g - (W.theta : ℂ) ^ 2 *
        ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
          ((∏ l ∈ J, W.tau h g l : ℝ) : ℂ) *
            gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.q l)‖ ≤
      fourierC₃ ^ 2 * (fourierC₅ + 5) * W.logE ^ 2 / W.E := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  have hhR : |h| ≤ W.R := by rw [abs_of_pos (by omega)]; exact hR
  set f := fourierFreq p n h g with hf
  set Φ : Finset (ZMod n) → ZMod (p ^ n - 1) → ℂ := fun J z =>
    circleExp (divN p n (f * z)) * ((∏ l ∈ J, W.F l (toConfig p n z) : ℝ) : ℂ) with hΦ
  have hdecomp : W.sigmaTwo h g = ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
      ((∏ l ∈ J, (W.tau h g l / 2) : ℝ) : ℂ) *
        W.inputExpect (fun X I => if J ⊆ I then Φ J (W.Y X I) else 0) := by
    simp_rw [← inputExpect_const_mul]
    rw [sigmaTwo, ← inputExpect_finsetSum]
    congr 1
    funext X I
    have hset : I.powersetCard 2 =
        ((Finset.univ : Finset (ZMod n)).powersetCard 2).filter (· ⊆ I) := by
      ext J
      simp [Finset.mem_powersetCard, and_comm]
    rw [hset, Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs with hJ
    · simp only [hΦ, v, Finset.prod_mul_distrib]
      push_cast
      ring
    · simp
  have hmain : (W.theta : ℂ) ^ 2 * ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
      ((∏ l ∈ J, W.tau h g l : ℝ) : ℂ) * gridCoeff p n f (∏ l ∈ J, W.q l) =
      ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
        ((∏ l ∈ J, (W.tau h g l / 2) : ℝ) : ℂ) * (((2 * W.theta) ^ J.card : ℝ) *
          gridCoeff p n f (∏ l ∈ J, W.q l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [(Finset.mem_powersetCard.mp hJ).2, Finset.prod_div_distrib, Finset.prod_const,
      (Finset.mem_powersetCard.mp hJ).2]
    push_cast
    ring
  rw [hdecomp, hmain, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hτ := W.tau_mem_Icc h g
  have hterm : ∀ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
      ‖((∏ l ∈ J, (W.tau h g l / 2) : ℝ) : ℂ) *
        W.inputExpect (fun X I => if J ⊆ I then Φ J (W.Y X I) else 0) -
      ((∏ l ∈ J, (W.tau h g l / 2) : ℝ) : ℂ) * (((2 * W.theta) ^ J.card : ℝ) *
        gridCoeff p n f (∏ l ∈ J, W.q l))‖ ≤
      (∏ l ∈ J, W.tau h g l) * W.theta ^ 2 * ((2 * fourierC₅ + 9) / W.E) := by
    intro J hJ
    have hc : J.card = 2 := (Finset.mem_powersetCard.mp hJ).2
    obtain ⟨l, l', hll', rfl⟩ := Finset.card_eq_two.mp hc
    have hP0 : 0 ≤ ∏ x ∈ ({l, l'} : Finset (ZMod n)), (W.tau h g x / 2) :=
      Finset.prod_nonneg fun x _ => by linarith [(hτ x).1]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hP0]
    have hΦJ : ∀ z, Φ {l, l'} z = circleExp (divN p n (f * z)) *
        ((W.F l (toConfig p n z) * W.F l' (toConfig p n z) : ℝ) : ℂ) := by
      intro z
      simp only [hΦ, Finset.prod_pair hll']
    have hqJ : ∏ x ∈ ({l, l'} : Finset (ZMod n)), W.q x = W.q l * W.q l' :=
      Finset.prod_pair hll'
    have := W.norm_inputExpect_indicator_sub_le {l, l'} (Φ {l, l'})
      (gridCoeff p n f (∏ x ∈ ({l, l'} : Finset (ZMod n)), W.q x))
      ((2 * fourierC₅ + 9) / W.E) (fun t => by
        simp only [hΦJ, hqJ]
        exact W.norm_expect_FF_sub_gridCoeff_le t hhR g l l')
    rw [hc] at this ⊢
    calc (∏ x ∈ ({l, l'} : Finset (ZMod n)), (W.tau h g x / 2)) *
          ‖W.inputExpect (fun X I => if {l, l'} ⊆ I then Φ {l, l'} (W.Y X I) else 0) -
            (((2 * W.theta) ^ 2 : ℝ) : ℂ) *
              gridCoeff p n f (∏ x ∈ ({l, l'} : Finset (ZMod n)), W.q x)‖
        ≤ (∏ x ∈ ({l, l'} : Finset (ZMod n)), (W.tau h g x / 2)) *
            ((2 * W.theta) ^ 2 * ((2 * fourierC₅ + 9) / W.E)) := by
          gcongr
      _ = _ := by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_pair hll']
          ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hS := (esymm_two_three_le (Finset.univ : Finset (ZMod n)) (W.tau h g)
    (fun l => (hτ l).1)).1
  rw [W.sum_tau_eq_Sh] at hS
  have hSh := W.toFourierSetup.Sh_le W.ν W.one_le_ν W.ν_le h (by omega) hhR
  have hS0 : 0 ≤ W.Sh W.ν h := by
    rw [← W.sum_tau_eq_Sh]; exact Finset.sum_nonneg fun l _ => (hτ l).1
  have hθ0 : 0 ≤ W.theta := by unfold FourierSetup.theta; positivity
  have hθ : W.theta * W.Sh W.ν h ≤ fourierC₃ * W.logE := by
    unfold FourierSetup.theta
    rw [inv_mul_le_iff₀ hE0]
    linarith
  have hC5 : 0 ≤ fourierC₅ := by unfold fourierC₅ fourierC₂; positivity
  have hP : 0 ≤ ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2, ∏ l ∈ J, W.tau h g l :=
    Finset.sum_nonneg fun J _ => Finset.prod_nonneg fun l _ => (hτ l).1
  calc (∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2, ∏ l ∈ J, W.tau h g l) *
        W.theta ^ 2 * ((2 * fourierC₅ + 9) / W.E)
      ≤ (W.Sh W.ν h ^ 2 / 2) * W.theta ^ 2 * ((2 * fourierC₅ + 9) / W.E) := by gcongr
    _ = (W.theta * W.Sh W.ν h) ^ 2 * (fourierC₅ + 9 / 2) / W.E := by ring
    _ ≤ (fourierC₃ * W.logE) ^ 2 * (fourierC₅ + 5) / W.E := by
        gcongr
        norm_num
    _ = fourierC₃ ^ 2 * (fourierC₅ + 5) * W.logE ^ 2 / W.E := by ring

/-- **Step 5b: the main term of `Σ₂`** (write-up: proof of `prop:coefficients`, from
`lem:secondorder` and `lem:multiplier`(b)): for `1 ≤ h ≤ R`,
`|θ² ∑_{{l,l'}} τ_l τ_{l'} c_f(q_l q_{l'})| ≤ C₄ C₃^{3/2} 𝓛³/E`. -/
theorem norm_sigmaTwo_main_le (g : ZMod n) {h : ℤ} (h1 : 1 ≤ h) (hR : h ≤ W.R) :
    ‖(W.theta : ℂ) ^ 2 * ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
        ((∏ l ∈ J, W.tau h g l : ℝ) : ℂ) *
          gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.q l)‖ ≤
      fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) * W.logE ^ 3 / W.E := by
  have hp := W.eleven_le
  have hE := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  have hE1 : (1 : ℝ) ≤ W.E := by linarith
  have hhR : |h| ≤ W.R := by rw [abs_of_pos (by omega)]; exact hR
  have hf0 := fourierFreq_ne_zero (n := n) (by omega) h1 (W.two_mul_lt_of_le_R hR) g
  have hτ := W.tau_mem_Icc h g
  set c := (4 * W.E ^ ((1 : ℝ) / 3))⁻¹ with hcdef
  have hc0 : 0 < c := by have := W.E_rpow_pos ((1 : ℝ) / 3); positivity
  -- `c_f(q_l q_{l'}) = c² c_f(P_l P_{l'})`
  have hq : ∀ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
      gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.q l) =
        ((c ^ 2 : ℝ) : ℂ) * gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.trigP l) := by
    intro J hJ
    obtain ⟨l, l', hll', rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hJ).2
    rw [Finset.prod_pair hll', Finset.prod_pair hll', q, q, smul_mul_smul_comm, gridCoeff_smul,
      hcdef]
    push_cast
    ring
  have hsec := W.sum_pairs_norm_gridCoeff_le hf0 (W.tau h g) hτ
  rw [W.sum_tau_eq_Sh] at hsec
  have hθ0 : 0 ≤ W.theta := by unfold FourierSetup.theta; positivity
  have hbound : ‖(W.theta : ℂ) ^ 2 * ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
        ((∏ l ∈ J, W.tau h g l : ℝ) : ℂ) *
          gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.q l)‖ ≤
      W.theta ^ 2 * c ^ 2 * (fourierC₄ * W.Sh W.ν h ^ ((3 : ℝ) / 2)) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hθ0, mul_assoc]
    gcongr
    refine (norm_sum_le _ _).trans ?_
    calc ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
          ‖((∏ l ∈ J, W.tau h g l : ℝ) : ℂ) *
            gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.q l)‖
        = ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2, c ^ 2 *
            ((∏ l ∈ J, W.tau h g l) *
              ‖gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.trigP l)‖) := by
          refine Finset.sum_congr rfl fun J hJ => ?_
          rw [hq J hJ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (Finset.prod_nonneg fun l _ => (hτ l).1),
            Real.norm_of_nonneg (by positivity)]
          ring
      _ = c ^ 2 * ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
            (∏ l ∈ J, W.tau h g l) *
              ‖gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.trigP l)‖ := by
          rw [Finset.mul_sum]
      _ ≤ c ^ 2 * (fourierC₄ * W.Sh W.ν h ^ ((3 : ℝ) / 2)) := by gcongr
  -- numerics
  have hL1 := W.one_le_logE
  have hρ : W.theta * c = W.rho / 4 := by rw [hcdef]; exact W.theta_mul_qcoeff
  have hS0 : 0 ≤ W.Sh W.ν h := by
    rw [← W.sum_tau_eq_Sh]; exact Finset.sum_nonneg fun l _ => (hτ l).1
  have hSh := W.toFourierSetup.Sh_le W.ν W.one_le_ν W.ν_le h (by omega) hhR
  have hC3 : 0 ≤ fourierC₃ := by unfold fourierC₃; positivity
  have hC4 : 0 ≤ fourierC₄ := by unfold fourierC₄; positivity
  have hS3 : W.Sh W.ν h ^ ((3 : ℝ) / 2) ≤
      fourierC₃ ^ ((3 : ℝ) / 2) * W.E ^ ((3 : ℝ) / 2) * W.logE ^ ((3 : ℝ) / 2) := by
    rw [← Real.mul_rpow hC3 hE0.le, ← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow hS0 hSh (by norm_num)
  have hρE : W.rho ^ 2 * W.E ^ ((3 : ℝ) / 2) ≤ W.E⁻¹ := by
    unfold FourierSetup.rho
    rw [← Real.rpow_natCast, ← Real.rpow_mul hE0.le, ← Real.rpow_add hE0, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hE1 (by norm_num)
  have hL3 : W.logE ^ ((3 : ℝ) / 2) ≤ W.logE ^ 3 := by
    rw [show W.logE ^ 3 = W.logE ^ ((3 : ℕ) : ℝ) from (Real.rpow_natCast _ 3).symm]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hρ0 : 0 ≤ W.rho := (W.E_rpow_pos _).le
  have hL0 : 0 ≤ W.logE ^ ((3 : ℝ) / 2) := by positivity
  have hC32 : 0 ≤ fourierC₃ ^ ((3 : ℝ) / 2) := by positivity
  calc _ ≤ W.theta ^ 2 * c ^ 2 * (fourierC₄ * W.Sh W.ν h ^ ((3 : ℝ) / 2)) := hbound
    _ = (W.rho / 4) ^ 2 * fourierC₄ * W.Sh W.ν h ^ ((3 : ℝ) / 2) := by rw [← hρ]; ring
    _ ≤ (W.rho / 4) ^ 2 * fourierC₄ *
          (fourierC₃ ^ ((3 : ℝ) / 2) * W.E ^ ((3 : ℝ) / 2) * W.logE ^ ((3 : ℝ) / 2)) := by
        gcongr
    _ = fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) / 16 * (W.rho ^ 2 * W.E ^ ((3 : ℝ) / 2)) *
          W.logE ^ ((3 : ℝ) / 2) := by ring
    _ ≤ fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) / 16 * W.E⁻¹ * W.logE ^ 3 := by gcongr
    _ ≤ fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) * W.logE ^ 3 / W.E := by
        have h0 : 0 ≤ fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) * W.logE ^ 3 / W.E := by positivity
        have : fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) / 16 * W.E⁻¹ * W.logE ^ 3 =
            (fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) * W.logE ^ 3 / W.E) / 16 := by
          field_simp
        rw [this]
        linarith


end FourierWeights

/-- The constant `C₆` of `prop:coefficients` (implicit in the write-up):
`C₆ = 2 + C₅C₃³/6 + C₃(C₅+3) + C₃²(C₅+5) + C₄C₃^{3/2}`. -/
noncomputable def fourierC₆ : ℝ :=
  2 + fourierC₅ * fourierC₃ ^ 3 / 6 + fourierC₃ * (fourierC₅ + 3) +
    fourierC₃ ^ 2 * (fourierC₅ + 5) + fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2)

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- `1 ≤ R`. -/
theorem one_le_R : (1 : ℤ) ≤ W.R := by
  have h1 := Nat.le_ceil W.E
  have h2 := W.two_le_E
  have : (1 : ℝ) ≤ W.R := by unfold FourierSetup.R; linarith
  exact_mod_cast this

/-- The numerical part of `prop:coefficients`(a), (b). -/
theorem coeff_numerics {a0 a1 a2 a3 a4 : ℝ} (b0 : a0 ≤ (W.E ^ 4)⁻¹ + W.E⁻¹) (b1 : a1 ≤ fourierC₃ * (fourierC₅ + 3) * W.logE / W.E)
    (b2 : a2 ≤ fourierC₃ ^ 2 * (fourierC₅ + 5) * W.logE ^ 2 / W.E)
    (b3 : a3 ≤ fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) * W.logE ^ 3 / W.E)
    (b4 : a4 ≤ fourierC₅ * fourierC₃ ^ 3 / 6 * W.logE ^ 3 / W.E) :
    a0 + a1 + a2 + a3 + a4 ≤ fourierC₆ * W.Delta := by
  have hE := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  have hE1 : (1 : ℝ) ≤ W.E := by linarith
  have hL1 := W.one_le_logE
  set L := W.logE
  set X := W.E⁻¹ * L ^ 3 with hX
  have hX0 : 0 ≤ X := by positivity
  have hEi : W.E⁻¹ ≤ X := by
    rw [hX]
    have : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have : 0 ≤ W.E⁻¹ := by positivity
    nlinarith
  have hE4 : (W.E ^ 4)⁻¹ ≤ W.E⁻¹ := by
    rw [inv_le_inv₀ (by positivity) hE0]
    nlinarith [pow_le_pow_left₀ zero_le_one hE1 3]
  have hL13 : L ≤ L ^ 3 := by nlinarith [one_le_pow₀ (n := 2) hL1]
  have hL23 : L ^ 2 ≤ L ^ 3 := by nlinarith
  have hC3 : 0 ≤ fourierC₃ := by unfold fourierC₃; positivity
  have hC5 : 0 ≤ fourierC₅ := by unfold fourierC₅ fourierC₂; positivity
  have c0 : a0 ≤ 2 * X := by linarith
  have c1 : a1 ≤ fourierC₃ * (fourierC₅ + 3) * X := by
    refine b1.trans ?_
    rw [hX, div_eq_mul_inv]
    have : 0 ≤ fourierC₃ * (fourierC₅ + 3) := by positivity
    have : 0 ≤ W.E⁻¹ := by positivity
    calc fourierC₃ * (fourierC₅ + 3) * L * W.E⁻¹ = fourierC₃ * (fourierC₅ + 3) * W.E⁻¹ * L := by
          ring
      _ ≤ fourierC₃ * (fourierC₅ + 3) * W.E⁻¹ * L ^ 3 := by gcongr
      _ = _ := by ring
  have c2 : a2 ≤ fourierC₃ ^ 2 * (fourierC₅ + 5) * X := by
    refine b2.trans ?_
    rw [hX, div_eq_mul_inv]
    have : 0 ≤ fourierC₃ ^ 2 * (fourierC₅ + 5) := by positivity
    have : 0 ≤ W.E⁻¹ := by positivity
    calc fourierC₃ ^ 2 * (fourierC₅ + 5) * L ^ 2 * W.E⁻¹ =
          fourierC₃ ^ 2 * (fourierC₅ + 5) * W.E⁻¹ * L ^ 2 := by ring
      _ ≤ fourierC₃ ^ 2 * (fourierC₅ + 5) * W.E⁻¹ * L ^ 3 := by gcongr
      _ = _ := by ring
  have c3 : a3 ≤ fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) * X := by
    refine b3.trans (le_of_eq ?_); rw [hX]; ring
  have c4 : a4 ≤ fourierC₅ * fourierC₃ ^ 3 / 6 * X := by
    refine b4.trans (le_of_eq ?_); rw [hX]; ring
  have hC6 : fourierC₆ * W.Delta = 2 * X + fourierC₅ * fourierC₃ ^ 3 / 6 * X +
      fourierC₃ * (fourierC₅ + 3) * X + fourierC₃ ^ 2 * (fourierC₅ + 5) * X +
      fourierC₄ * fourierC₃ ^ ((3 : ℝ) / 2) * X := by
    unfold fourierC₆ Delta
    rw [hX]
    ring
  rw [hC6]
  linarith

/-- **The coefficient at frequency `1`** (write-up: `prop:coefficients`(a)):
`|χ_g(1) + ¼ i ρ Q| ≤ C₆ Δ`. -/
theorem norm_chi_one_add_le (g : ZMod n) :
    ‖W.chi g 1 + Complex.I / 4 * ((W.rho * W.Q : ℝ) : ℂ)‖ ≤ fourierC₆ * W.Delta := by
  have hR1 := W.one_le_R
  have e0 := W.norm_sigmaZero_le g le_rfl hR1
  have e1 := W.norm_sigmaOne_sub_le g le_rfl hR1
  have m1 := W.sigmaOne_main_eq_of_one g
  have e2 := W.norm_sigmaTwo_sub_le g le_rfl hR1
  have m2 := W.norm_sigmaTwo_main_le g le_rfl hR1
  have e3 := W.sigmaThreeBound_le g le_rfl hR1
  have ec := W.norm_chi_sub_le g 1
  set M1 := (W.theta : ℂ) * ∑ l, (W.tau 1 g l : ℂ) * gridCoeff p n (fourierFreq p n 1 g) (W.q l)
  set M2 := (W.theta : ℂ) ^ 2 * ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
    ((∏ l ∈ J, W.tau 1 g l : ℝ) : ℂ) * gridCoeff p n (fourierFreq p n 1 g) (∏ l ∈ J, W.q l)
  have key : W.chi g 1 + Complex.I / 4 * ((W.rho * W.Q : ℝ) : ℂ) =
      W.sigmaZero 1 g - (W.sigmaOne 1 g - M1) + (W.sigmaTwo 1 g - M2) + M2 +
        (W.chi g 1 - (W.sigmaZero 1 g - W.sigmaOne 1 g + W.sigmaTwo 1 g)) := by
    rw [← m1]; ring
  rw [key]
  have t1 := norm_add_le (W.sigmaZero 1 g - (W.sigmaOne 1 g - M1) + (W.sigmaTwo 1 g - M2) + M2)
    (W.chi g 1 - (W.sigmaZero 1 g - W.sigmaOne 1 g + W.sigmaTwo 1 g))
  have t2 := norm_add_le (W.sigmaZero 1 g - (W.sigmaOne 1 g - M1) + (W.sigmaTwo 1 g - M2)) M2
  have t3 := norm_add_le (W.sigmaZero 1 g - (W.sigmaOne 1 g - M1)) (W.sigmaTwo 1 g - M2)
  have t4 := norm_sub_le (W.sigmaZero 1 g) (W.sigmaOne 1 g - M1)
  have hEi : 0 ≤ W.E⁻¹ := by have := W.two_le_E; positivity
  have hsum := W.coeff_numerics (a0 := ‖W.sigmaZero 1 g‖) (by linarith) e1 e2 m2 (ec.trans e3)
  linarith

/-- **The coefficients at frequencies that are not powers of `p`** (write-up:
`prop:coefficients`(b)): `|χ_g(h)| ≤ C₆ Δ` for `1 ≤ h ≤ R` not a power of `p`. -/
theorem norm_chi_le_of_not_pow (g : ZMod n) {h : ℤ} (h1 : 1 ≤ h) (hR : h ≤ W.R)
    (hpow : ¬ ∃ c : ℕ, h = (p : ℤ) ^ c) : ‖W.chi g h‖ ≤ fourierC₆ * W.Delta := by
  have e0 := W.norm_sigmaZero_le g h1 hR
  have e1 := W.norm_sigmaOne_sub_le g h1 hR
  have m1 := W.norm_sigmaOne_main_le_of_not_pow g h1 hR hpow
  have e2 := W.norm_sigmaTwo_sub_le g h1 hR
  have m2 := W.norm_sigmaTwo_main_le g h1 hR
  have e3 := W.sigmaThreeBound_le g h1 hR
  have ec := W.norm_chi_sub_le g h
  set M1 := (W.theta : ℂ) * ∑ l, (W.tau h g l : ℂ) * gridCoeff p n (fourierFreq p n h g) (W.q l)
  set M2 := (W.theta : ℂ) ^ 2 * ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 2,
    ((∏ l ∈ J, W.tau h g l : ℝ) : ℂ) * gridCoeff p n (fourierFreq p n h g) (∏ l ∈ J, W.q l)
  have key : W.chi g h = (W.sigmaZero h g - M1) - (W.sigmaOne h g - M1) +
      (W.sigmaTwo h g - M2) + M2 +
        (W.chi g h - (W.sigmaZero h g - W.sigmaOne h g + W.sigmaTwo h g)) := by ring
  rw [key]
  have t1 := norm_add_le ((W.sigmaZero h g - M1) - (W.sigmaOne h g - M1) +
    (W.sigmaTwo h g - M2) + M2) (W.chi g h - (W.sigmaZero h g - W.sigmaOne h g + W.sigmaTwo h g))
  have t2 := norm_add_le ((W.sigmaZero h g - M1) - (W.sigmaOne h g - M1) +
    (W.sigmaTwo h g - M2)) M2
  have t3 := norm_add_le ((W.sigmaZero h g - M1) - (W.sigmaOne h g - M1)) (W.sigmaTwo h g - M2)
  have t4 := norm_sub_le (W.sigmaZero h g - M1) (W.sigmaOne h g - M1)
  have t5 := norm_sub_le (W.sigmaZero h g) M1
  have hsum := W.coeff_numerics (a0 := ‖W.sigmaZero h g - M1‖) (by linarith) e1 e2 m2
    (ec.trans e3)
  linarith

end FourierWeights

end DembowskiOstrom
