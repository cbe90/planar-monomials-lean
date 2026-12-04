module

public import DembowskiOstrom.Fourier.Coefficients
public import DembowskiOstrom.Fourier.Majorant
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

/-!
# The height of the modified element

Write-up: `fourier.tex`, Section "The height of the modified element",
`prop:outputheight` and its proof, split into the steps below
(`eq:heightsum`, the powers of `p`, the other terms, conclusion).

`chiMean h = χ(h) = n⁻¹ ∑_g χ_g(h)`; `powersOfP` is the set `𝒫` of powers `p^c ≤ R`.
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-- `∑_{|h| ≤ r} f(h) = f(0) + ∑_{h=1}^{r} (f(h) + f(-h))`. -/
theorem sum_Icc_neg_eq {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℤ → M) :
    ∑ h ∈ Finset.Icc (-(r : ℤ)) r, f h = f 0 + ∑ k ∈ Finset.Icc 1 r, (f k + f (-k)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
        insert ((r + 1 : ℕ) : ℤ) (insert (-((r + 1 : ℕ) : ℤ)) (Finset.Icc (-(r : ℤ)) r)) := by
      ext h; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; push_cast; omega), ih,
      Finset.sum_Icc_succ_top (by omega)]
    push_cast
    abel

/-- `{-ξ} ≤ 1 - {ξ}`. -/
theorem frac_neg_le_one_sub_frac (ξ : UnitAddCircle) : frac (-ξ) ≤ 1 - frac ξ := by
  by_cases h : ξ = 0
  · subst h; rw [neg_zero, frac_zero]; norm_num
  · rw [frac_neg_of_ne_zero h]

/-- `1/(2πix) = -i/(2πx)` for real `x ≠ 0`: its imaginary part is `-1/(2πx)` and, for
`x > 0`, its norm is `1/(2πx)`. -/
theorem im_and_norm_one_div_two_pi_I_mul {x : ℝ} (hx : 0 < x) :
    (1 / (2 * Real.pi * Complex.I * x)).im = -(1 / (2 * Real.pi * x)) ∧
      ‖1 / (2 * Real.pi * Complex.I * x)‖ = 1 / (2 * Real.pi * x) := by
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) := by push_cast; ring
  have hpos : 0 < 2 * Real.pi * x := by positivity
  rw [h, one_div, mul_inv, Complex.inv_I, ← Complex.ofReal_inv]
  constructor
  · simp [Complex.mul_im]
  · rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos), one_div]

/-- For `1 ≤ h ≤ r`, the coefficients of a majorant as in `lem:majorant` satisfy
`Im Û(h) ≤ -1/(2πh) + 1/(r+1)` and `|Û(h)| ≤ 1/(2πh) + 1/(r+1)`. -/
theorem IsFracMajorant.im_le_and_norm_le {r : ℕ} {U : ℤ → ℂ} (hU : IsFracMajorant r U)
    {h : ℕ} (h1 : 1 ≤ h) (hr : h ≤ r) :
    (U h).im ≤ -(1 / (2 * Real.pi * h)) + 1 / ((r : ℝ) + 1) ∧
      ‖U h‖ ≤ 1 / (2 * Real.pi * h) + 1 / ((r : ℝ) + 1) := by
  have hb := hU.coeff_ne_zero (h : ℤ) (by omega) (by rw [abs_of_nonneg (by omega)]; omega)
  have hcast : ((h : ℤ) : ℂ) = ((h : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast] at hb
  obtain ⟨him, hnorm⟩ := im_and_norm_one_div_two_pi_I_mul (x := (h : ℝ)) (by exact_mod_cast h1)
  have e1 := Complex.im_le_norm (U h - 1 / (2 * Real.pi * Complex.I * ((h : ℝ) : ℂ)))
  have e2 := norm_sub_norm_le (U h) (1 / (2 * Real.pi * Complex.I * ((h : ℝ) : ℂ)))
  rw [Complex.sub_im, him] at e1
  rw [hnorm] at e2
  have hcU : U ((h : ℕ) : ℤ) = U h := rfl
  constructor <;> linarith

/-- `ln(2E) ≤ 96 E^{1/48}` for `E ≥ 1`. -/
theorem log_two_mul_le_rpow {E : ℝ} (hE : 1 ≤ E) :
    Real.log (2 * E) ≤ 96 * E ^ ((1 : ℝ) / 48) := by
  have hE0 : 0 < E := by linarith
  have h := Real.log_le_rpow_div (x := 2 * E) (by linarith) (show (0 : ℝ) < 1 / 48 by norm_num)
  have h2 : (2 * E) ^ ((1 : ℝ) / 48) ≤ 2 * E ^ ((1 : ℝ) / 48) := by
    rw [Real.mul_rpow (by norm_num) hE0.le]
    gcongr
    calc (2 : ℝ) ^ ((1 : ℝ) / 48) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc Real.log (2 * E) ≤ (2 * E) ^ ((1 : ℝ) / 48) / (1 / 48) := h
    _ ≤ (2 * E ^ ((1 : ℝ) / 48)) / (1 / 48) := by gcongr
    _ = 96 * E ^ ((1 : ℝ) / 48) := by ring

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- `χ(h) = n⁻¹ ∑_g χ_g(h)`. -/
noncomputable def chiMean (h : ℤ) : ℂ := (n : ℂ)⁻¹ * ∑ g, W.chi g h

/-- `𝒫 = {p^c : c ≥ 0, p^c ≤ R}`. -/
noncomputable def powersOfP : Finset ℕ :=
  ((Finset.range (W.R + 1)).image (fun c => p ^ c)).filter (· ≤ W.R)

/-! ### Expectations under the modified distribution -/

/-- `𝔼(Φ + Ψ) = 𝔼Φ + 𝔼Ψ` under the modified distribution. -/
theorem modExpect_add {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (Φ Ψ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → M) :
    W.modExpect (fun X I η => Φ X I η + Ψ X I η) = W.modExpect Φ + W.modExpect Ψ := by
  unfold modExpect
  rw [← inputExpect_add]
  congr 1
  funext X I
  rw [← Finset.sum_add_distrib]
  simp_rw [smul_add]

/-- Monotonicity of `𝔼` under the modified distribution (only the support matters). -/
theorem modExpect_mono {Φ Ψ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → ℝ}
    (h : ∀ X ∈ W.Xi.supp, ∀ I, ∀ η ∈ etaSet I, Φ X I η ≤ Ψ X I η) :
    W.modExpect Φ ≤ W.modExpect Ψ := by
  unfold modExpect
  refine W.inputExpect_mono fun X hX I => Finset.sum_le_sum fun η hη => ?_
  exact smul_le_smul_of_nonneg_left (h X hX I η hη) (W.subsetProb_etaProb_spec.2.2.1 X I η)

/-- `𝔼 c = c` for a constant `c` in a real vector space. -/
theorem modExpect_const_module {M : Type*} [AddCommGroup M] [Module ℝ M] (c : M) :
    W.modExpect (fun _ _ _ => c) = c := by
  rw [W.modExpect_of_eta_indep (fun _ _ => c)]
  unfold inputExpect
  simp_rw [← Finset.sum_smul, W.subsetProb_etaProb_spec.2.1, one_smul]
  rw [W.Xi.sum_wt, one_smul]

/-- `𝔼 c = c` for a real constant `c`. -/
theorem modExpect_const (c : ℝ) : W.modExpect (fun _ _ _ => c) = c :=
  W.modExpect_const_module c

/-- `𝔼(cΦ) = c 𝔼Φ` for a real constant `c`. -/
theorem modExpect_const_mul (c : ℝ) (Φ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → ℝ) :
    W.modExpect (fun X I η => c * Φ X I η) = c * W.modExpect Φ := by
  unfold modExpect inputExpect
  simp only [smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun I _ =>
    Finset.sum_congr rfl fun η _ => by ring

/-- `𝔼 ∑_i Φ_i = ∑_i 𝔼Φ_i` under the modified distribution. -/
theorem modExpect_finsetSum {M : Type*} [AddCommMonoid M] [Module ℝ M] {ι : Type*}
    (s : Finset ι) (Φ : ι → CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → M) :
    W.modExpect (fun X I η => ∑ i ∈ s, Φ i X I η) = ∑ i ∈ s, W.modExpect (Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [modExpect, inputExpect]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [W.modExpect_add, ih]

/-- `𝔼(cΦ) = c 𝔼Φ` for a complex constant `c`. -/
theorem modExpect_complex_mul (c : ℂ)
    (Φ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → ℂ) :
    W.modExpect (fun X I η => c * Φ X I η) = c * W.modExpect Φ := by
  unfold modExpect inputExpect
  simp only [Finset.mul_sum, mul_smul_comm]

/-- `Re 𝔼Φ = 𝔼 Re Φ`. -/
theorem re_modExpect (Φ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → ℂ) :
    (W.modExpect Φ).re = W.modExpect (fun X I η => (Φ X I η).re) := by
  unfold modExpect inputExpect
  simp only [Complex.re_sum, Complex.smul_re]

/-- `conj 𝔼Φ = 𝔼 conj Φ`. -/
theorem conj_modExpect (Φ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → ℂ) :
    (starRingEnd ℂ) (W.modExpect Φ) = W.modExpect (fun X I η => (starRingEnd ℂ) (Φ X I η)) := by
  unfold modExpect inputExpect
  simp only [map_sum, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-! ### The mean value `χ(h)` -/

/-- `χ(-h) = conj χ(h)` and `χ(0) = 1` (write-up: proof of `prop:outputheight`). -/
theorem chiMean_neg_and_zero (h : ℤ) :
    W.chiMean (-h) = (starRingEnd ℂ) (W.chiMean h) ∧ W.chiMean 0 = 1 := by
  constructor
  · unfold chiMean chi
    rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast]
    congr 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [W.conj_modExpect]
    congr 1
    funext X I η
    rw [neg_smul, circleExp_neg]
  · unfold chiMean chi
    simp only [zero_smul, circleExp_zero, W.modExpect_const_module, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n)

/-- `|χ(h)| ≤ B` if `|χ_g(h)| ≤ B` for all `g`. -/
theorem norm_chiMean_le {h : ℤ} {B : ℝ} (hB : ∀ g, ‖W.chi g h‖ ≤ B) : ‖W.chiMean h‖ ≤ B := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold chiMean
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ g, W.chi g h‖ ≤ (n : ℝ)⁻¹ * ∑ g : ZMod n, B := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => hB g)
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hn.ne', one_mul]

/-- **Step 1: majorization of the height** (write-up: `eq:heightsum`).  For a majorant `U`
as in `lem:majorant` with `r = R`:
`𝔼 ht(-Y') ≤ Û(0) + 2 Re ∑_{h=1}^{R} Û(h) χ(h)`.  Uses `eq:htx` and `{-ξ} ≤ 1 - {ξ} ≤ U(ξ)`. -/
theorem modExpect_height_neg_le (U : ℤ → ℂ) (hU : IsFracMajorant W.R U) :
    W.modExpect (fun X I η => height p n (-(W.Y' X I η))) ≤
      (U 0).re + 2 * (∑ h ∈ Finset.Icc 1 W.R, U h * W.chiMean h).re := by
  have hp : 2 ≤ p := by have := W.eleven_le; omega
  set Φ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → ℂ := fun X I η =>
    ∑ h ∈ Finset.Icc (-(W.R : ℤ)) W.R, U h *
      ((n : ℂ)⁻¹ * ∑ g, circleExp (h • toConfig p n (W.Y' X I η) g)) with hΦ
  have hpt : ∀ X I η, height p n (-(W.Y' X I η)) ≤ (Φ X I η).re := by
    intro X I η
    rw [height_eq_average_frac hp, toConfig_neg hp]
    have h1 : Φ X I η = (((n : ℝ)⁻¹ : ℝ) : ℂ) *
        ∑ g, oneVarEval W.R U (toConfig p n (W.Y' X I η) g) := by
      simp only [hΦ, oneVarEval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun h _ => ?_
      push_cast
      ring
    rw [h1, Complex.re_ofReal_mul, Complex.re_sum, div_eq_inv_mul]
    gcongr with g
    exact (frac_neg_le_one_sub_frac _).trans (hU.le_eval _)
  calc W.modExpect (fun X I η => height p n (-(W.Y' X I η)))
      ≤ W.modExpect (fun X I η => (Φ X I η).re) := W.modExpect_mono fun X _ I η _ => hpt X I η
    _ = (W.modExpect Φ).re := (W.re_modExpect Φ).symm
    _ = (∑ h ∈ Finset.Icc (-(W.R : ℤ)) W.R, U h * W.chiMean h).re := by
        congr 1
        rw [hΦ, W.modExpect_finsetSum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [W.modExpect_complex_mul (U h), W.modExpect_complex_mul (n : ℂ)⁻¹,
          W.modExpect_finsetSum]
        rfl
    _ = (U 0).re + 2 * (∑ h ∈ Finset.Icc 1 W.R, U h * W.chiMean h).re := by
        rw [sum_Icc_neg_eq, (W.chiMean_neg_and_zero 0).2, mul_one, Complex.add_re,
          Complex.re_sum, Complex.re_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hU.coeff_neg, (W.chiMean_neg_and_zero _).1, ← map_mul, Complex.add_conj,
          Complex.ofReal_re]

/-! ### The powers of `p` -/

/-- `h ∈ 𝒫` iff `h = p^c` for some `c` and `h ≤ R`. -/
theorem mem_powersOfP {h : ℕ} : h ∈ W.powersOfP ↔ (∃ c : ℕ, h = p ^ c) ∧ h ≤ W.R := by
  have hp : 1 < p := by have := W.eleven_le; omega
  unfold powersOfP
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨c, -, rfl⟩, hR⟩
    exact ⟨⟨c, rfl⟩, hR⟩
  · rintro ⟨⟨c, rfl⟩, hR⟩
    exact ⟨⟨c, by have := Nat.lt_pow_self (n := c) hp; omega, rfl⟩, hR⟩

/-- `1 ∈ 𝒫`. -/
theorem one_mem_powersOfP : 1 ∈ W.powersOfP := by
  have := W.one_le_R
  exact W.mem_powersOfP.mpr ⟨⟨0, by simp⟩, by omega⟩

/-- `|𝒫| ≤ 1 + ln R`. -/
theorem card_powersOfP_le : (W.powersOfP.card : ℝ) ≤ 1 + Real.log W.R := by
  have hp : 11 ≤ p := W.eleven_le
  have hR1 : (1 : ℝ) ≤ W.R := by have := W.one_le_R; exact_mod_cast (show 1 ≤ W.R by omega)
  have hlog0 : 0 ≤ Real.log W.R := Real.log_nonneg hR1
  have hlogp : 1 ≤ Real.log p := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    have : (11 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hsub : W.powersOfP ⊆ (Finset.range (⌊Real.log W.R⌋₊ + 1)).image (fun c => p ^ c) := by
    intro h hh
    obtain ⟨⟨c, rfl⟩, hR⟩ := W.mem_powersOfP.mp hh
    refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), rfl⟩
    refine Nat.le_floor ?_
    have h1 : Real.log ((p : ℝ) ^ c) ≤ Real.log W.R :=
      Real.log_le_log (by positivity) (by exact_mod_cast hR)
    rw [Real.log_pow] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) c]
  calc (W.powersOfP.card : ℝ)
      ≤ ((Finset.range (⌊Real.log W.R⌋₊ + 1)).image (fun c => p ^ c)).card := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (Finset.range (⌊Real.log W.R⌋₊ + 1)).card := by exact_mod_cast Finset.card_image_le
    _ = ⌊Real.log W.R⌋₊ + 1 := by simp
    _ ≤ 1 + Real.log W.R := by linarith [Nat.floor_le hlog0]

/-- `∑_{h ∈ 𝒫} 1/h ≤ 2`. -/
theorem sum_inv_powersOfP_le : ∑ h ∈ W.powersOfP, (1 : ℝ) / h ≤ 2 := by
  have hp : 11 ≤ p := W.eleven_le
  have hsub : W.powersOfP ⊆ (Finset.range (W.R + 1)).image (fun c => p ^ c) :=
    Finset.filter_subset _ _
  calc ∑ h ∈ W.powersOfP, (1 : ℝ) / h
      ≤ ∑ h ∈ (Finset.range (W.R + 1)).image (fun c => p ^ c), (1 : ℝ) / h :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ c ∈ Finset.range (W.R + 1), (1 : ℝ) / ((p ^ c : ℕ) : ℝ) :=
        Finset.sum_image fun a _ b _ hab => Nat.pow_right_injective (by omega) hab
    _ ≤ ∑ c ∈ Finset.range (W.R + 1), (1 / 2 : ℝ) ^ c := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [Nat.cast_pow, ← one_div_pow]
        have : (1 : ℝ) / p ≤ 1 / 2 := by
          gcongr; exact_mod_cast (show 2 ≤ p by omega)
        exact pow_le_pow_left₀ (by positivity) this c
    _ ≤ 2 := sum_geometric_two_le _

/-- `χ(h) = χ(1)` for `h ∈ 𝒫` (from `prop:coefficients`(c)). -/
theorem chiMean_eq_of_mem_powersOfP {h : ℕ} (hh : h ∈ W.powersOfP) :
    W.chiMean h = W.chiMean 1 := by
  obtain ⟨⟨c, rfl⟩, -⟩ := W.mem_powersOfP.mp hh
  unfold chiMean
  congr 1
  push_cast
  simp_rw [W.chi_pow]
  exact Equiv.sum_comp (Equiv.addRight (c : ZMod n)) (fun g => W.chi g 1)

/-- `ρQ ≥ 0`. -/
theorem rho_mul_Q_nonneg : 0 ≤ W.rho * W.Q := by
  have := W.Q_pos
  have : 0 < W.rho := W.E_rpow_pos _
  positivity

/-- **Step 2: the powers of `p`** (write-up: proof of `prop:outputheight`).  If
`(1 + ln R)/(R + 1) ≤ 1/(4π)` then
`2 Re ∑_{h ∈ 𝒫} Û(h) χ(h) ≤ -ρQ/(8π) + 2 C₆ Δ`. -/
theorem two_re_sum_powersOfP_le (U : ℤ → ℂ) (hU : IsFracMajorant W.R U)
    (hR : (1 + Real.log W.R) / (W.R + 1) ≤ 1 / (4 * Real.pi)) :
    2 * (∑ h ∈ W.powersOfP, U h * W.chiMean h).re ≤
      -(W.rho * W.Q) / (8 * Real.pi) + 2 * fourierC₆ * W.Delta := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hpi := Real.two_le_pi
  have hR0 : (0 : ℝ) < W.R + 1 := by positivity
  have hsum : ∑ h ∈ W.powersOfP, U h * W.chiMean h =
      (∑ h ∈ W.powersOfP, U h) * W.chiMean 1 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun h hh => by rw [W.chiMean_eq_of_mem_powersOfP hh]
  set a := ∑ h ∈ W.powersOfP, U h with ha
  set t : ℝ := W.rho * W.Q with ht
  set e := W.chiMean 1 + Complex.I / 4 * (t : ℂ) with he
  -- `|χ(1) + i ρQ/4| ≤ C₆ Δ`
  have hen : ‖e‖ ≤ fourierC₆ * W.Delta := by
    have : e = (n : ℂ)⁻¹ * ∑ g, (W.chi g 1 + Complex.I / 4 * (t : ℂ)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
        mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_mul]
      rfl
    rw [this, norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∑ g, (W.chi g 1 + Complex.I / 4 * (t : ℂ))‖
        ≤ (n : ℝ)⁻¹ * ∑ g : ZMod n, fourierC₆ * W.Delta := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ => W.norm_chi_one_add_le g)
      _ = fourierC₆ * W.Delta := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn.ne', one_mul]
  -- bounds for the coefficients `Û(h)`, `h ∈ 𝒫`
  have hcoef : ∀ h ∈ W.powersOfP, (U h).im ≤ -(1 / (2 * Real.pi * h)) + 1 / ((W.R : ℝ) + 1) ∧
      ‖U h‖ ≤ 1 / (2 * Real.pi * h) + 1 / ((W.R : ℝ) + 1) := by
    intro h hh
    obtain ⟨⟨c, rfl⟩, hR'⟩ := W.mem_powersOfP.mp hh
    exact hU.im_le_and_norm_le (Nat.one_le_pow _ _ (by have := W.eleven_le; omega)) hR'
  have hinv := W.sum_inv_powersOfP_le
  have hcard := W.card_powersOfP_le
  have hcardR : (W.powersOfP.card : ℝ) / ((W.R : ℝ) + 1) ≤ 1 / (4 * Real.pi) :=
    le_trans (div_le_div_of_nonneg_right hcard hR0.le) hR
  have hsplit : ∀ f : ℕ → ℝ, ∑ h ∈ W.powersOfP, (f h + 1 / ((W.R : ℝ) + 1)) =
      ∑ h ∈ W.powersOfP, f h + (W.powersOfP.card : ℝ) / ((W.R : ℝ) + 1) := by
    intro f
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hpi_sum : ∀ s : Finset ℕ, ∑ h ∈ s, 1 / (2 * Real.pi * h) =
      1 / (2 * Real.pi) * ∑ h ∈ s, (1 : ℝ) / h := by
    intro s
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [div_mul_div_comm, one_mul, mul_comm]
  have ha1 : ‖a‖ ≤ 1 := by
    calc ‖a‖ ≤ ∑ h ∈ W.powersOfP, ‖U h‖ := norm_sum_le _ _
      _ ≤ ∑ h ∈ W.powersOfP, (1 / (2 * Real.pi * h) + 1 / ((W.R : ℝ) + 1)) :=
          Finset.sum_le_sum fun h hh => (hcoef h hh).2
      _ = 1 / (2 * Real.pi) * ∑ h ∈ W.powersOfP, (1 : ℝ) / h +
            (W.powersOfP.card : ℝ) / ((W.R : ℝ) + 1) := by rw [hsplit, hpi_sum]
      _ ≤ 1 / (2 * Real.pi) * 2 + 1 / (4 * Real.pi) := by gcongr
      _ ≤ 1 := by
          rw [div_mul_eq_mul_div, div_add_div _ _ (by positivity) (by positivity),
            div_le_one (by positivity)]
          nlinarith
  have him : a.im ≤ -(1 / (4 * Real.pi)) := by
    have h1 : (1 : ℝ) ≤ ∑ h ∈ W.powersOfP, (1 : ℝ) / h := by
      have := Finset.single_le_sum (f := fun h : ℕ => (1 : ℝ) / h)
        (fun _ _ => by positivity) W.one_mem_powersOfP
      simpa using this
    calc a.im = ∑ h ∈ W.powersOfP, (U h).im := Complex.im_sum _ _
      _ ≤ ∑ h ∈ W.powersOfP, (-(1 / (2 * Real.pi * h)) + 1 / ((W.R : ℝ) + 1)) :=
          Finset.sum_le_sum fun h hh => (hcoef h hh).1
      _ = -(1 / (2 * Real.pi) * ∑ h ∈ W.powersOfP, (1 : ℝ) / h) +
            (W.powersOfP.card : ℝ) / ((W.R : ℝ) + 1) := by
          rw [hsplit, Finset.sum_neg_distrib, hpi_sum]
      _ ≤ -(1 / (2 * Real.pi) * 1) + 1 / (4 * Real.pi) := by gcongr
      _ = -(1 / (4 * Real.pi)) := by field_simp; ring
  have ht0 : 0 ≤ t := W.rho_mul_Q_nonneg
  have hchi1 : W.chiMean 1 = e - Complex.I / 4 * (t : ℂ) := by rw [he]; ring
  rw [hsum, hchi1, mul_sub, Complex.sub_re]
  have h1 : (a * e).re ≤ fourierC₆ * W.Delta := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    calc ‖a‖ * ‖e‖ ≤ 1 * ‖e‖ := by gcongr
      _ ≤ fourierC₆ * W.Delta := by rw [one_mul]; exact hen
  have h2 : (a * (Complex.I / 4 * (t : ℂ))).re = -(a.im * t / 4) := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [h2]
  have h3 : t / 2 * a.im ≤ t / 2 * -(1 / (4 * Real.pi)) :=
    mul_le_mul_of_nonneg_left him (by positivity)
  have h4 : t / 2 * -(1 / (4 * Real.pi)) = -t / (8 * Real.pi) := by field_simp; ring
  nlinarith

/-! ### The other frequencies -/

/-- `∑_{h=1}^{R} |Û(h)| ≤ 2𝓛 + 2`. -/
theorem sum_norm_coeff_le (U : ℤ → ℂ) (hU : IsFracMajorant W.R U) :
    ∑ h ∈ Finset.Icc 1 W.R, ‖U h‖ ≤ 2 * W.logE + 2 := by
  have hpi := Real.two_le_pi
  have hR0 : (0 : ℝ) < W.R + 1 := by positivity
  have hR1 : (1 : ℝ) ≤ W.R := by have := W.one_le_R; exact_mod_cast (show 1 ≤ W.R by omega)
  have hharm : ∑ h ∈ Finset.Icc 1 W.R, (1 : ℝ) / h ≤ 1 + Real.log W.R := by
    have := harmonic_le_one_add_log W.R
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this
    simpa [one_div] using this
  have hlogR : Real.log W.R ≤ W.logE := by
    unfold FourierSetup.logE
    exact Real.log_le_log (by linarith) W.R_bounds.2.2
  have hlogE := W.one_le_logE
  have hlog0 : 0 ≤ Real.log W.R := Real.log_nonneg hR1
  calc ∑ h ∈ Finset.Icc 1 W.R, ‖U h‖
      ≤ ∑ h ∈ Finset.Icc 1 W.R, (1 / (2 * Real.pi * h) + 1 / ((W.R : ℝ) + 1)) :=
        Finset.sum_le_sum fun h hh => by
          rw [Finset.mem_Icc] at hh
          exact (hU.im_le_and_norm_le hh.1 hh.2).2
    _ = 1 / (2 * Real.pi) * ∑ h ∈ Finset.Icc 1 W.R, (1 : ℝ) / h +
          (W.R : ℝ) / ((W.R : ℝ) + 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one_div,
          Finset.mul_sum, Nat.add_sub_cancel]
        congr 1
        exact Finset.sum_congr rfl fun h _ => by rw [div_mul_div_comm, one_mul, mul_comm]
    _ ≤ 1 * (1 + Real.log W.R) + 1 := by
        gcongr
        · rw [div_le_one (by positivity)]; linarith
        · rw [div_le_one hR0]; linarith
    _ ≤ 2 * W.logE + 2 := by linarith

/-- **Step 3: the other frequencies** (write-up: proof of `prop:outputheight`):
`2 Re ∑_{1 ≤ h ≤ R, h ∉ 𝒫} Û(h) χ(h) ≤ 4 C₆ (𝓛 + 1) Δ`. -/
theorem two_re_sum_not_powersOfP_le (U : ℤ → ℂ) (hU : IsFracMajorant W.R U) :
    2 * (∑ h ∈ Finset.Icc 1 W.R \ W.powersOfP, U h * W.chiMean h).re ≤
      4 * fourierC₆ * (W.logE + 1) * W.Delta := by
  have hC6 : 0 ≤ fourierC₆ := by
    unfold fourierC₆ fourierC₅ fourierC₂ fourierC₃ fourierC₄; positivity
  have hD : 0 ≤ W.Delta := by
    have := W.two_le_E; have := W.one_le_logE
    unfold Delta; positivity
  have hchi : ∀ h ∈ Finset.Icc 1 W.R \ W.powersOfP, ‖W.chiMean h‖ ≤ fourierC₆ * W.Delta := by
    intro h hh
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hh
    refine W.norm_chiMean_le fun g => W.norm_chi_le_of_not_pow g (by exact_mod_cast hh.1.1)
      (by exact_mod_cast hh.1.2) ?_
    rintro ⟨c, hc⟩
    have hc' : h = p ^ c := by exact_mod_cast hc
    exact hh.2 (W.mem_powersOfP.mpr ⟨⟨c, hc'⟩, hh.1.2⟩)
  calc 2 * (∑ h ∈ Finset.Icc 1 W.R \ W.powersOfP, U h * W.chiMean h).re
      ≤ 2 * ∑ h ∈ Finset.Icc 1 W.R \ W.powersOfP, ‖U h‖ * (fourierC₆ * W.Delta) := by
        gcongr
        refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
        exact Finset.sum_le_sum fun h hh => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hchi h hh) (norm_nonneg _)
    _ ≤ 2 * ∑ h ∈ Finset.Icc 1 W.R, ‖U h‖ * (fourierC₆ * W.Delta) := by
        gcongr
        exact Finset.sdiff_subset
    _ = 2 * (fourierC₆ * W.Delta) * ∑ h ∈ Finset.Icc 1 W.R, ‖U h‖ := by
        rw [← Finset.sum_mul]; ring
    _ ≤ 2 * (fourierC₆ * W.Delta) * (2 * W.logE + 2) := by
        gcongr; exact W.sum_norm_coeff_le U hU
    _ = 4 * fourierC₆ * (W.logE + 1) * W.Delta := by ring

/-! ### Conclusion -/

/-- `ρQ ≥ E^{-5/6}/2` (from `eq:beta`: `Q ≥ √E/2`). -/
theorem half_rpow_le_rho_mul_Q : W.E ^ (-(5 : ℝ) / 6) / 2 ≤ W.rho * W.Q := by
  have hE0 : 0 < W.E := by linarith [W.two_le_E]
  have hQ := W.Q_pos
  have hQsq := W.Q_sq_ge
  have hsq : Real.sqrt W.E / 2 ≤ W.Q := by
    have : (Real.sqrt W.E / 2) ^ 2 ≤ W.Q ^ 2 := by
      rw [div_pow, Real.sq_sqrt hE0.le]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) hQ.le (by norm_num)).mp this
  calc W.E ^ (-(5 : ℝ) / 6) / 2 = W.E ^ (-(4 : ℝ) / 3) * (Real.sqrt W.E / 2) := by
        rw [Real.sqrt_eq_rpow, mul_div_assoc', ← Real.rpow_add hE0]; norm_num
    _ ≤ W.rho * W.Q := by
        unfold FourierSetup.rho
        exact mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hE0.le _)

end FourierWeights

/-- **The height of the modified element** (write-up: `prop:outputheight`).
There is an absolute constant `E₁ ≥ 2` such that `𝔼 ht(-Y') ≤ 1/2 - E^{-5/6}/(32π)` whenever
`E ≥ E₁`. -/
theorem exists_outputHeight_bound :
    ∃ E₁ : ℝ, 2 ≤ E₁ ∧ ∀ (p n : ℕ) [NeZero n] (W : FourierWeights p n), E₁ ≤ W.E →
      W.modExpect (fun X I η => height p n (-(W.Y' X I η))) ≤
        1 / 2 - W.E ^ (-(5 : ℝ) / 6) / (32 * Real.pi) := by
  have hC6 : 0 ≤ fourierC₆ := by
    unfold fourierC₆ fourierC₅ fourierC₂ fourierC₃ fourierC₄; positivity
  set M : ℝ := 128 * (1 + 10 * fourierC₆ * 96 ^ 4) with hM
  have hM128 : 128 ≤ M := by
    have : 0 ≤ 10 * fourierC₆ * 96 ^ 4 := by positivity
    linarith
  have hM1 : 1 ≤ M := by linarith
  have hM12 : M ≤ M ^ 12 := le_self_pow₀ hM1 (by norm_num)
  refine ⟨M ^ 12, by linarith, fun p n _ W hE => ?_⟩
  have hpi := Real.two_le_pi
  have hpi4 := Real.pi_le_four
  have hE2 := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  set E := W.E with hEdef
  -- `v = E^{1/12} ≥ M`
  set v := E ^ ((1 : ℝ) / 12) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hE0 _
  have hvM : M ≤ v := by
    have : (M ^ 12) ^ ((1 : ℝ) / 12) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [← this]; exact Real.rpow_le_rpow (by positivity) hE (by norm_num)
  have hE10k : 10000 ≤ E := by
    have h1 : (10000 : ℝ) ≤ M ^ 2 := by nlinarith
    have h2 : M ^ 2 ≤ M ^ 12 := pow_le_pow_right₀ hM1 (by norm_num)
    linarith
  have hRE : E ≤ W.R := by unfold FourierSetup.R; exact Nat.le_ceil _
  -- the condition of the step "powers of `p`"
  have hR : (1 + Real.log W.R) / (W.R + 1) ≤ 1 / (4 * Real.pi) := by
    have hR0 : (0 : ℝ) < W.R := by linarith
    set s := Real.sqrt (W.R : ℝ) with hs
    have hs100 : 100 ≤ s := by
      rw [show (100 : ℝ) = Real.sqrt 10000 by
        rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hss : s ^ 2 = W.R := Real.sq_sqrt hR0.le
    have hlog : Real.log W.R ≤ 2 * s := by
      have := Real.log_le_rpow_div (x := (W.R : ℝ)) hR0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← Real.sqrt_eq_rpow] at this
      linarith
    have hl0 : 0 ≤ 1 + Real.log W.R := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ W.R by linarith); linarith
    have h1 : (1 + Real.log W.R) * (4 * Real.pi) ≤ (1 + 2 * s) * 16 := by
      calc (1 + Real.log W.R) * (4 * Real.pi) ≤ (1 + Real.log W.R) * 16 := by gcongr; linarith
        _ ≤ (1 + 2 * s) * 16 := by gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- the majorant and the three steps
  obtain ⟨U, hU⟩ := exists_isFracMajorant W.R (by have := W.one_le_R; omega)
  have hsub : W.powersOfP ⊆ Finset.Icc 1 W.R := by
    intro h hh
    obtain ⟨⟨c, rfl⟩, hR'⟩ := W.mem_powersOfP.mp hh
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_pow _ _ (by have := W.eleven_le; omega), hR'⟩
  have h1 := W.modExpect_height_neg_le U hU
  rw [← Finset.sum_sdiff hsub, Complex.add_re] at h1
  have h2 := W.two_re_sum_powersOfP_le U hU hR
  have h3 := W.two_re_sum_not_powersOfP_le U hU
  have hU0 : (U 0).re ≤ 1 / 2 + 1 / E := by
    have e1 := Complex.re_le_norm (U 0 - 1 / 2)
    have e2 := hU.coeff_zero
    have e3 : 1 / ((W.R : ℝ) + 1) ≤ 1 / E := one_div_le_one_div_of_le hE0 (by linarith)
    have : (U 0 - 1 / 2).re = (U 0).re - 1 / 2 := by simp
    linarith
  -- `ρQ/(8π) ≥ 2 Y` with `Y = E^{-5/6}/(32π)`
  set X := E ^ (-(5 : ℝ) / 6) with hX
  set Y := X / (32 * Real.pi) with hY
  have hρQ : 2 * Y ≤ W.rho * W.Q / (8 * Real.pi) := by
    have := W.half_rpow_le_rho_mul_Q
    rw [hY, show 2 * (X / (32 * Real.pi)) = X / 2 / (8 * Real.pi) by field_simp; ring]
    exact div_le_div_of_nonneg_right this (by positivity)
  -- the error terms are at most `Y`
  set L := W.logE with hL
  have hL1 : 1 ≤ L := W.one_le_logE
  have hΔ : W.Delta = E⁻¹ * L ^ 3 := rfl
  have hEi : 0 ≤ E⁻¹ := by positivity
  have e1 : 2 * fourierC₆ * W.Delta + 4 * fourierC₆ * (L + 1) * W.Delta ≤
      10 * fourierC₆ * L ^ 4 * E⁻¹ := by
    rw [hΔ]
    have hP : 0 ≤ fourierC₆ * E⁻¹ * L ^ 3 := by positivity
    have : fourierC₆ * E⁻¹ * L ^ 3 * (4 * L + 6) ≤ fourierC₆ * E⁻¹ * L ^ 3 * (10 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) hP
    nlinarith
  have hw : L ≤ 96 * E ^ ((1 : ℝ) / 48) := log_two_mul_le_rpow (E := E) (by linarith)
  have hw4 : (E ^ ((1 : ℝ) / 48)) ^ 4 = v := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hE0.le]; norm_num
  have hL4 : L ^ 4 ≤ 96 ^ 4 * v := by
    rw [← hw4, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) hw 4
  have hv1 : 1 ≤ v := by linarith
  have k1 : 1 + 10 * fourierC₆ * L ^ 4 ≤ (1 + 10 * fourierC₆ * 96 ^ 4) * v := by
    have : 10 * fourierC₆ * L ^ 4 ≤ 10 * fourierC₆ * (96 ^ 4 * v) :=
      mul_le_mul_of_nonneg_left hL4 (by positivity)
    nlinarith
  have k2 : 32 * Real.pi * (1 + 10 * fourierC₆ * L ^ 4) ≤ M * v := by
    have h0 : 0 ≤ 1 + 10 * fourierC₆ * L ^ 4 := by positivity
    calc 32 * Real.pi * (1 + 10 * fourierC₆ * L ^ 4)
        ≤ 128 * ((1 + 10 * fourierC₆ * 96 ^ 4) * v) := by
          apply mul_le_mul (by linarith) k1 h0 (by norm_num)
      _ = M * v := by rw [hM]; ring
  have k3 : M * v ≤ v ^ 2 := by nlinarith
  have hv2 : v ^ 2 * E⁻¹ = X := by
    rw [hv, hX, ← Real.rpow_natCast, ← Real.rpow_mul hE0.le, ← Real.rpow_neg_one,
      ← Real.rpow_add hE0]
    norm_num
  have e2 : (1 + 10 * fourierC₆ * L ^ 4) * E⁻¹ ≤ Y := by
    rw [hY, ← hv2, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (k2.trans k3) hEi
    calc (1 + 10 * fourierC₆ * L ^ 4) * E⁻¹ * (32 * Real.pi) =
          32 * Real.pi * (1 + 10 * fourierC₆ * L ^ 4) * E⁻¹ := by ring
      _ ≤ v ^ 2 * E⁻¹ := this
  have hEinv : 1 / E = E⁻¹ := one_div E
  have hYX : X / (32 * Real.pi) = Y := rfl
  have hfin : W.modExpect (fun X I η => height p n (-(W.Y' X I η))) ≤ 1 / 2 - Y := by
    have : -(W.rho * W.Q) / (8 * Real.pi) = -(W.rho * W.Q / (8 * Real.pi)) := by ring
    rw [this] at h2
    linarith
  exact hfin

end DembowskiOstrom
