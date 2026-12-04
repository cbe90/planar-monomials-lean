module

public import DembowskiOstrom.Fourier.TrigPoly
public import DembowskiOstrom.Fourier.VaalerCriterion
public import DembowskiOstrom.Fourier.VaalerSums

@[expose] public section

/-!
# Vaaler's approximation of the sawtooth function

Write-up: `fourier.tex`, proof of `lem:majorant`, which quotes Vaaler, *Some extremal
functions in Fourier analysis*, Bull. AMS 12 (1985), Theorem 18.  The write-up does not
prove this theorem; it is an external result (Beurling–Selberg extremal functions).
Mathlib has no theory of such extremal functions.  Vaaler's polynomial is explicit,
`ς*(ξ) = -∑_{1 ≤ |h| ≤ r} (2πih)⁻¹ ĝ(h/(r+1)) e(hξ)` with
`ĝ(t) = πt(1-|t|) cot(πt) + |t|`, and the inequality is proved here directly for these
explicit coefficients (see Vaaler's paper, Section 7, and Montgomery, *Ten lectures on the
interface between analytic number theory and harmonic analysis*, Chapter 1).

## Proof outline

We prove the theorem directly for Vaaler's polynomial, by an interpolation argument.  Let
`N = r ≥ 1`, `M = N + 1`, `W_k = π (k/M)(1 - k/M) cot(πk/M) + k/M` (`vaalerWeight`),
`P(x) = -(1/π) ∑_{k=1}^{N} (W_k/k) sin(2πkx)` (`vaalerPoly`; it is `ς*(x)` for the
coefficients `vaalerCoeff`), `𝓕_N(x) = 1 + 2 ∑_{k=1}^{N} (1 - k/M) cos(2πkx)` (`fejerReal`)
and `Q = P + 𝓕_N/(2M)`.

1. `P`, `𝓕_N`, their derivatives and symmetries are explicit finite sums
   (`Fourier/VaalerSums.lean`).
2. *Zero counting*: a nonzero real trigonometric polynomial of degree `≤ N` has at most `2N`
   zeros in any interval `[a, a + 1)` (`IsTrigPolyLE.eq_zero_of_card_lt`, via a complex
   polynomial of degree `≤ 2N`; `Fourier/TrigZeros.lean`).
3. *Saturation*: if it has `2N` such zeros, they are simple
   (`IsTrigPolyLE.hasDerivAt_ne_zero_of_card_eq`: Rolle on the `2N` cyclic gaps, then
   zero counting for the derivative).
4. *Majorant criterion* (`sub_half_le_of_interpolation`, `Fourier/VaalerCriterion.lean`): a
   real trigonometric polynomial `Q` of degree `≤ N` with `Q(0) = 1/2`, `Q'(0) < 1`,
   `Q(j/M) = j/M - 1/2` and `Q'(j/M) = 1` (`1 ≤ j ≤ N`) satisfies `Q(x) ≥ x - 1/2` on
   `[0, 1]`: the `N` grid zeros of `h = Q' - 1` and the `N` zeros given by Rolle between them
   are all its zeros in `[0, 1)` and are simple, so the sign of `h` alternates.
5. *Interpolation data*: `Q` has these data, by the reflection `k ↦ M - k` and the sums
   `∑_{k=1}^{N} cos(2πkj/M) = -1`, `∑_{k=1}^{N} cot(πk/M) sin(2πkj/M) = M - 2j`
   (`Fourier/VaalerSums.lean`).
6. *Reflection*: `P` is odd and `𝓕_N` even, so applying step 4 at `1 - x` gives
   `P - 𝓕_N/(2M) ≤ x - 1/2 ≤ P + 𝓕_N/(2M)` on `(0, 1)`; at `ξ = 0` both sides are trivial.
-/

namespace DembowskiOstrom

/-- The centred sawtooth `ς(ξ) = {ξ} - 1/2` for `ξ ≠ 0` and `ς(0) = 0`
(write-up: proof of `lem:majorant`). -/
noncomputable def centredFrac (ξ : UnitAddCircle) : ℝ :=
  if ξ = 0 then 0 else frac ξ - 1 / 2

/-- The Fourier coefficients of the Fejér kernel
`𝓕_r(ξ) = ∑_{|h| ≤ r} (1 - |h|/(r+1)) e(hξ)` (write-up: proof of `lem:majorant`). -/
noncomputable def fejerCoeff (r : ℕ) (h : ℤ) : ℂ :=
  if |h| ≤ r then (((1 : ℝ) - |(h : ℝ)| / ((r : ℝ) + 1) : ℝ) : ℂ) else 0

open Real

/-! ### Vaaler's coefficients -/

/-- Vaaler's coefficients `ς*^(h) = -(2πih)⁻¹ W(|h|) = (W(|h|)/(2πh)) i` for `|h| ≤ N`
(and `0` otherwise; `ς*^(0) = 0`). -/
noncomputable def vaalerCoeff (N : ℕ) (h : ℤ) : ℂ :=
  if |h| ≤ N then ((vaalerWeight N |(h : ℝ)| / (2 * π * h) : ℝ) : ℂ) * Complex.I else 0

/-- `vaalerCoeff N h = 0` for `|h| > N`. -/
theorem vaalerCoeff_eq_zero (N : ℕ) (h : ℤ) (hh : (N : ℤ) < |h|) : vaalerCoeff N h = 0 := by
  simp [vaalerCoeff, not_le.mpr hh]

/-- `vaalerCoeff N (-h) = conj (vaalerCoeff N h)`. -/
theorem vaalerCoeff_neg (N : ℕ) (h : ℤ) :
    vaalerCoeff N (-h) = (starRingEnd ℂ) (vaalerCoeff N h) := by
  unfold vaalerCoeff
  rw [abs_neg]
  split_ifs
  · simp only [Int.cast_neg, abs_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  · simp

/-- The real part of Vaaler's trigonometric polynomial is `vaalerPoly`. -/
theorem re_trigSum_vaalerCoeff (N : ℕ) (x : ℝ) :
    (trigSum N (vaalerCoeff N) x).re = vaalerPoly N x := by
  rw [re_trigSum_eq]
  have h0 : vaalerCoeff N 0 = 0 := by simp [vaalerCoeff]
  rw [h0, Complex.zero_re, zero_add]
  unfold vaalerPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_Icc.mp hk
  have hkN : |((k : ℕ) : ℤ)| ≤ N := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk.2
  have hkZ : ((k : ℕ) : ℤ) ≤ N := by exact_mod_cast hk.2
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    positivity
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e1 : vaalerCoeff N k = ((vaalerWeight N k / (2 * π * k) : ℝ) : ℂ) * Complex.I := by
    simp only [vaalerCoeff, Nat.abs_cast, hkZ, ↓reduceIte, Int.cast_natCast]
  have e2 : vaalerCoeff N (-(k : ℤ)) =
      ((-(vaalerWeight N k / (2 * π * k)) : ℝ) : ℂ) * Complex.I := by
    simp only [vaalerCoeff, abs_neg, Nat.abs_cast, hkZ, ↓reduceIte, Int.cast_neg,
      Int.cast_natCast]
    rw [mul_neg, div_neg]
  rw [e1, e2]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  field_simp
  ring

/-- The real part of the Fejér kernel is `fejerReal`. -/
theorem re_trigSum_fejerCoeff (N : ℕ) (x : ℝ) :
    (trigSum N (fejerCoeff N) x).re = fejerReal N x := by
  rw [re_trigSum_eq]
  unfold fejerReal
  have h0 : fejerCoeff N 0 = 1 := by simp [fejerCoeff]
  rw [h0, Complex.one_re, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk := Finset.mem_Icc.mp hk
  have hkN : |((k : ℕ) : ℤ)| ≤ N := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk.2
  have hkZ : ((k : ℕ) : ℤ) ≤ N := by exact_mod_cast hk.2
  have e1 : fejerCoeff N k = ((1 - (k : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) := by
    simp only [fejerCoeff, Nat.abs_cast, hkZ, ↓reduceIte, Int.cast_natCast]
  have e2 : fejerCoeff N (-(k : ℤ)) = ((1 - (k : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) := by
    simp only [fejerCoeff, abs_neg, Nat.abs_cast, hkZ, ↓reduceIte, Int.cast_neg,
      Int.cast_natCast]
  rw [e1, e2]
  simp only [Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `P + 𝓕_N/(2N+2)` is a real trigonometric polynomial of degree `≤ N`. -/
theorem isTrigPolyLE_vaalerMajorant (N : ℕ) :
    IsTrigPolyLE N (fun x => vaalerPoly N x + fejerReal N x / (2 * ((N : ℝ) + 1))) := by
  refine ⟨fun k => vaalerCoeff N k + ((1 / (2 * ((N : ℝ) + 1)) : ℝ) : ℂ) * fejerCoeff N k,
    fun x => ?_⟩
  rw [trigSum_add, trigSum_const_mul, Complex.add_re, Complex.re_ofReal_mul,
    re_trigSum_vaalerCoeff, re_trigSum_fejerCoeff]
  ring

/-- `x - 1/2 ≤ P(x) + 𝓕_N(x)/(2N+2)` on `[0, 1]` (the majorant criterion applied to Vaaler's
polynomial). -/
theorem sub_half_le_vaalerMajorant {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - 1 / 2 ≤ vaalerPoly N x + fejerReal N x / (2 * ((N : ℝ) + 1)) := by
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  refine sub_half_le_of_interpolation hN
    (Q := fun x => vaalerPoly N x + fejerReal N x / (2 * ((N : ℝ) + 1)))
    (Q' := fun x => vaalerPolyDeriv N x + fejerRealDeriv N x / (2 * ((N : ℝ) + 1)))
    (isTrigPolyLE_vaalerMajorant N)
    (fun y => (hasDerivAt_vaalerPoly N y).add ((hasDerivAt_fejerReal N y).div_const _))
    ?_ ?_ ?_ ?_ hx0 hx1
  · rw [vaalerPoly_zero, fejerReal_zero]
    field_simp
    ring
  · rw [vaalerPolyDeriv_zero, fejerRealDeriv_zero, zero_div, add_zero]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · intro j hj1 hjN
    rw [vaalerPoly_grid hj1 hjN, fejerReal_grid hj1 hjN, zero_div, add_zero]
  · intro j hj1 hjN
    rw [vaalerPolyDeriv_grid hj1 hjN, fejerRealDeriv_grid, zero_div, add_zero]

/-- `|x - 1/2 - P(x)| ≤ 𝓕_N(x)/(2N+2)` on `[0, 1]` (step 6 of the proof outline). -/
theorem abs_sub_vaalerPoly_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |x - 1 / 2 - vaalerPoly N x| ≤ fejerReal N x / (2 * ((N : ℝ) + 1)) := by
  rw [abs_le]
  constructor
  · have := sub_half_le_vaalerMajorant hN (x := 1 - x) (by linarith) (by linarith)
    rw [vaalerPoly_one_sub, fejerReal_one_sub] at this
    linarith
  · have := sub_half_le_vaalerMajorant hN hx0 hx1
    linarith

/-! ### Vaaler's theorem -/

/-- **Vaaler's approximation of the sawtooth** (Vaaler 1985, Theorem 18;
write-up: quoted in the proof of `lem:majorant`, not proved there).  For every `r ≥ 1`
there is a real trigonometric polynomial `ς*` of degree at most `r` (coefficients `S`,
with `S(-h) = conj S(h)`) such that `|ς(ξ) - ς*(ξ)| ≤ 𝓕_r(ξ) / (2r + 2)` for all `ξ`.
Proved here for Vaaler's coefficients `vaalerCoeff r`, following the proof outline in the
module docstring. -/
theorem exists_vaaler_approx (r : ℕ) (hr : 1 ≤ r) :
    ∃ S : ℤ → ℂ, (∀ h : ℤ, (r : ℤ) < |h| → S h = 0) ∧
      (∀ h : ℤ, S (-h) = (starRingEnd ℂ) (S h)) ∧
      ∀ ξ : UnitAddCircle,
        |centredFrac ξ - (oneVarEval r S ξ).re| ≤
          (oneVarEval r (fejerCoeff r) ξ).re / (2 * (r : ℝ) + 2) := by
  refine ⟨vaalerCoeff r, vaalerCoeff_eq_zero r, vaalerCoeff_neg r, fun ξ => ?_⟩
  obtain ⟨x, hx0, hx1, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ (x : UnitAddCircle) = ξ :=
    ⟨frac ξ, frac_nonneg ξ, frac_lt_one ξ, coe_frac ξ⟩
  rw [oneVarEval_coe, oneVarEval_coe, re_trigSum_vaalerCoeff, re_trigSum_fejerCoeff,
    show 2 * (r : ℝ) + 2 = 2 * ((r : ℝ) + 1) by ring]
  have hfrac : frac (x : UnitAddCircle) = x := frac_eq_of_mem_Ico hx0 hx1 rfl
  by_cases hx : (x : UnitAddCircle) = 0
  · have hx' : x = 0 := by rw [← hfrac, hx, frac_zero]
    subst hx'
    simp only [centredFrac, hx, ↓reduceIte, vaalerPoly_zero, fejerReal_zero, sub_zero, abs_zero]
    positivity
  · simp only [centredFrac, hx, ↓reduceIte, hfrac]
    exact abs_sub_vaalerPoly_le hr hx0 hx1.le

end DembowskiOstrom
