module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section

/-!
# Vaaler's polynomial and the Fejér kernel: explicit finite sums

Tool for Vaaler's approximation theorem (`exists_vaaler_approx`,
quoted in the proof of `lem:majorant`, `fourier.tex`).  With `M = N + 1`:

* `vaalerWeight N t = π (t/M)(1 - t/M) cot(πt/M) + t/M` (Vaaler's `ψ(t/M)`),
* `vaalerPoly N x = -(1/π) ∑_{k=1}^{N} (W_k/k) sin(2πkx)` (the approximation `ς*`),
* `fejerReal N x = 1 + 2 ∑_{k=1}^{N} (1 - k/M) cos(2πkx)` (the Fejér kernel `𝓕_N`),

their derivatives, their values and derivatives at `0` and at the grid points `j/M`
(`1 ≤ j ≤ N`), and their symmetry under `x ↦ 1 - x`.  The grid values come from the
reflection `k ↦ M - k` (`W_k + W_{M-k} = 1`, `W_k/k - W_{M-k}/(M-k) = (π/M) cot(πk/M)`) and
the finite sums `∑_{k=1}^{N} cos(2πkj/M) = -1` and
`∑_{k=1}^{N} cot(πk/M) sin(2πkj/M) = M - 2j` (step 5 of the proof outline in `Fourier/Vaaler.lean`).
-/

namespace DembowskiOstrom

open Real Finset

/-! ### Reindexing sums over `1 ≤ k ≤ N` -/

/-- Reflection `k ↦ N + 1 - k` of a sum over `1 ≤ k ≤ N`. -/
theorem sum_Icc_reflect (N : ℕ) (f : ℝ → ℝ) :
    ∑ k ∈ Icc 1 N, f (k : ℝ) = ∑ k ∈ Icc 1 N, f ((N : ℝ) + 1 - k) := by
  refine Finset.sum_nbij' (fun k => N + 1 - k) (fun k => N + 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    congr 1
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring

/-- Averaging a sum over `1 ≤ k ≤ N` with its reflection `k ↦ N + 1 - k`. -/
theorem two_mul_sum_Icc_eq (N : ℕ) (f : ℝ → ℝ) :
    2 * ∑ k ∈ Icc 1 N, f (k : ℝ) = ∑ k ∈ Icc 1 N, (f k + f ((N : ℝ) + 1 - k)) := by
  rw [two_mul]
  nth_rewrite 2 [sum_Icc_reflect]
  rw [← Finset.sum_add_distrib]

/-- Splitting off the term `k = 0` of a sum over `0 ≤ k ≤ N`. -/
theorem sum_range_succ_eq_add_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ range (N + 1), f k = f 0 + ∑ k ∈ Icc 1 N, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-! ### Two finite trigonometric sums -/

/-- `∑_{k=1}^{N} cos(2πkj/(N+1)) = -1` for `1 ≤ j ≤ N` (step 5 of the proof outline in `Fourier/Vaaler.lean`, (2)):
geometric sum of the `(N+1)`-th roots of unity. -/
theorem sum_cos_grid {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ∑ k ∈ Icc 1 N, Real.cos (2 * π * k * (j / ((N : ℝ) + 1))) = -1 := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set ω : ℂ := Complex.exp (2 * π * Complex.I * ((j : ℂ) / ((N : ℂ) + 1))) with hω
  have hpow : ∀ k : ℕ, ω ^ k =
      Complex.exp (((2 * π * k * (j / ((N : ℝ) + 1)) : ℝ) : ℂ) * Complex.I) := by
    intro k
    rw [hω, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hωM : ω ^ (N + 1) = 1 := by
    rw [hω, ← Complex.exp_nat_mul]
    have hM' : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have : ((N + 1 : ℕ) : ℂ) * (2 * π * Complex.I * ((j : ℂ) / ((N : ℂ) + 1))) =
        (j : ℕ) * (2 * π * Complex.I) := by
      push_cast
      field_simp
    rw [this, Complex.exp_nat_mul_two_pi_mul_I]
  have hω1 : ω ≠ 1 := by
    intro h1
    rw [hω, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : ((j : ℂ) / ((N : ℂ) + 1)) = (n : ℂ) := by
      rw [show (2 * π * Complex.I * ((j : ℂ) / ((N : ℂ) + 1))) =
        ((j : ℂ) / ((N : ℂ) + 1)) * (2 * π * Complex.I) by ring] at hn
      exact mul_right_cancel₀ h2pi hn
    have h3 : ((j : ℝ) / ((N : ℝ) + 1)) = (n : ℝ) := by
      have : (((j : ℝ) / ((N : ℝ) + 1) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by push_cast; exact h2
      exact Complex.ofReal_inj.mp this
    have h4 : 0 < (n : ℝ) := by
      rw [← h3]
      have : (0 : ℝ) < j := by exact_mod_cast hj1
      positivity
    have h5 : (n : ℝ) < 1 := by
      rw [← h3, div_lt_one hM]
      have : (j : ℝ) ≤ N := by exact_mod_cast hjN
      linarith
    have h6 : 0 < n := by exact_mod_cast h4
    have h7 : n < 1 := by exact_mod_cast h5
    omega
  have hgeom : ∑ k ∈ range (N + 1), ω ^ k = 0 := by
    rw [geom_sum_eq hω1, hωM, sub_self, zero_div]
  have hre : ∑ k ∈ range (N + 1), Real.cos (2 * π * k * (j / ((N : ℝ) + 1))) = 0 := by
    have := congrArg Complex.re hgeom
    rw [Complex.re_sum, Complex.zero_re] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hpow, Complex.exp_ofReal_mul_I_re]
  rw [sum_range_succ_eq_add_sum_Icc (fun k : ℕ => Real.cos (2 * π * k * (j / ((N : ℝ) + 1))))]
    at hre
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero] at hre
  linarith

/-- `sin(2(j+1)θ) cos θ = sin θ (1 + cos(2(j+1)θ) + 2 ∑_{r=1}^{j} cos(2rθ))`, i.e.
`cot θ sin(2(j+1)θ) = 1 + cos(2(j+1)θ) + 2 ∑_{r=1}^{j} cos(2rθ)` when `sin θ ≠ 0`. -/
theorem sin_mul_cos_eq_sin_mul_sum (θ : ℝ) (j : ℕ) :
    Real.sin (2 * ((j : ℝ) + 1) * θ) * Real.cos θ =
      Real.sin θ * (1 + Real.cos (2 * ((j : ℝ) + 1) * θ) +
        2 * ∑ r ∈ Icc 1 j, Real.cos (2 * r * θ)) := by
  induction j with
  | zero =>
    rw [Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    simp only [Nat.cast_zero, zero_add, mul_one]
    rw [Real.sin_two_mul, Real.cos_two_mul]
    ring
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have e1 : 2 * (((j + 1 : ℕ) : ℝ) + 1) * θ = 2 * ((j : ℝ) + 1) * θ + 2 * θ := by
      push_cast; ring
    have e2 : 2 * (((j + 1 : ℕ) : ℝ)) * θ = 2 * ((j : ℝ) + 1) * θ := by
      push_cast; ring
    rw [e1, e2, Real.sin_add, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    linear_combination ih + (2 * Real.cos θ * Real.sin (2 * ((j : ℝ) + 1) * θ)) *
      Real.sin_sq_add_cos_sq θ

/-- `∑_{k=1}^{N} cot(πk/(N+1)) sin(2πkj/(N+1)) = N + 1 - 2j` for `1 ≤ j ≤ N`
(step 5 of the proof outline in `Fourier/Vaaler.lean`, (3)). -/
theorem sum_cot_mul_sin_grid {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    ∑ k ∈ Icc 1 N, Real.cot (π * k / ((N : ℝ) + 1)) *
      Real.sin (2 * π * k * (j / ((N : ℝ) + 1))) = (N : ℝ) + 1 - 2 * j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hterm : ∀ k ∈ Icc 1 N, Real.cot (π * k / ((N : ℝ) + 1)) *
      Real.sin (2 * π * k * (((i + 1 : ℕ) : ℝ) / ((N : ℝ) + 1))) =
      1 + Real.cos (2 * π * k * (((i + 1 : ℕ) : ℝ) / ((N : ℝ) + 1))) +
        2 * ∑ r ∈ Icc 1 i, Real.cos (2 * π * k * ((r : ℝ) / ((N : ℝ) + 1))) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    set θ := π * k / ((N : ℝ) + 1) with hθ
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hkN : (k : ℝ) ≤ N := by exact_mod_cast hk.2
    have hsin : Real.sin θ ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi ?_ ?_).ne'
      · rw [hθ]; have := Real.pi_pos; positivity
      · rw [hθ, div_lt_iff₀ hM]
        have := Real.pi_pos
        nlinarith
    have h1 := sin_mul_cos_eq_sin_mul_sum θ i
    have e1 : 2 * π * k * (((i + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) = 2 * ((i : ℝ) + 1) * θ := by
      rw [hθ]; push_cast; ring
    have e2 : ∀ r : ℕ, 2 * π * k * ((r : ℝ) / ((N : ℝ) + 1)) = 2 * r * θ := by
      intro r; rw [hθ]; ring
    rw [e1, Real.cot_eq_cos_div_sin]
    simp_rw [e2]
    rw [div_mul_eq_mul_div, div_eq_iff hsin]
    linear_combination h1
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hA : ∑ k ∈ Icc 1 N, (1 : ℝ) = N := by simp
  have hB := sum_cos_grid (N := N) (j := i + 1) (by omega) hjN
  have hC : ∑ k ∈ Icc 1 N, 2 * ∑ r ∈ Icc 1 i,
      Real.cos (2 * π * k * ((r : ℝ) / ((N : ℝ) + 1))) = -2 * i := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun r hr => sum_cos_grid (N := N) (j := r)
      (Finset.mem_Icc.mp hr).1 (by have := (Finset.mem_Icc.mp hr).2; omega))]
    simp
  rw [hA, hB, hC]
  push_cast
  ring

/-! ### Vaaler's weights -/

/-- Vaaler's weight `W(t) = π (t/M)(1 - t/M) cot(πt/M) + t/M`, `M = N + 1` (Vaaler's
`ψ(t/M)`; tool for `exists_vaaler_approx`). -/
noncomputable def vaalerWeight (N : ℕ) (t : ℝ) : ℝ :=
  π * (t / ((N : ℝ) + 1)) * (1 - t / ((N : ℝ) + 1)) * Real.cot (π * t / ((N : ℝ) + 1)) +
    t / ((N : ℝ) + 1)

/-- `cot(π - x) = -cot x`. -/
theorem cot_pi_sub (x : ℝ) : Real.cot (π - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

/-- `cot(π(M - t)/M) = -cot(πt/M)`, `M = N + 1`. -/
theorem cot_reflect (N : ℕ) (t : ℝ) :
    Real.cot (π * ((N : ℝ) + 1 - t) / ((N : ℝ) + 1)) = -Real.cot (π * t / ((N : ℝ) + 1)) := by
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [show π * ((N : ℝ) + 1 - t) / ((N : ℝ) + 1) = π - π * t / ((N : ℝ) + 1) by
    field_simp, cot_pi_sub]

/-- `W(t) + W(M - t) = 1` (step 5 of the proof outline in `Fourier/Vaaler.lean`, (R1)). -/
theorem vaalerWeight_add_reflect (N : ℕ) (t : ℝ) :
    vaalerWeight N t + vaalerWeight N ((N : ℝ) + 1 - t) = 1 := by
  unfold vaalerWeight
  rw [cot_reflect]
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `W(t)/t - W(M - t)/(M - t) = (π/M) cot(πt/M)` (step 5 of the proof outline in `Fourier/Vaaler.lean`, (R2)). -/
theorem vaalerWeight_div_sub_reflect (N : ℕ) {t : ℝ} (ht0 : t ≠ 0) (htM : t ≠ (N : ℝ) + 1) :
    vaalerWeight N t / t - vaalerWeight N ((N : ℝ) + 1 - t) / ((N : ℝ) + 1 - t) =
      π / ((N : ℝ) + 1) * Real.cot (π * t / ((N : ℝ) + 1)) := by
  unfold vaalerWeight
  rw [cot_reflect]
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hMt : ((N : ℝ) + 1 - t) ≠ 0 := sub_ne_zero.mpr (Ne.symm htM)
  field_simp
  ring

/-! ### Reflection of the grid characters -/

/-- `sin(2π(M - t)j/M) = -sin(2πtj/M)`, `M = N + 1`. -/
theorem sin_grid_reflect (N j : ℕ) (t : ℝ) :
    Real.sin (2 * π * ((N : ℝ) + 1 - t) * (j / ((N : ℝ) + 1))) =
      -Real.sin (2 * π * t * (j / ((N : ℝ) + 1))) := by
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [show 2 * π * ((N : ℝ) + 1 - t) * (j / ((N : ℝ) + 1)) =
    (j : ℕ) * (2 * π) - 2 * π * t * (j / ((N : ℝ) + 1)) by field_simp]
  exact Real.sin_nat_mul_two_pi_sub _ _

/-- `cos(2π(M - t)j/M) = cos(2πtj/M)`, `M = N + 1`. -/
theorem cos_grid_reflect (N j : ℕ) (t : ℝ) :
    Real.cos (2 * π * ((N : ℝ) + 1 - t) * (j / ((N : ℝ) + 1))) =
      Real.cos (2 * π * t * (j / ((N : ℝ) + 1))) := by
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [show 2 * π * ((N : ℝ) + 1 - t) * (j / ((N : ℝ) + 1)) =
    (j : ℕ) * (2 * π) - 2 * π * t * (j / ((N : ℝ) + 1)) by field_simp]
  exact Real.cos_nat_mul_two_pi_sub _ _

/-! ### Vaaler's polynomial and the Fejér kernel -/

/-- Vaaler's polynomial `P(x) = -(1/π) ∑_{k=1}^{N} (W_k/k) sin(2πkx)` (the approximation
`ς*` of `exists_vaaler_approx`). -/
noncomputable def vaalerPoly (N : ℕ) (x : ℝ) : ℝ :=
  -(1 / π) * ∑ k ∈ Icc 1 N, vaalerWeight N k / k * Real.sin (2 * π * k * x)

/-- The derivative `P'(x) = -2 ∑_{k=1}^{N} W_k cos(2πkx)` of Vaaler's polynomial. -/
noncomputable def vaalerPolyDeriv (N : ℕ) (x : ℝ) : ℝ :=
  -2 * ∑ k ∈ Icc 1 N, vaalerWeight N k * Real.cos (2 * π * k * x)

/-- The Fejér kernel `𝓕_N(x) = 1 + 2 ∑_{k=1}^{N} (1 - k/(N+1)) cos(2πkx)` as a real
function. -/
noncomputable def fejerReal (N : ℕ) (x : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Icc 1 N, (1 - k / ((N : ℝ) + 1)) * Real.cos (2 * π * k * x)

/-- The derivative `𝓕_N'(x) = -4π ∑_{k=1}^{N} (1 - k/(N+1)) k sin(2πkx)`. -/
noncomputable def fejerRealDeriv (N : ℕ) (x : ℝ) : ℝ :=
  -(4 * π) * ∑ k ∈ Icc 1 N, (1 - k / ((N : ℝ) + 1)) * k * Real.sin (2 * π * k * x)

/-- The derivative of Vaaler's polynomial. -/
theorem hasDerivAt_vaalerPoly (N : ℕ) (x : ℝ) :
    HasDerivAt (vaalerPoly N) (vaalerPolyDeriv N x) x := by
  have h : ∀ k ∈ Icc 1 N, HasDerivAt
      (fun y => vaalerWeight N k / k * Real.sin (2 * π * k * y))
      (vaalerWeight N k / k * (Real.cos (2 * π * k * x) * (2 * π * k))) x := by
    intro k _
    exact ((((hasDerivAt_id x).const_mul (2 * π * k)).sin).const_mul _).congr_deriv (by simp)
  have := (HasDerivAt.fun_sum h).const_mul (-(1 / π))
  unfold vaalerPoly vaalerPolyDeriv
  convert this using 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℝ) ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    positivity
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- The derivative of the Fejér kernel. -/
theorem hasDerivAt_fejerReal (N : ℕ) (x : ℝ) :
    HasDerivAt (fejerReal N) (fejerRealDeriv N x) x := by
  have h : ∀ k ∈ Icc 1 N, HasDerivAt
      (fun y => (1 - k / ((N : ℝ) + 1)) * Real.cos (2 * π * k * y))
      ((1 - k / ((N : ℝ) + 1)) * (-Real.sin (2 * π * k * x) * (2 * π * k))) x := by
    intro k _
    exact ((((hasDerivAt_id x).const_mul (2 * π * k)).cos).const_mul _).congr_deriv (by simp)
  have := ((HasDerivAt.fun_sum h).const_mul 2).const_add 1
  unfold fejerReal fejerRealDeriv
  convert this using 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- `P(0) = 0`. -/
theorem vaalerPoly_zero (N : ℕ) : vaalerPoly N 0 = 0 := by
  simp [vaalerPoly]

/-- `𝓕_N(0) = N + 1`. -/
theorem fejerReal_zero (N : ℕ) : fejerReal N 0 = (N : ℝ) + 1 := by
  unfold fejerReal
  simp only [mul_zero, Real.cos_zero, mul_one]
  have h2 := two_mul_sum_Icc_eq N (fun t => 1 - t / ((N : ℝ) + 1))
  rw [h2]
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  have : ∀ k ∈ Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) +
      (1 - ((N : ℝ) + 1 - k) / ((N : ℝ) + 1)) = 1 := by
    intro k _; field_simp; ring
  rw [Finset.sum_congr rfl this]
  simp
  ring

/-- `P'(0) = -N`. -/
theorem vaalerPolyDeriv_zero (N : ℕ) : vaalerPolyDeriv N 0 = -N := by
  unfold vaalerPolyDeriv
  simp only [mul_zero, Real.cos_zero, mul_one]
  have h2 := two_mul_sum_Icc_eq N (fun t => vaalerWeight N t)
  rw [Finset.sum_congr rfl (fun (k : ℕ) _ => vaalerWeight_add_reflect N (k : ℝ))] at h2
  simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one] at h2
  linarith

/-- `𝓕_N'(0) = 0`. -/
theorem fejerRealDeriv_zero (N : ℕ) : fejerRealDeriv N 0 = 0 := by
  simp [fejerRealDeriv]

/-- `P(j/M) = j/M - 1/2` for `1 ≤ j ≤ N`, `M = N + 1` (step 5 of the proof outline in `Fourier/Vaaler.lean`). -/
theorem vaalerPoly_grid {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    vaalerPoly N (j / ((N : ℝ) + 1)) = j / ((N : ℝ) + 1) - 1 / 2 := by
  have hM : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 := two_mul_sum_Icc_eq N
    (fun t => vaalerWeight N t / t * Real.sin (2 * π * t * (j / ((N : ℝ) + 1))))
  have hterm : ∀ k ∈ Icc 1 N,
      vaalerWeight N k / k * Real.sin (2 * π * k * (j / ((N : ℝ) + 1))) +
        vaalerWeight N ((N : ℝ) + 1 - k) / ((N : ℝ) + 1 - k) *
          Real.sin (2 * π * ((N : ℝ) + 1 - k) * (j / ((N : ℝ) + 1))) =
      π / ((N : ℝ) + 1) * (Real.cot (π * k / ((N : ℝ) + 1)) *
        Real.sin (2 * π * k * (j / ((N : ℝ) + 1)))) := by
    intro k hk
    have hk := Finset.mem_Icc.mp hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hkM : (k : ℝ) ≠ (N : ℝ) + 1 := by
      have : (k : ℝ) ≤ N := by exact_mod_cast hk.2
      intro h; linarith
    rw [sin_grid_reflect]
    have := vaalerWeight_div_sub_reflect N hk0 hkM
    calc _ = (vaalerWeight N k / k - vaalerWeight N ((N : ℝ) + 1 - k) / ((N : ℝ) + 1 - k)) *
          Real.sin (2 * π * k * (j / ((N : ℝ) + 1))) := by ring
      _ = _ := by rw [this]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_cot_mul_sin_grid hj1 hjN] at h2
  unfold vaalerPoly
  set S := ∑ k ∈ Icc 1 N, vaalerWeight N k / k * Real.sin (2 * π * k * (j / ((N : ℝ) + 1)))
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hS : S = π / ((N : ℝ) + 1) * ((N : ℝ) + 1 - 2 * j) / 2 := by linarith
  rw [hS]
  field_simp
  ring

/-- `P'(j/M) = 1` for `1 ≤ j ≤ N`, `M = N + 1` (step 5 of the proof outline in `Fourier/Vaaler.lean`). -/
theorem vaalerPolyDeriv_grid {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    vaalerPolyDeriv N (j / ((N : ℝ) + 1)) = 1 := by
  have h2 := two_mul_sum_Icc_eq N
    (fun t => vaalerWeight N t * Real.cos (2 * π * t * (j / ((N : ℝ) + 1))))
  have hterm : ∀ k ∈ Icc 1 N,
      vaalerWeight N k * Real.cos (2 * π * k * (j / ((N : ℝ) + 1))) +
        vaalerWeight N ((N : ℝ) + 1 - k) *
          Real.cos (2 * π * ((N : ℝ) + 1 - k) * (j / ((N : ℝ) + 1))) =
      Real.cos (2 * π * k * (j / ((N : ℝ) + 1))) := by
    intro k _
    rw [cos_grid_reflect, ← add_mul, vaalerWeight_add_reflect, one_mul]
  rw [Finset.sum_congr rfl hterm, sum_cos_grid hj1 hjN] at h2
  unfold vaalerPolyDeriv
  linarith

/-- `𝓕_N(j/M) = 0` for `1 ≤ j ≤ N`, `M = N + 1` (step 5 of the proof outline in `Fourier/Vaaler.lean`). -/
theorem fejerReal_grid {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    fejerReal N (j / ((N : ℝ) + 1)) = 0 := by
  have h2 := two_mul_sum_Icc_eq N
    (fun t => (1 - t / ((N : ℝ) + 1)) * Real.cos (2 * π * t * (j / ((N : ℝ) + 1))))
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ k ∈ Icc 1 N,
      (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos (2 * π * k * (j / ((N : ℝ) + 1))) +
        (1 - ((N : ℝ) + 1 - k) / ((N : ℝ) + 1)) *
          Real.cos (2 * π * ((N : ℝ) + 1 - k) * (j / ((N : ℝ) + 1))) =
      Real.cos (2 * π * k * (j / ((N : ℝ) + 1))) := by
    intro k _
    rw [cos_grid_reflect, ← add_mul]
    have : (1 - (k : ℝ) / ((N : ℝ) + 1)) + (1 - ((N : ℝ) + 1 - k) / ((N : ℝ) + 1)) = 1 := by
      field_simp; ring
    rw [this, one_mul]
  rw [Finset.sum_congr rfl hterm, sum_cos_grid hj1 hjN] at h2
  unfold fejerReal
  linarith

/-- `𝓕_N'(j/M) = 0` for `1 ≤ j ≤ N`, `M = N + 1` (step 5 of the proof outline in `Fourier/Vaaler.lean`). -/
theorem fejerRealDeriv_grid (N j : ℕ) :
    fejerRealDeriv N (j / ((N : ℝ) + 1)) = 0 := by
  have h2 := two_mul_sum_Icc_eq N
    (fun t => (1 - t / ((N : ℝ) + 1)) * t * Real.sin (2 * π * t * (j / ((N : ℝ) + 1))))
  have hM : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hterm : ∀ k ∈ Icc 1 N,
      (1 - (k : ℝ) / ((N : ℝ) + 1)) * k * Real.sin (2 * π * k * (j / ((N : ℝ) + 1))) +
        (1 - ((N : ℝ) + 1 - k) / ((N : ℝ) + 1)) * ((N : ℝ) + 1 - k) *
          Real.sin (2 * π * ((N : ℝ) + 1 - k) * (j / ((N : ℝ) + 1))) = 0 := by
    intro k _
    rw [sin_grid_reflect]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero] at h2
  unfold fejerRealDeriv
  have : ∑ k ∈ Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) * k *
      Real.sin (2 * π * k * (j / ((N : ℝ) + 1))) = 0 := by linarith
  rw [this, mul_zero]

/-- `P(1 - x) = -P(x)`. -/
theorem vaalerPoly_one_sub (N : ℕ) (x : ℝ) : vaalerPoly N (1 - x) = -vaalerPoly N x := by
  unfold vaalerPoly
  have h : ∀ k ∈ Icc 1 N, vaalerWeight N k / k * Real.sin (2 * π * k * (1 - x)) =
      -(vaalerWeight N k / k * Real.sin (2 * π * k * x)) := by
    intro k _
    rw [show 2 * π * k * (1 - x) = (k : ℕ) * (2 * π) - 2 * π * k * x by ring,
      Real.sin_nat_mul_two_pi_sub]
    ring
  rw [Finset.sum_congr rfl h, Finset.sum_neg_distrib]
  ring

/-- `𝓕_N(1 - x) = 𝓕_N(x)`. -/
theorem fejerReal_one_sub (N : ℕ) (x : ℝ) : fejerReal N (1 - x) = fejerReal N x := by
  unfold fejerReal
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show 2 * π * k * (1 - x) = (k : ℕ) * (2 * π) - 2 * π * k * x by ring,
    Real.cos_nat_mul_two_pi_sub]

end DembowskiOstrom
