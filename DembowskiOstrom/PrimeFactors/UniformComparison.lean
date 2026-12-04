module

public import DembowskiOstrom.PrimeFactors.DigitsSetup
public import DembowskiOstrom.PrimeFactors.Arc
public import DembowskiOstrom.Fourier.TrigPoly

@[expose] public section

/-!
# Comparison with the uniform distribution; the mean height of `Y`

Write-up: `primefactors.tex`, Section "Random elements with small Fourier coefficients"
(`sec:equidistribution`): `eq:gridmean`, `lem:uniformcomparison`, and `prop:digits`(a) with
its proof (split into the bound for a single coordinate and the average over the
coordinates, `eq:htx`).

The mean value of a function `F` over `ℤ/Nℤ` is written `N⁻¹ ∑_{z} F(z)`, with
`N = ((p ^ n - 1 : ℕ) : ℂ)`; sums over `ℤ/Nℤ` need `[NeZero (p ^ n - 1)]`.
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-- `0/N = 0` in `ℝ/ℤ`. -/
theorem divN_zero : divN p n 0 = 0 := by
  simp [divN]

/-- `Re 𝔼 f = 𝔼 Re f`. -/
theorem FinDist.re_expect {α : Type*} (X : FinDist α) (f : α → ℂ) :
    (X.expect f).re = X.expect (fun a => (f a).re) := by
  simp only [FinDist.expect, Complex.re_sum, Complex.smul_re]

/-- The mean over the grid as a grid coefficient: `N⁻¹ ∑_z P(x(z)) = ∑_{W(p) = 0} P̂(W)`
(`lem:trig`(a) with `f = 0`). -/
theorem mean_eval_toConfig_eq [NeZero n] [NeZero (p ^ n - 1)] (hp : 2 ≤ p) (P : TrigPoly n) :
    ((p ^ n - 1 : ℕ) : ℂ)⁻¹ * ∑ z : ZMod (p ^ n - 1), P.eval (toConfig p n z) =
      gridCoeff p n 0 P := by
  have h := sum_circleExp_mul_eval_toConfig hp 0 P
  simp only [zero_mul, divN_zero, circleExp_zero, one_mul] at h
  exact h

/-- **Mean value of a one-variable trigonometric polynomial on the grid** (write-up:
`eq:gridmean`).  If `r < N`, then for every `V` of degree at most `r` and every
`g ∈ ℤ/nℤ`: `N⁻¹ ∑_{z ∈ ℤ/Nℤ} V(x(z)_g) = V̂(0)`.  (By `lem:trig`(a) the left side is
`c_0(V^{(g)})`; `l p^g = 0` in `ℤ/Nℤ` with `|l| ≤ r < N` forces `l = 0`.) -/
theorem mean_oneVarEval_toConfig [NeZero n] [NeZero (p ^ n - 1)] (hp : 2 ≤ p) {r : ℕ}
    (hr : r < p ^ n - 1) (V : ℤ → ℂ) (g : ZMod n) :
    ((p ^ n - 1 : ℕ) : ℂ)⁻¹ * ∑ z : ZMod (p ^ n - 1), oneVarEval r V (toConfig p n z g) =
      V 0 := by
  have h := mean_eval_toConfig_eq hp (ofOneVar r V g)
  simp only [(ofOneVar_spec r V g).1] at h
  rw [h, ofOneVar, gridCoeff_finset_sum]
  simp only [gridCoeff_single, neg_zero, evalAtP_monomial]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l hl hl0
    rw [ite_eq_right_iff]
    intro h0
    exfalso
    have hu := isUnit_pow_zmod (n := n) (by omega : 1 ≤ p) g.val
    have h1 : ((l : ℤ) : ZMod (p ^ n - 1)) = 0 := (hu.mul_left_eq_zero).mp h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    have h2 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h1 (by
      rw [Finset.mem_Icc] at hl
      rw [Int.natAbs_natCast]
      omega)
    exact hl0 h2
  · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0

/-- The terms of `V^{(g)}` are the monomials `h X^g`, `|h| ≤ r`. -/
theorem mem_support_ofOneVar {r : ℕ} {V : ℤ → ℂ} {g : ZMod n} {W : CyclicPoly n}
    (hW : W ∈ (ofOneVar r V g).coeff.support) :
    ∃ h ∈ Finset.Icc (-(r : ℤ)) r, W = monomial g h := by
  classical
  unfold ofOneVar at hW
  rw [AddMonoidAlgebra.coeff_sum] at hW
  obtain ⟨h, hh, hW'⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hW)
  rw [AddMonoidAlgebra.coeff_single] at hW'
  exact ⟨h, hh, Finset.mem_singleton.mp (Finsupp.support_single_subset hW')⟩

namespace DigitsSetup

variable {α : Type*} (S : DigitsSetup p n α)

/-- **Comparison with the uniform distribution** (write-up:
`lem:uniformcomparison`).  Let `P` be a trigonometric polynomial on `𝕋_n` such that every
`W ∈ ℛ_n` with `P̂(W) ≠ 0` belongs to `ℛ_n(k, r)`.  Then
`|𝔼 P(x(Y)) - N⁻¹ ∑_{z ∈ ℤ/Nℤ} P(x(z))| ≤ κ ‖P‖₁`. -/
theorem norm_expect_eval_sub_mean_le [NeZero n] [NeZero (p ^ n - 1)] (P : TrigPoly n)
    (hP : ∀ W ∈ P.coeff.support, W ∈ classR n S.k S.r) :
    ‖S.Xi.expect (fun X => P.eval (toConfig p n (S.Y X))) -
        ((p ^ n - 1 : ℕ) : ℂ)⁻¹ * ∑ z : ZMod (p ^ n - 1), P.eval (toConfig p n z)‖ ≤
      S.κ * P.norm1 := by
  have hp : 2 ≤ p := by have := S.eleven_le; omega
  have hE : S.Xi.expect (fun X => P.eval (toConfig p n (S.Y X))) =
      ∑ W ∈ P.coeff.support, P.coeff W *
        S.Xi.expect (fun X => circleExp (divN p n (evalAtP p n W * S.Y X))) := by
    have : ∀ X, P.eval (toConfig p n (S.Y X)) = ∑ W ∈ P.coeff.support, P.coeff W *
        circleExp (divN p n (evalAtP p n W * S.Y X)) := fun X => by
      unfold TrigPoly.eval Finsupp.sum
      exact Finset.sum_congr rfl fun W _ => by beta_reduce; rw [circleExp_dotT_toConfig hp]
    simp_rw [this]
    rw [FinDist.expect_finsetSum]
    exact Finset.sum_congr rfl fun W _ => FinDist.expect_mul_left_complex _ _ _
  rw [hE, mean_eval_toConfig_eq hp, gridCoeff_eq_sum, neg_zero, ← Finset.sum_sub_distrib]
  have hterm : ∀ W ∈ P.coeff.support,
      ‖P.coeff W * S.Xi.expect (fun X => circleExp (divN p n (evalAtP p n W * S.Y X))) -
        (if evalAtP p n W = 0 then P.coeff W else 0)‖ ≤ ‖P.coeff W‖ * S.κ := by
    intro W hW
    by_cases h0 : evalAtP p n W = 0
    · simp only [h0, zero_mul, divN_zero, circleExp_zero, FinDist.expect_one_complex,
        ↓reduceIte, mul_one, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) S.κ_nonneg
    · simp only [h0, ↓reduceIte, sub_zero, norm_mul]
      exact mul_le_mul_of_nonneg_left (S.norm_expect_le W ⟨hP W hW, h0⟩) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  unfold TrigPoly.norm1 Finsupp.sum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun W _ => by ring

/-- **The mean of one coordinate** (write-up: proof of `prop:digits`(a)).  For every
`g ∈ ℤ/nℤ`: `𝔼 {x(Y)_g} ≥ 1/2 - 1/(r+1) - (4 + ln r) κ`.  (Apply
`lem:uniformcomparison` to `U^{(g)}` for a majorant `U` of `lem:majorant`, together with
`eq:gridmean`, `lem:majorant`(b) and the bound `‖U‖₁ ≤ 4 + ln r` of `lem:arc`.) -/
theorem expect_frac_toConfig_ge [NeZero n] [NeZero (p ^ n - 1)] (g : ZMod n) :
    1 / 2 - 1 / ((S.r : ℝ) + 1) - (4 + Real.log S.r) * S.κ ≤
      S.Xi.expect (fun X => frac (toConfig p n (S.Y X) g)) := by
  have hp : 2 ≤ p := by have := S.eleven_le; omega
  obtain ⟨U, hU⟩ := exists_isFracMajorant S.r S.one_le_r
  set P := ofOneVar S.r U g with hPdef
  have hev : ∀ u, P.eval u = oneVarEval S.r U (u g) := (ofOneVar_spec S.r U g).1
  -- the terms of `P` lie in `ℛ_n(k, r)`
  have hPsupp : ∀ W ∈ P.coeff.support, W ∈ classR n S.k S.r := by
    intro W hW
    obtain ⟨h, hh, rfl⟩ := mem_support_ofOneVar hW
    refine ⟨(numTerms_monomial_le g h).trans S.one_le_k, fun a => ?_⟩
    unfold monomial
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    rw [Finset.mem_Icc] at hh
    split_ifs
    · rw [abs_le]; constructor <;> omega
    · simp
  have hcmp := S.norm_expect_eval_sub_mean_le P hPsupp
  have hmean : ((p ^ n - 1 : ℕ) : ℂ)⁻¹ * ∑ z : ZMod (p ^ n - 1), P.eval (toConfig p n z) = U 0 := by
    simp only [hev]
    exact mean_oneVarEval_toConfig hp S.r_lt U g
  rw [hmean] at hcmp
  have hnorm : P.norm1 ≤ 4 + Real.log S.r :=
    (ofOneVar_spec S.r U g).2.2.trans (oneVarNorm_le_of_isFracMajorant S.one_le_r hU)
  set E := S.Xi.expect (fun X => P.eval (toConfig p n (S.Y X))) with hE
  have hre : E.re ≤ (U 0).re + (4 + Real.log S.r) * S.κ := by
    have h1 := Complex.re_le_norm (E - U 0)
    rw [Complex.sub_re] at h1
    have h2 : S.κ * P.norm1 ≤ S.κ * (4 + Real.log S.r) :=
      mul_le_mul_of_nonneg_left hnorm S.κ_nonneg
    linarith
  have hU0 : (U 0).re ≤ 1 / 2 + 1 / ((S.r : ℝ) + 1) := by
    have h1 := Complex.re_le_norm (U 0 - 1 / 2)
    have h2 := hU.coeff_zero
    have h3 : (U 0 - 1 / 2).re = (U 0).re - 1 / 2 := by simp
    linarith
  have hpt : ∀ X ∈ S.Xi.supp, 1 + (-1) * (P.eval (toConfig p n (S.Y X))).re ≤
      frac (toConfig p n (S.Y X) g) := by
    intro X _
    rw [hev]
    have := hU.le_eval (toConfig p n (S.Y X) g)
    linarith
  have hmono := FinDist.expect_mono S.Xi hpt
  rw [FinDist.expect_add, FinDist.expect_const, FinDist.expect_const_mul,
    ← FinDist.re_expect, ← hE] at hmono
  linarith

/-- **The mean height of `Y`** (write-up: `prop:digits`(a)):
`𝔼 ht(Y) ≥ 1/2 - 1/(r+1) - M κ`. -/
theorem expect_height_ge [NeZero n] [NeZero (p ^ n - 1)] :
    1 / 2 - 1 / ((S.r : ℝ) + 1) - S.M * S.κ ≤
      S.Xi.expect (fun X => height p n (S.Y X)) := by
  have hp : 2 ≤ p := by have := S.eleven_le; omega
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hht : ∀ X, height p n (S.Y X) =
      (n : ℝ)⁻¹ * ∑ g : ZMod n, frac (toConfig p n (S.Y X) g) := fun X => by
    rw [height_eq_average_frac hp, div_eq_inv_mul]
  simp_rw [hht]
  rw [FinDist.expect_const_mul, FinDist.expect_sum]
  have hM : (4 + Real.log S.r) * S.κ ≤ S.M * S.κ := by
    have h1 : (1 : ℝ) ≤ S.r := by exact_mod_cast S.one_le_r
    have := Real.log_nonneg h1
    exact mul_le_mul_of_nonneg_right (by unfold M; linarith) S.κ_nonneg
  have hsum : ∑ g : ZMod n, (1 / 2 - 1 / ((S.r : ℝ) + 1) - (4 + Real.log S.r) * S.κ) ≤
      ∑ g : ZMod n, S.Xi.expect (fun X => frac (toConfig p n (S.Y X) g)) :=
    Finset.sum_le_sum fun g _ => S.expect_frac_toConfig_ge g
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
  rw [le_inv_mul_iff₀ hn]
  nlinarith

end DigitsSetup

end DembowskiOstrom
