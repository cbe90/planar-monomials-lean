module

public import DembowskiOstrom.Fourier.TrigPoly
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The standing data of the proof of the Fourier inequality; the multiplier

Write-up: `fourier.tex`, Section "The multiplier and the weights", first part
(standing assumptions, `eq:Rsmall`, `eq:kE`, the numbers `s_h(g)`, `S_h`, and
`lem:multiplier`).

From `sec:weights` to the end of the chapter, the hypotheses of `thm:fourier` are
assumed with `E ≥ 2` in place of `E ≥ E₀`.  They are bundled in `FourierSetup p n`; the
notation of the write-up is provided by the definitions in the namespace
`FourierSetup`: `y = dA(p)`, `E = E_T(y)`, `R = ⌈E⌉`, `θ = E⁻¹`, `ρ = E^{-4/3}`,
`t_g = ‖x(y)_g‖`, the marked set and its cardinality `k`, `γ`, `Y₀ = dΞ(p)`,
`𝓛 = ln(2E)`, `s_h(g)` and `S_h` (which depend on the multiplier `ν`).
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- **Standing hypotheses of `sec:weights`–`sec:fourierproof`** (write-up: hypotheses of
`thm:fourier`, with `E ≥ 2` instead of `E ≥ E₀`). -/
structure FourierSetup (p n : ℕ) [NeZero n] where
  /-- The exponent `d`. -/
  d : ZMod (p ^ n - 1)
  /-- The scale `T ≥ p`. -/
  T : ℝ
  /-- The element `A ∈ ℛ_n`. -/
  A : CyclicPoly n
  /-- The bound `s` on the number of blocks. -/
  s : ℕ
  /-- The bound `D` on the total number of digits of the blocks. -/
  D : ℕ
  /-- The random element `Ξ` of a finite subset of `ℛ_n^+`. -/
  Xi : FinDist (CyclicPoly n)
  prime : p.Prime
  eleven_le : 11 ≤ p
  satisfiesA3 : SatisfiesA3 p n d
  le_T : (p : ℝ) ≤ T
  two_le_energy : 2 ≤ energy p n T (d * evalAtP p n A)
  blocks : ∀ ν : ℕ, 1 ≤ ν → ν ≤ ⌈4 * T⌉₊ →
    HasBlockDecomposition p n s D ((ν : ZMod (p ^ n - 1)) * evalAtP p n A)
  nonneg : ∀ X ∈ Xi.supp, X.IsNonneg
  /-- The hypothesis `eq:smallcoeff`. -/
  smallCoeff : ∀ A' ∈ classA n (⌈energy p n T (d * evalAtP p n A)⌉₊ : ℝ),
    evalAtP p n A' ≠ 0 →
    ‖Xi.expect (fun X => circleExp (divN p n (evalAtP p n A' * (d * evalAtP p n X))))‖ ≤
      (energy p n T (d * evalAtP p n A) ^ 4)⁻¹

/-- `cos(2πu) = Re e(u)` at `u = t mod 1`. -/
theorem cosT_coe (t : ℝ) : cosT (t : UnitAddCircle) = Real.cos (2 * Real.pi * t) := by
  rw [cosT, circleExp_coe, show (2 : ℂ) * Real.pi * Complex.I * t = ((2 * Real.pi * t : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

/-- `|cos(2πu)| ≤ 1`. -/
theorem abs_cosT_le_one (u : UnitAddCircle) : |cosT u| ≤ 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective u
  exact (cosT_coe t).symm ▸ Real.abs_cos_le_one _

/-- `1 - cos(2πu) ≤ 2π² ‖u‖²` (write-up: proof of `lem:multiplier`(b)). -/
theorem one_sub_cosT_le (u : UnitAddCircle) : 1 - cosT u ≤ 2 * Real.pi ^ 2 * ‖u‖ ^ 2 := by
  obtain ⟨x, rfl, hx⟩ := exists_coe_eq_and_abs_eq_norm u
  rw [cosT_coe, ← hx, sq_abs]
  have := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * x)
  nlinarith

/-- `2|x| ≤ |sin(πx)|` for `|x| ≤ 1/2` (Jordan's inequality). -/
theorem two_mul_abs_le_abs_sin_pi_mul {x : ℝ} (hx : |x| ≤ 1 / 2) :
    2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  have hπ := Real.pi_pos
  have h1 := Real.mul_le_sin (x := Real.pi * |x|) (by positivity) (by nlinarith [abs_nonneg x])
  have h2 : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * |x|) := by
    have h3 : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * |x|)| := by
      rcases abs_choice x with h | h <;> rw [h]
      rw [show Real.pi * -x = -(Real.pi * x) by ring, Real.sin_neg, abs_neg]
    rw [h3, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by nlinarith [abs_nonneg x]))]
  have h4 : 2 / Real.pi * (Real.pi * |x|) = 2 * |x| := by field_simp
  linarith

/-- `|e(u) - 1| ≥ 4‖u‖`, from `|sin(πx)| ≥ 2|x|` for `|x| ≤ 1/2`. -/
theorem four_mul_norm_le_norm_circleExp_sub_one (u : UnitAddCircle) :
    4 * ‖u‖ ≤ ‖circleExp u - 1‖ := by
  obtain ⟨x, rfl, hx⟩ := exists_coe_eq_and_abs_eq_norm u
  have hx2 : |x| ≤ 1 / 2 := by
    rw [hx]
    have := AddCircle.norm_le_half_period (p := (1 : ℝ)) (x := (x : UnitAddCircle)) one_ne_zero
    simpa using this
  rw [circleExp_coe, show (2 : ℂ) * Real.pi * Complex.I * x = Complex.I * ((2 * Real.pi * x : ℝ) :
    ℂ) by push_cast; ring, Complex.norm_exp_I_mul_ofReal_sub_one, ← hx]
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring]
  have key := two_mul_abs_le_abs_sin_pi_mul hx2
  linarith

/-- **The Dirichlet sum** (write-up: proof of `lem:multiplier`(a)):
`|∑_{j<M} e(jξ)| ≤ 1/(2‖ξ‖)` for `ξ ≠ 0`. -/
theorem norm_sum_circleExp_pow_le {ξ : UnitAddCircle} (hξ : ξ ≠ 0) (M : ℕ) :
    ‖∑ j ∈ Finset.range M, circleExp ξ ^ j‖ ≤ 1 / (2 * ‖ξ‖) := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have h4 := four_mul_norm_le_norm_circleExp_sub_one ξ
  have hz : 0 < ‖circleExp ξ - 1‖ := by linarith
  have hg := geom_sum_mul (circleExp ξ) M
  have hnum : ‖circleExp ξ ^ M - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_circleExp, one_pow, norm_one]
    norm_num
  have : ‖∑ j ∈ Finset.range M, circleExp ξ ^ j‖ * ‖circleExp ξ - 1‖ ≤ 2 := by
    rw [← norm_mul, hg]
    exact hnum
  rw [le_div_iff₀ (by positivity)]
  have hS := norm_nonneg (∑ j ∈ Finset.range M, circleExp ξ ^ j)
  nlinarith

namespace FourierSetup

variable [NeZero n] (S : FourierSetup p n)

/-- `y = d A(p)`. -/
noncomputable def y : ZMod (p ^ n - 1) := S.d * evalAtP p n S.A

/-- `E = E_T(y)`. -/
noncomputable def E : ℝ := energy p n S.T S.y

/-- `R = ⌈E⌉`. -/
noncomputable def R : ℕ := ⌈S.E⌉₊

/-- `θ = E⁻¹`. -/
noncomputable def theta : ℝ := S.E⁻¹

/-- `ρ = E^{-4/3}`. -/
noncomputable def rho : ℝ := S.E ^ (-(4 : ℝ) / 3)

/-- `𝓛 = ln(2E)`. -/
noncomputable def logE : ℝ := Real.log (2 * S.E)

/-- `t_g = ‖x(y)_g‖`. -/
noncomputable def t (g : ZMod n) : ℝ := ‖toConfig p n S.y g‖

/-- The set of places marked with respect to `y` and `T`. -/
noncomputable def marked : Finset (ZMod n) := markedSet p n S.T S.y

/-- `k`, the number of marked places. -/
noncomputable def k : ℕ := S.marked.card

/-- `γ = 𝔼‖Ξ‖₁ / (n(p-1))`. -/
noncomputable def gamma : ℝ :=
  S.Xi.expect (fun X => (l1Norm X : ℝ)) / ((n : ℝ) * ((p : ℝ) - 1))

/-- `Y₀ = d Ξ(p)`, as a function of the value `X` of `Ξ`. -/
noncomputable def Y₀ (X : CyclicPoly n) : ZMod (p ^ n - 1) := S.d * evalAtP p n X

/-- `s_h(g) = 1 - cos(2π h ν x(y)_g) ∈ [0, 2]` (write-up: `sec:weights`). -/
noncomputable def sh (ν : ℕ) (h : ℤ) (g : ZMod n) : ℝ :=
  1 - cosT ((h * ν : ℤ) • toConfig p n S.y g)

/-- `S_h = ∑_g s_h(g)`. -/
noncomputable def Sh (ν : ℕ) (h : ℤ) : ℝ := ∑ g, S.sh ν h g

/-- `0 ≤ s_h(g) ≤ 2`. -/
theorem sh_mem_Icc (ν : ℕ) (h : ℤ) (g : ZMod n) : 0 ≤ S.sh ν h g ∧ S.sh ν h g ≤ 2 := by
  have := abs_cosT_le_one ((h * ν : ℤ) • toConfig p n S.y g)
  rw [abs_le] at this
  unfold sh
  constructor <;> linarith

/-- `E ≥ 2`, restated. -/
theorem two_le_E : 2 ≤ S.E := S.two_le_energy

/-- `R ≤ n < N/2` and `R ≤ 2E` (write-up: `eq:Rsmall`). -/
theorem R_bounds : S.R ≤ n ∧ 2 * S.R < p ^ n - 1 ∧ (S.R : ℝ) ≤ 2 * S.E := by
  have hE := S.two_le_E
  have hEn : S.E ≤ n := energy_le p n S.T S.y
  have hRn : S.R ≤ n := Nat.ceil_le.mpr hEn
  have hp := S.eleven_le
  have hn := NeZero.pos n
  refine ⟨hRn, ?_, ?_⟩
  · have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    have h3 : 4 ^ n ≤ p ^ n := Nat.pow_le_pow_left (by omega) n
    have h4 : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    have h5 : 2 * (n + 1) ≤ 2 ^ n * 2 ^ n := by nlinarith
    omega
  · have := Nat.ceil_lt_add_one (show 0 ≤ S.E by linarith)
    unfold R
    linarith

/-- `E/2 ≤ k ≤ 4E` (write-up: `eq:kE`, from `lem:ET`(a)). -/
theorem k_bounds : S.E / 2 ≤ (S.k : ℝ) ∧ (S.k : ℝ) ≤ 4 * S.E := by
  have hp : 2 ≤ p := by have := S.eleven_le; omega
  have h1 := card_markedSet_div_four_le_energy hp S.le_T S.y
  have h2 := energy_le_two_mul_card_markedSet hp S.le_T S.y
  unfold k marked E
  constructor <;> linarith

/-- `s_1(g)` in terms of `e(ν x(y)_g)`: `s_1(g) = 1 - Re e(x(y)_g)^ν`. -/
theorem sh_one_eq (ν : ℕ) (g : ZMod n) :
    S.sh ν 1 g = 1 - (circleExp (toConfig p n S.y g) ^ ν).re := by
  unfold sh cosT
  rw [one_mul, circleExp_zsmul, zpow_natCast]

/-- **Choice of the multiplier** (write-up: `lem:multiplier`(a)).  There is an integer
`1 ≤ ν ≤ ⌈4T⌉` with `∑_{g marked} s_1(g)² ≥ (9/16) k`. -/
theorem exists_multiplier :
    ∃ ν : ℕ, 1 ≤ ν ∧ ν ≤ ⌈4 * S.T⌉₊ ∧
      9 / 16 * (S.k : ℝ) ≤ ∑ g ∈ S.marked, S.sh ν 1 g ^ 2 := by
  set M := ⌈4 * S.T⌉₊ with hM
  have hp0 : (0 : ℝ) < p := by have := S.eleven_le; exact_mod_cast (show 0 < p by omega)
  have hT0 : 0 < S.T := lt_of_lt_of_le hp0 S.le_T
  have hM4 : 4 * S.T ≤ M := Nat.le_ceil _
  have hM0 : (0 : ℝ) < M := by linarith
  -- for a marked place, the mean of `1 - cos(2πνξ)` over `1 ≤ ν ≤ M` is at least `3/4`
  have hmean : ∀ g ∈ S.marked, 9 / 16 * (M : ℝ) ≤
      ∑ j ∈ Finset.range M, S.sh (j + 1) 1 g ^ 2 := by
    intro g hg
    set ξ := toConfig p n S.y g
    have hg' : 1 / (2 * S.T) < ‖ξ‖ := by
      have := hg
      simp only [marked, mem_markedSet_iff] at this
      exact this
    have hξ0 : ξ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hg'
      have : 0 < 1 / (2 * S.T) := by positivity
      linarith
    set z := circleExp ξ
    have hsum : ‖∑ j ∈ Finset.range M, z ^ (j + 1)‖ ≤ M / 4 := by
      have h1 : ∑ j ∈ Finset.range M, z ^ (j + 1) = z * ∑ j ∈ Finset.range M, z ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h1, norm_mul, norm_circleExp, one_mul]
      refine (norm_sum_circleExp_pow_le hξ0 M).trans ?_
      have h2 : 1 / (2 * ‖ξ‖) ≤ S.T := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ (by positivity)] at hg'
        linarith
      linarith
    have hre : (M : ℝ) * (3 / 4) ≤ ∑ j ∈ Finset.range M, S.sh (j + 1) 1 g := by
      simp_rw [sh_one_eq]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have h3 : ∑ j ∈ Finset.range M, (z ^ (j + 1)).re ≤ M / 4 := by
        rw [← Complex.re_sum]
        exact (Complex.re_le_norm _).trans hsum
      linarith
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (fun j => S.sh (j + 1) 1 g)
      (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hcs
    have h0 : 0 ≤ (M : ℝ) * (3 / 4) := by positivity
    have hsq : ((M : ℝ) * (3 / 4)) ^ 2 ≤ (∑ j ∈ Finset.range M, S.sh (j + 1) 1 g) ^ 2 :=
      pow_le_pow_left₀ h0 hre 2
    nlinarith
  -- pigeonhole over `ν`
  have htot : ∑ _j ∈ Finset.range M, 9 / 16 * (S.k : ℝ) ≤
      ∑ j ∈ Finset.range M, ∑ g ∈ S.marked, S.sh (j + 1) 1 g ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (M : ℝ) * (9 / 16 * (S.k : ℝ)) = ∑ _g ∈ S.marked, 9 / 16 * (M : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; unfold k; ring
      _ ≤ _ := Finset.sum_le_sum hmean
  have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (by exact_mod_cast hM0)⟩
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le hne htot
  exact ⟨j + 1, by omega, by have := Finset.mem_range.mp hj; omega, hle⟩

/-- The constant `C₃ = 40π²` of `lem:multiplier`(b). -/
noncomputable def _root_.DembowskiOstrom.fourierC₃ : ℝ := 40 * Real.pi ^ 2

/-- **Bound for `S_h`** (write-up: `lem:multiplier`(b)).  For `1 ≤ ν ≤ ⌈4T⌉` and
`1 ≤ |h| ≤ R`: `S_h ≤ C₃ E ln(2E)`. -/
theorem Sh_le (ν : ℕ) (_hν : 1 ≤ ν) (hνT : ν ≤ ⌈4 * S.T⌉₊) (h : ℤ) (h0 : h ≠ 0)
    (hR : |h| ≤ S.R) : S.Sh ν h ≤ fourierC₃ * S.E * S.logE := by
  have hp11 := S.eleven_le
  have hp : 2 ≤ p := by omega
  have hp0 : (11 : ℝ) ≤ p := by exact_mod_cast hp11
  have hT := S.le_T
  have hT1 : 1 ≤ S.T := by linarith
  have hE := S.two_le_E
  have hhabs : (1 : ℝ) ≤ |(h : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  set T' := 5 * |(h : ℝ)| * S.T with hT'
  have hTT' : S.T ≤ T' := by nlinarith
  -- pointwise bound
  have hpt : ∀ g, S.sh ν h g ≤ 2 * Real.pi ^ 2 * min 1 (T' ^ 2 * ‖toConfig p n S.y g‖ ^ 2) := by
    intro g
    have h1 := one_sub_cosT_le ((h * ν : ℤ) • toConfig p n S.y g)
    have h2 := (S.sh_mem_Icc ν h g).2
    have hν' : (ν : ℝ) ≤ 5 * S.T := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * S.T by linarith)
      have : (ν : ℝ) ≤ ⌈4 * S.T⌉₊ := by exact_mod_cast hνT
      linarith
    have h3 : ‖(h * ν : ℤ) • toConfig p n S.y g‖ ≤ T' * ‖toConfig p n S.y g‖ := by
      refine (norm_zsmul_le _ _).trans ?_
      rw [Int.norm_eq_abs]
      push_cast
      rw [abs_mul, Nat.abs_cast]
      gcongr
      calc |(h : ℝ)| * ν ≤ |(h : ℝ)| * (5 * S.T) := by gcongr
        _ = T' := by rw [hT']; ring
    have hπ : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    unfold sh at h2 ⊢
    rcases le_total 1 (T' ^ 2 * ‖toConfig p n S.y g‖ ^ 2) with hm | hm
    · rw [min_eq_left hm]
      nlinarith
    · rw [min_eq_right hm]
      have h4 : ‖(h * ν : ℤ) • toConfig p n S.y g‖ ^ 2 ≤ T' ^ 2 * ‖toConfig p n S.y g‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2
      nlinarith
  -- sum: `S_h ≤ 2π² E_{T'}(y) ≤ 8π² (log_p(5|h|) + 3) E`
  have hsum : S.Sh ν h ≤ 2 * Real.pi ^ 2 * energy p n T' S.y := by
    unfold Sh energy
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun g _ => hpt g
  have hET := energy_le_of_le hp hT hTT' S.y
  have hratio : T' / S.T = 5 * |(h : ℝ)| := by
    rw [hT']; field_simp
  rw [hratio] at hET
  -- `log_p(5|h|) + 3 ≤ 5 ln(2E)`
  have hR' : |(h : ℝ)| ≤ 2 * S.E := by
    have := (S.R_bounds).2.2
    have h' : |(h : ℝ)| ≤ S.R := by rw [← Int.cast_abs]; exact_mod_cast hR
    linarith
  have hlogp : 1 ≤ Real.log p := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have := Real.exp_one_lt_d9
    linarith
  have h5h : 1 ≤ 5 * |(h : ℝ)| := by linarith
  have hlogb : Real.logb p (5 * |(h : ℝ)|) ≤ Real.log (5 * |(h : ℝ)|) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    have := Real.log_nonneg h5h
    nlinarith
  have hlog5 : Real.log (5 * |(h : ℝ)|) ≤ Real.log 5 + Real.log (2 * S.E) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hL : Real.log 5 + 3 ≤ 4 * Real.log (2 * S.E) := by
    have h1 : Real.log 5 + 3 = Real.log (5 * Real.exp 3) := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 3).ne', Real.log_exp]
    have h2 : 4 * Real.log (2 * S.E) = Real.log ((2 * S.E) ^ 4) := by
      rw [Real.log_pow]; push_cast; ring
    rw [h1, h2]
    refine Real.log_le_log (by positivity) ?_
    have he : Real.exp 3 < 21 := by
      have := Real.exp_one_lt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have h0 : 0 < Real.exp 1 := Real.exp_pos 1
      calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := pow_lt_pow_left₀ this h0.le (by norm_num)
        _ < 21 := by norm_num
    have h4 : (4 : ℝ) ^ 4 ≤ (2 * S.E) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
    nlinarith
  have hfinal : Real.logb p (5 * |(h : ℝ)|) + 3 ≤ 5 * S.logE := by
    unfold logE
    linarith
  have hEnn : 0 ≤ S.E := by linarith
  calc S.Sh ν h ≤ 2 * Real.pi ^ 2 * energy p n T' S.y := hsum
    _ ≤ 2 * Real.pi ^ 2 * (4 * (Real.logb p (5 * |(h : ℝ)|) + 3) * S.E) := by
        gcongr
        exact hET
    _ ≤ 2 * Real.pi ^ 2 * (4 * (5 * S.logE) * S.E) := by gcongr
    _ = fourierC₃ * S.E * S.logE := by unfold fourierC₃; ring

end FourierSetup

end DembowskiOstrom
