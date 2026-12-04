module

public import DembowskiOstrom.Sparse.Consequence

@[expose] public section

/-!
# An element with small `E_{p^K}`

Write-up: `sparse.tex`, Section "An element with small `E_{p^K}`" (`𝒜^*(B)`,
`prop:smallE` and its proof).  The proof is split into: the bounds for
`K = K(p,n) = sparsityParam p n` (`eq:Kbounds`, `eq:Bzero`), the change of scale
(`eq:scalep`), the choice of `L₀'` (`eq:Lzero`), the first minimum (`eq:firstmin`) and
the second minimum (the final contradiction).  The constants `C₇`, `L₀` of
`lem:consequence` enter through the hypothesis `IsConsequenceConstant C₇ L₀`.
-/

namespace DembowskiOstrom

open CyclicPoly

variable {p n : ℕ}

/-- `𝒜^*(B) = {A ∈ 𝒜(B) : A(p) ≠ 0}` (write-up: `sec:minima`). -/
def classAStar (p n : ℕ) (B : ℝ) : Set (CyclicPoly n) :=
  {A | A ∈ classA n B ∧ evalAtP p n A ≠ 0}

/-- `𝒜^*(B)` is finite and, for `B ≥ 1`, contains the unit element (write-up: `sec:minima`,
before `prop:smallE`). -/
theorem classAStar_finite_and_one_mem [NeZero n] (hp : 3 ≤ p) {B : ℝ} (hB : 1 ≤ B) :
    (classAStar p n B).Finite ∧ (1 : CyclicPoly n) ∈ classAStar p n B := by
  refine ⟨(classA_finite n B).subset fun A hA => hA.1, ⟨1, by simpa using hB, 0, 0,
    by rw [l1Norm_zero]; norm_num, ?_⟩, ?_⟩
  · rw [add_zero]; rfl
  · rw [evalAtP_one]
    have : Fact (1 < p ^ n - 1) := ⟨by
      have : p ≤ p ^ n := Nat.le_self_pow (NeZero.ne n) p
      omega⟩
    exact one_ne_zero

/-- **Bounds for `K`** (write-up: `eq:Kbounds`).  For `p ≥ 2` and `n > p`, with
`λ = log_p n > 1`: `7 ≤ K ≤ 4λ + 4 ≤ 8λ` and `p^{K-2} ≥ 2n⁴`. -/
theorem sparsityParam_bounds (hp : 2 ≤ p) (hn : p < n) :
    1 < Real.logb p n ∧ 7 ≤ sparsityParam p n ∧
      (sparsityParam p n : ℝ) ≤ 4 * Real.logb p n + 4 ∧
      (sparsityParam p n : ℝ) ≤ 8 * Real.logb p n ∧
      2 * n ^ 4 ≤ p ^ (sparsityParam p n - 2) := by
  have hp1 : 1 < p := by omega
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp1
  have hnR : (p : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlam : 1 < Real.logb p n := by
    rw [Real.lt_logb_iff_rpow_lt hpR hn0, Real.rpow_one]; exact hnR
  set y := Nat.clog p (2 * n ^ 4) with hy
  have hK : sparsityParam p n = y + 2 := rfl
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hy5 : 5 ≤ y := by
    by_contra h
    have h1 : 2 * n ^ 4 ≤ p ^ y := Nat.le_pow_clog hp1 _
    have h2 : p ^ y ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : p ^ 4 < n ^ 4 := Nat.pow_lt_pow_left hn (by norm_num)
    omega
  have hlt : p ^ (y - 1) < 2 * n ^ 4 := by
    have := Nat.pow_pred_clog_lt_self p (x := 2 * n ^ 4) (by omega)
    simpa [Nat.pred_eq_sub_one] using this
  have hyR : (y : ℝ) ≤ 4 * Real.logb p n + 2 := by
    have h1 : (p : ℝ) ^ ((y - 1 : ℕ) : ℝ) < (p : ℝ) ^ (1 + 4 * Real.logb p n) := by
      rw [Real.rpow_natCast]
      calc (p : ℝ) ^ (y - 1) < 2 * (n : ℝ) ^ 4 := by exact_mod_cast hlt
        _ ≤ (p : ℝ) * (n : ℝ) ^ 4 := by gcongr; exact_mod_cast hp
        _ = (p : ℝ) ^ (1 + 4 * Real.logb p n) := by
          rw [Real.rpow_add (by linarith), Real.rpow_one, mul_comm (4 : ℝ),
            Real.rpow_mul (by linarith), Real.rpow_logb (by linarith) (by linarith) hn0]
          norm_cast
    rw [Real.rpow_lt_rpow_left_iff hpR, Nat.cast_sub (by omega)] at h1
    push_cast at h1
    linarith
  refine ⟨hlam, by omega, ?_, ?_, ?_⟩
  · rw [hK]; push_cast; linarith
  · rw [hK]; push_cast; linarith
  · rw [hK, Nat.add_sub_cancel]; exact Nat.le_pow_clog hp1 _

/-- `2 K⁸ ≤ 64^{K-3}` for `K ≥ 7`. -/
theorem two_mul_pow_eight_le_sixtyFour_pow {K : ℕ} (hK : 7 ≤ K) : 2 * K ^ 8 ≤ 64 ^ (K - 3) := by
  induction K, hK using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    have h2 : (k + 1) ^ 8 ≤ 16 * k ^ 8 := by
      calc (k + 1) ^ 8 = ((k + 1) ^ 2) ^ 4 := by ring
        _ ≤ (2 * k ^ 2) ^ 4 := Nat.pow_le_pow_left h1 4
        _ = 16 * k ^ 8 := by ring
    have h3 : 64 ^ (k + 1 - 3) = 64 * 64 ^ (k - 3) := by
      rw [show k + 1 - 3 = (k - 3) + 1 by omega, pow_succ']
    rw [h3]
    have h4 := Nat.zero_le (64 ^ (k - 3))
    linarith

/-- **`B₀ = K⁸ ≤ n⁴`** (write-up: `eq:Bzero`), for `p ≥ 64` and `n > p`. -/
theorem sparsityParam_pow_eight_le (hp : 64 ≤ p) (hn : p < n) :
    sparsityParam p n ^ 8 ≤ n ^ 4 := by
  obtain ⟨-, hK7, -, -, -⟩ := sparsityParam_bounds (by omega : 2 ≤ p) hn
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hlt : p ^ (sparsityParam p n - 3) < 2 * n ^ 4 := by
    have := Nat.pow_pred_clog_lt_self p (x := 2 * n ^ 4) (by omega)
    have h : sparsityParam p n - 3 = (Nat.clog p (2 * n ^ 4)).pred := by
      unfold sparsityParam; rw [Nat.pred_eq_sub_one]; omega
    rw [h]; exact this
  have h1 := two_mul_pow_eight_le_sixtyFour_pow hK7
  have h2 : 64 ^ (sparsityParam p n - 3) ≤ p ^ (sparsityParam p n - 3) :=
    Nat.pow_le_pow_left hp _
  omega

/-- **Change of scale from `p` to `p^K`** (write-up: proof of `prop:smallE`, before
`eq:scalep`; from `lem:ET`(b)): `E_{p^K}(z) ≤ 8K E_p(z)` for `K ≥ 2`. -/
theorem energy_pow_le_mul_energy [NeZero n] (hp : 2 ≤ p) {K : ℕ} (hK : 2 ≤ K)
    (z : ZMod (p ^ n - 1)) :
    energy p n ((p : ℝ) ^ K) z ≤ 8 * K * energy p n p z := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h := energy_le_of_le hp le_rfl
    (show (p : ℝ) ≤ (p : ℝ) ^ K from le_self_pow₀ hpR.le (by omega)) z
  have hlog : Real.logb p ((p : ℝ) ^ K / p) = (K : ℝ) - 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_sub_one (by linarith),
      Real.logb_rpow (by linarith) (by linarith)]
  rw [hlog] at h
  have hE := energy_nonneg p n p z
  have hKR : (2 : ℝ) ≤ K := by exact_mod_cast hK
  nlinarith

/-- **Choice of `L₀'`** (write-up: `eq:Lzero`).  For all `C₇`, `L₀` there is `L₀' ≥ L₀` with
`27 C₇ L^{-1/6} ln(2L) < 1` and `9 C₇ L^{-1/24} ln(2L) < 1/3` for all `L ≥ L₀'`. -/
theorem exists_Lzero (C₇ L₀ : ℝ) :
    ∃ L₀' : ℝ, L₀ ≤ L₀' ∧ ∀ L : ℝ, L₀' ≤ L →
      27 * C₇ * L ^ (-(1 : ℝ) / 6) * Real.log (2 * L) < 1 ∧
      9 * C₇ * L ^ (-(1 : ℝ) / 24) * Real.log (2 * L) < 1 / 3 := by
  set M : ℝ := 2592 * |C₇| + 1 with hM
  refine ⟨max L₀ (M ^ 48), le_max_left _ _, fun L hL => ?_⟩
  have hM1 : 1 ≤ M := by have := abs_nonneg C₇; linarith
  have hLM : M ^ 48 ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := le_trans (one_le_pow₀ hM1) hLM
  have hL0 : 0 < L := by linarith
  set u := L ^ ((1 : ℝ) / 48) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hL0 _
  have huM : M ≤ u := by
    have : (M ^ 48) ^ ((1 : ℝ) / 48) = M := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    rw [← this]; exact Real.rpow_le_rpow (by positivity) hLM (by norm_num)
  have hu1 : 1 ≤ u := le_trans hM1 huM
  have hlog : Real.log (2 * L) ≤ 96 * u := by
    have h := Real.log_le_rpow_div (x := 2 * L) (by linarith) (show (0 : ℝ) < 1 / 48 by norm_num)
    have h2 : (2 * L) ^ ((1 : ℝ) / 48) ≤ 2 * u := by
      rw [Real.mul_rpow (by norm_num) hL0.le]
      gcongr
      calc (2 : ℝ) ^ ((1 : ℝ) / 48) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc Real.log (2 * L) ≤ (2 * L) ^ ((1 : ℝ) / 48) / (1 / 48) := h
      _ ≤ (2 * u) / (1 / 48) := by gcongr
      _ = 96 * u := by ring
  have hlog0 : 0 ≤ Real.log (2 * L) := Real.log_nonneg (by linarith)
  have hpow6 : L ^ (-(1 : ℝ) / 6) = (u ^ 8)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]; norm_num
  have hpow24 : L ^ (-(1 : ℝ) / 24) = (u ^ 2)⁻¹ := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, ← Real.rpow_neg hL0.le]; norm_num
  have hA : (u ^ 8)⁻¹ * Real.log (2 * L) ≤ 96 * u⁻¹ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc Real.log (2 * L) ≤ 96 * u := hlog
      _ ≤ 96 * u * u ^ 6 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hu1)
      _ = u ^ 8 * (96 * u⁻¹) := by field_simp
  have hB : (u ^ 2)⁻¹ * Real.log (2 * L) ≤ 96 * u⁻¹ := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc Real.log (2 * L) ≤ 96 * u := hlog
      _ = u ^ 2 * (96 * u⁻¹) := by field_simp
  have hCu : 2592 * |C₇| * u⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one hu0]; linarith
  have key : ∀ Y : ℝ, 0 ≤ Y → Y ≤ 96 * u⁻¹ → C₇ * Y ≤ |C₇| * (96 * u⁻¹) := fun Y hY0 hY =>
    (mul_le_mul_of_nonneg_right (le_abs_self C₇) hY0).trans
      (mul_le_mul_of_nonneg_left hY (abs_nonneg _))
  rw [hpow6, hpow24]
  have k1 := key _ (by positivity) hA
  have k2 := key _ (by positivity) hB
  constructor
  · calc 27 * C₇ * (u ^ 8)⁻¹ * Real.log (2 * L) = 27 * (C₇ * ((u ^ 8)⁻¹ * Real.log (2 * L))) :=
          by ring
      _ ≤ 27 * (|C₇| * (96 * u⁻¹)) := by linarith
      _ = 2592 * |C₇| * u⁻¹ := by ring
      _ < 1 := hCu
  · calc 9 * C₇ * (u ^ 2)⁻¹ * Real.log (2 * L) = 9 * (C₇ * ((u ^ 2)⁻¹ * Real.log (2 * L))) :=
          by ring
      _ ≤ 9 * (|C₇| * (96 * u⁻¹)) := by linarith
      _ = (2592 * |C₇| * u⁻¹) / 3 := by ring
      _ < 1 / 3 := by linarith

/-- `D / √L ≤ D L^{-1/6}` for `D ≥ 0` and `L ≥ 1`. -/
theorem div_sqrt_le_mul_rpow {D L : ℝ} (hD : 0 ≤ D) (hL : 1 ≤ L) :
    D / Real.sqrt L ≤ D * L ^ (-(1 : ℝ) / 6) := by
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hD
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

/-- `3 ≤ log x` for `x ≥ 28`. -/
theorem three_le_log {x : ℝ} (hx : 28 ≤ x) : 3 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have he := Real.exp_one_lt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  calc Real.exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
    _ ≤ 28 := by norm_num
    _ ≤ x := hx

/-- **The first minimum** (write-up: `eq:firstmin` in the proof of `prop:smallE`).
Suppose `IsConsequenceConstant C₇ L₀` (with `C₇ ≥ 1`, `L₀ ≥ 2`), `L₀' ≥ L₀` satisfies the
first inequality of `eq:Lzero`, `p ≥ 64` is prime, `n > p`, `d` satisfies (A3), and
`E_p(dA(p)) ≥ L₀' K` for all `A ∈ 𝒜^*(n⁴)` (`eq:scalep`).  Then the minimum `L₁` of
`E_p(dA(p))` over `𝒜^*(B₀)`, `B₀ = K⁸`, exceeds `B₀`: `E_p(dA(p)) > K⁸` for all
`A ∈ 𝒜^*(K⁸)`. -/
theorem lt_energy_of_mem_classAStar_firstMin {C₇ L₀ L₀' : ℝ} (hC₇ : 1 ≤ C₇) (hL₀ : 2 ≤ L₀)
    (hC : IsConsequenceConstant C₇ L₀) (hL₀' : L₀ ≤ L₀')
    (hLz : ∀ L : ℝ, L₀' ≤ L → 27 * C₇ * L ^ (-(1 : ℝ) / 6) * Real.log (2 * L) < 1)
    [NeZero n] (hp : p.Prime) (hp64 : 64 ≤ p) (hn : p < n) {d : ZMod (p ^ n - 1)}
    (hd : SatisfiesA3 p n d)
    (hscale : ∀ A ∈ classAStar p n ((n : ℝ) ^ 4),
      L₀' * sparsityParam p n ≤ energy p n p (d * evalAtP p n A)) :
    ∀ A ∈ classAStar p n ((sparsityParam p n : ℝ) ^ 8),
      (sparsityParam p n : ℝ) ^ 8 < energy p n p (d * evalAtP p n A) := by
  set K := sparsityParam p n with hKdef
  have hp2 : 2 ≤ p := by omega
  obtain ⟨-, hK7, -, -, -⟩ := sparsityParam_bounds hp2 hn
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp64
  have hK7R : (7 : ℝ) ≤ K := by exact_mod_cast hK7
  have hB₀n : (K : ℝ) ^ 8 ≤ (n : ℝ) ^ 4 := by exact_mod_cast sparsityParam_pow_eight_le hp64 hn
  have hB₀1 : (1 : ℝ) ≤ (K : ℝ) ^ 8 := one_le_pow₀ (by linarith)
  obtain ⟨hfin, hone⟩ := classAStar_finite_and_one_mem (p := p) (n := n) (by omega) hB₀1
  obtain ⟨A₁, hA₁, hmin⟩ := Set.exists_min_image _
    (fun A => energy p n p (d * evalAtP p n A)) hfin ⟨1, hone⟩
  set L₁ := energy p n p (d * evalAtP p n A₁) with hL₁
  suffices h : (K : ℝ) ^ 8 < L₁ from fun A hA => h.trans_le (hmin A hA)
  by_contra hle
  rw [not_lt] at hle
  have hA₁n : A₁ ∈ classAStar p n ((n : ℝ) ^ 4) := ⟨classA_mono hB₀n hA₁.1, hA₁.2⟩
  have hL₁K : L₀' * K ≤ L₁ := hscale A₁ hA₁n
  have hL₁L₀' : L₀' ≤ L₁ := by nlinarith
  have hL₁14 : 14 ≤ L₁ := by nlinarith
  have hKL₁ : (K : ℝ) ≤ L₁ := by nlinarith
  set D := ⌈7 + Real.logb p ((K : ℝ) ^ 8) + 7 * Real.logb p (5 * p)⌉₊ with hD
  have hblocks := fun ν hν hνT => hasBlockDecomposition_of_mem_classA (n := n) hp2 hB₀1 le_rfl
    hA₁.1 (Nat.le_ceil _) ν hν hνT
  have hlarge : ∀ A' ∈ classA n (⌈L₁⌉₊ : ℝ), evalAtP p n A' ≠ 0 →
      L₁ ≤ energy p n p (d * evalAtP p n A') := by
    intro A' hA' hA'0
    refine hmin A' ⟨classA_mono ?_ hA', hA'0⟩
    have : ⌈L₁⌉₊ ≤ K ^ 8 := Nat.ceil_le.mpr (by exact_mod_cast hle)
    exact_mod_cast this
  have hcons := hC p n hp (by omega) d hd p p le_rfl le_rfl A₁ 7 D hblocks L₁ rfl
    (hL₀'.trans hL₁L₀') hlarge
  have hpR1 : (1 : ℝ) < p := by linarith
  rw [Real.logb_self_eq_one hpR1] at hcons
  simp only [Nat.cast_ofNat] at hcons
  -- `D ≤ 18 ln(2 L₁)`
  have hlogp : 1 ≤ Real.log p := by
    have := three_le_log (x := p) (by linarith); linarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg (by linarith)
  have hlogbK : Real.logb p ((K : ℝ) ^ 8) ≤ 8 * Real.log K := by
    rw [Real.logb_pow, Real.logb]
    push_cast
    have := div_le_self hlogK0 hlogp
    linarith
  have hlogb5 : Real.logb p (5 * p) ≤ 2 := by
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one hpR1]
    have : Real.logb p 5 ≤ Real.logb p p :=
      (Real.logb_le_logb hpR1 (by norm_num) (by linarith)).mpr (by linarith)
    rw [Real.logb_self_eq_one hpR1] at this
    linarith
  have hlogb50 : 0 ≤ Real.logb p (5 * p) := Real.logb_nonneg hpR1 (by linarith)
  have hlogbK0 : 0 ≤ Real.logb p ((K : ℝ) ^ 8) := Real.logb_nonneg hpR1 hB₀1
  have hDlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 7 + Real.logb p ((K : ℝ) ^ 8) +
    7 * Real.logb p (5 * p) by linarith)
  rw [← hD] at hDlt
  have hlogKL : Real.log K ≤ Real.log (2 * L₁) := Real.log_le_log (by linarith) (by linarith)
  have hlog3 : 3 ≤ Real.log (2 * L₁) := three_le_log (by linarith)
  have hD18 : (D : ℝ) ≤ 18 * Real.log (2 * L₁) := by linarith
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hDs := div_sqrt_le_mul_rpow hD0 (show 1 ≤ L₁ by linarith)
  have hr0 : 0 ≤ L₁ ^ (-(1 : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
  have hDs' : (D : ℝ) / Real.sqrt L₁ ≤ 18 * Real.log (2 * L₁) * L₁ ^ (-(1 : ℝ) / 6) :=
    hDs.trans (mul_le_mul_of_nonneg_right hD18 hr0)
  have hz := hLz L₁ hL₁L₀'
  have : 1 ≤ 27 * C₇ * L₁ ^ (-(1 : ℝ) / 6) * Real.log (2 * L₁) := by
    calc (1 : ℝ) ≤ C₇ * ((D : ℝ) / Real.sqrt L₁ +
          (7 + 1 + 1) * L₁ ^ (-(1 : ℝ) / 6) * Real.log (2 * L₁)) := hcons
      _ ≤ C₇ * (18 * Real.log (2 * L₁) * L₁ ^ (-(1 : ℝ) / 6) +
          (7 + 1 + 1) * L₁ ^ (-(1 : ℝ) / 6) * Real.log (2 * L₁)) := by gcongr
      _ = 27 * C₇ * L₁ ^ (-(1 : ℝ) / 6) * Real.log (2 * L₁) := by ring
  linarith

/-- **The second minimum** (write-up: proof of `prop:smallE`, "The second minimum").
Under the hypotheses of the first step, with `C_* = max(8L₀', (33C₇)²)`, the conclusion
`eq:firstmin` of the first step and the assumption `eq:contrary`
(`E_{p^K}(dA(p)) ≥ C_* K²` for all `A ∈ 𝒜^*(n⁴)`) are contradictory. -/
theorem false_of_secondMin {C₇ L₀ L₀' : ℝ} (hC₇ : 1 ≤ C₇) (hL₀ : 2 ≤ L₀)
    (hC : IsConsequenceConstant C₇ L₀) (hL₀' : L₀ ≤ L₀')
    (hLz : ∀ L : ℝ, L₀' ≤ L → 9 * C₇ * L ^ (-(1 : ℝ) / 24) * Real.log (2 * L) < 1 / 3)
    [NeZero n] (hp : p.Prime) (hp64 : 64 ≤ p) (hn : p < n) {d : ZMod (p ^ n - 1)}
    (hd : SatisfiesA3 p n d)
    (hfirst : ∀ A ∈ classAStar p n ((sparsityParam p n : ℝ) ^ 8),
      (sparsityParam p n : ℝ) ^ 8 < energy p n p (d * evalAtP p n A))
    (hcontra : ∀ A ∈ classAStar p n ((n : ℝ) ^ 4),
      max (8 * L₀') ((33 * C₇) ^ 2) * (sparsityParam p n : ℝ) ^ 2 ≤
        energy p n ((p : ℝ) ^ sparsityParam p n) (d * evalAtP p n A)) :
    False := by
  set K := sparsityParam p n with hKdef
  have hp2 : 2 ≤ p := by omega
  obtain ⟨-, hK7, -, -, hpK⟩ := sparsityParam_bounds hp2 hn
  have hpR : (64 : ℝ) ≤ p := by exact_mod_cast hp64
  have hpR1 : (1 : ℝ) < p := by linarith
  have hK7R : (7 : ℝ) ≤ K := by exact_mod_cast hK7
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hnR
  have hpT : (p : ℝ) ≤ (p : ℝ) ^ K := le_self_pow₀ hpR1.le (by omega)
  obtain ⟨hfin, hone⟩ := classAStar_finite_and_one_mem (p := p) (n := n) (by omega) hn1
  obtain ⟨A₂, hA₂, hmin⟩ := Set.exists_min_image _
    (fun A => energy p n ((p : ℝ) ^ K) (d * evalAtP p n A)) hfin ⟨1, hone⟩
  set L₂ := energy p n ((p : ℝ) ^ K) (d * evalAtP p n A₂) with hL₂
  have hL₂C := hcontra A₂ hA₂
  have hCs1 : (33 * C₇) ^ 2 ≤ max (8 * L₀') ((33 * C₇) ^ 2) := le_max_right _ _
  have hCs2 : 8 * L₀' ≤ max (8 * L₀') ((33 * C₇) ^ 2) := le_max_left _ _
  have hK2 : (49 : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
  have hL₂L₀' : L₀' ≤ L₂ := by nlinarith
  have hL₂1 : 1 ≤ L₂ := by linarith
  have hsqrt : 33 * C₇ * K ≤ Real.sqrt L₂ := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    nlinarith
  -- the block decompositions
  set D := ⌈7 + Real.logb p ((n : ℝ) ^ 4) + 7 * Real.logb p (5 * (p : ℝ) ^ K)⌉₊ with hD
  have hblocks := fun ν hν hνT => hasBlockDecomposition_of_mem_classA (n := n) hp2 hn1 hpT
    hA₂.1 (Nat.le_ceil _) ν hν hνT
  have hlogn : Real.logb p ((n : ℝ) ^ 4) ≤ (K : ℝ) - 2 := by
    have h1 : Real.logb p ((n : ℝ) ^ 4) ≤ Real.logb p ((p : ℝ) ^ (K - 2)) := by
      refine (Real.logb_le_logb hpR1 (by positivity) (by positivity)).mpr ?_
      have : (2 : ℝ) * (n : ℝ) ^ 4 ≤ (p : ℝ) ^ (K - 2) := by exact_mod_cast hpK
      linarith
    rw [Real.logb_pow (p : ℝ) (p : ℝ), Real.logb_self_eq_one hpR1, mul_one,
      Nat.cast_sub (by omega)] at h1
    push_cast at h1
    exact h1
  have hlog5 : Real.logb p (5 * (p : ℝ) ^ K) ≤ 1 + K := by
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one hpR1, mul_one]
    have : Real.logb p 5 ≤ Real.logb p p :=
      (Real.logb_le_logb hpR1 (by norm_num) (by linarith)).mpr (by linarith)
    rw [Real.logb_self_eq_one hpR1] at this
    linarith
  have hD11 : (D : ℝ) ≤ 11 * K := by
    have : D ≤ 11 * K := Nat.ceil_le.mpr (by push_cast; linarith)
    exact_mod_cast this
  have hsqrt0 : 0 < Real.sqrt L₂ := Real.sqrt_pos.mpr (by linarith)
  have hDterm : C₇ * ((D : ℝ) / Real.sqrt L₂) ≤ 1 / 3 := by
    rw [← mul_div_assoc, div_le_iff₀ hsqrt0]
    nlinarith
  -- the two cases
  have hcase : ∃ τ : ℝ, (p : ℝ) ≤ τ ∧
      (∀ A' ∈ classA n (⌈L₂⌉₊ : ℝ), evalAtP p n A' ≠ 0 →
        L₂ ≤ energy p n τ (d * evalAtP p n A')) ∧
      (7 + 1 + Real.logb p τ) * L₂ ^ (-(1 : ℝ) / 6) ≤ 9 * L₂ ^ (-(1 : ℝ) / 24) := by
    have hr0 : 0 ≤ L₂ ^ (-(1 : ℝ) / 6) := Real.rpow_nonneg (by linarith) _
    have hr : L₂ ^ (-(1 : ℝ) / 6) ≤ L₂ ^ (-(1 : ℝ) / 24) :=
      Real.rpow_le_rpow_of_exponent_le hL₂1 (by norm_num)
    by_cases hB : L₂ ≤ (K : ℝ) ^ 8
    · refine ⟨p, le_rfl, ?_, ?_⟩
      · intro A' hA' hA'0
        have hc : ((⌈L₂⌉₊ : ℕ) : ℝ) ≤ (K : ℝ) ^ 8 := by
          have : ⌈L₂⌉₊ ≤ K ^ 8 := Nat.ceil_le.mpr (by exact_mod_cast hB)
          exact_mod_cast this
        exact hB.trans (hfirst A' ⟨classA_mono hc hA', hA'0⟩).le
      · rw [Real.logb_self_eq_one hpR1]
        linarith
    · rw [not_le] at hB
      refine ⟨(p : ℝ) ^ K, hpT, ?_, ?_⟩
      · intro A' hA' hA'0
        refine hmin A' ⟨classA_mono ?_ hA', hA'0⟩
        have h2 : ⌈L₂⌉₊ ≤ n := Nat.ceil_le.mpr (energy_le p n _ _)
        calc ((⌈L₂⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast h2
          _ ≤ (n : ℝ) ^ 4 := le_self_pow₀ hnR (by norm_num)
      · rw [Real.logb_pow, Real.logb_self_eq_one hpR1, mul_one]
        -- `K < L₂^{1/8}`
        have hK8 : (K : ℝ) < L₂ ^ ((1 : ℝ) / 8) := by
          have : ((K : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = K := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          rw [← this]
          exact Real.rpow_lt_rpow (by positivity) hB (by norm_num)
        have hmul : L₂ ^ ((1 : ℝ) / 8) * L₂ ^ (-(1 : ℝ) / 6) = L₂ ^ (-(1 : ℝ) / 24) := by
          rw [← Real.rpow_add (by linarith)]; norm_num
        have hr24 : 0 ≤ L₂ ^ (-(1 : ℝ) / 24) := Real.rpow_nonneg (by linarith) _
        calc (7 + 1 + (K : ℝ)) * L₂ ^ (-(1 : ℝ) / 6) ≤ (3 * K) * L₂ ^ (-(1 : ℝ) / 6) := by
              gcongr; linarith
          _ ≤ (3 * L₂ ^ ((1 : ℝ) / 8)) * L₂ ^ (-(1 : ℝ) / 6) := by gcongr
          _ = 3 * L₂ ^ (-(1 : ℝ) / 24) := by rw [mul_assoc, hmul]
          _ ≤ 9 * L₂ ^ (-(1 : ℝ) / 24) := by linarith
  obtain ⟨τ, hτ, hlarge, hcoef⟩ := hcase
  have hcons := hC p n hp (by omega) d hd ((p : ℝ) ^ K) τ hpT hτ A₂ 7 D hblocks L₂ rfl
    (hL₀'.trans hL₂L₀') hlarge
  simp only [Nat.cast_ofNat] at hcons
  have hlog0 : 0 ≤ Real.log (2 * L₂) := Real.log_nonneg (by linarith)
  have h3 : C₇ * ((7 + 1 + Real.logb p τ) * L₂ ^ (-(1 : ℝ) / 6) * Real.log (2 * L₂)) ≤
      9 * C₇ * L₂ ^ (-(1 : ℝ) / 24) * Real.log (2 * L₂) := by
    have := mul_le_mul_of_nonneg_right hcoef hlog0
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ C₇ by linarith)
    linarith
  have hz := hLz L₂ hL₂L₀'
  rw [mul_add] at hcons
  linarith

/-- **An element with small `E_{p^K}`** (write-up: `prop:smallE`).  There are
absolute constants `C_* ≥ 8` and `p_* ≥ 64` such that for every prime `p ≥ p_*`, every
`n > p` and every `d` satisfying (A3) there is `A ∈ 𝒜^*(n⁴)` with
`E_{p^K}(dA(p)) < C_* K²`, `K = K(p,n)`. -/
theorem exists_smallE :
    ∃ (C : ℝ) (p₀ : ℕ), 8 ≤ C ∧ 64 ≤ p₀ ∧ ∀ p : ℕ, p₀ ≤ p → p.Prime →
      ∀ (n : ℕ) [NeZero n], p < n → ∀ d : ZMod (p ^ n - 1), SatisfiesA3 p n d →
        ∃ A ∈ classAStar p n ((n : ℝ) ^ 4),
          energy p n ((p : ℝ) ^ sparsityParam p n) (d * evalAtP p n A) <
            C * (sparsityParam p n : ℝ) ^ 2 := by
  obtain ⟨C₇, L₀, hC₇, hL₀, hC⟩ := exists_consequenceConstant
  obtain ⟨L₀', hL₀', hLz⟩ := exists_Lzero C₇ L₀
  refine ⟨max (8 * L₀') ((33 * C₇) ^ 2), 64, le_trans (by nlinarith) (le_max_right _ _), le_rfl,
    ?_⟩
  intro p hp64 hp n _ hn d hd
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  obtain ⟨-, hK7, -, -, -⟩ := sparsityParam_bounds (p := p) (n := n) (by omega) hn
  have hK7R : (7 : ℝ) ≤ sparsityParam p n := by exact_mod_cast hK7
  have hscale : ∀ A ∈ classAStar p n ((n : ℝ) ^ 4),
      L₀' * sparsityParam p n ≤ energy p n p (d * evalAtP p n A) := by
    intro A hA
    have h1 := hcon A hA
    have h2 := energy_pow_le_mul_energy (n := n) (by omega : 2 ≤ p)
      (K := sparsityParam p n) (by omega) (d * evalAtP p n A)
    have h3 : 8 * L₀' ≤ max (8 * L₀') ((33 * C₇) ^ 2) := le_max_left _ _
    have h4 : 8 * (sparsityParam p n : ℝ) * (L₀' * sparsityParam p n) ≤
        8 * (sparsityParam p n : ℝ) * energy p n p (d * evalAtP p n A) := by nlinarith
    exact le_of_mul_le_mul_left h4 (by positivity)
  have hfirst := lt_energy_of_mem_classAStar_firstMin hC₇ hL₀ hC hL₀'
    (fun L hL => (hLz L hL).1) hp hp64 hn hd hscale
  exact false_of_secondMin hC₇ hL₀ hC hL₀' (fun L hL => (hLz L hL).2) hp hp64 hn hd hfirst hcon

end DembowskiOstrom
