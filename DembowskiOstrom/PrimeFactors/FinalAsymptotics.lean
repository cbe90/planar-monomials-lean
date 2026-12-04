module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# The numerical part of the proof of `prop:primefactors`

Write-up: `primefactors.tex`, Section "Proof of Proposition `prop:primefactors`": the
numerical choices `ν = 19`, `c = 21`, `r = p^{21}`, `M = 9 + 42 ln p`,
`κ = exp(-p^{17}/64)`; `eq:nineteen`; the passage from `eq:expectation` to `eq:finalineq`
and the bound for `(2p+1)^{19} δ_{19}` ("dividing by `n = qh`", "Since `1/N < 1/r`"); and the
final limit argument ("This function tends to `0` …").

* `finalM p = 9 + 42 ln p` is `M = 9 + 2 ln r` for `r = p^{21}`.
* `finalKappa p = exp(-p^{17}/64)` is `κ`.
* `finalBound p = (3p)^{19} (77 M^{18} p^{-21} + 39 M^{19} κ) + p (p^{-21} + M κ) + 2/√p` is
  the bound for the right side of `eq:finalineq` in terms of `p` alone.

The file is independent of the rest of the development (only real analysis).
-/

namespace DembowskiOstrom

open Filter Topology

/-- `M = 9 + 2 ln r = 9 + 42 ln p` for `r = p^{21}` (write-up: proof of
`prop:primefactors`). -/
noncomputable def finalM (p : ℕ) : ℝ := 9 + 42 * Real.log p

/-- `κ = exp(-p^{17}/64)` (write-up: proof of `prop:primefactors`). -/
noncomputable def finalKappa (p : ℕ) : ℝ := Real.exp (-(p : ℝ) ^ 17 / 64)

/-- The bound `(3p)^{19} (77 M^{18} p^{-21} + 39 M^{19} κ) + p (p^{-21} + M κ) + 2/√p` for the
right side of `eq:finalineq` (write-up: proof of `prop:primefactors`, "Thus the right side
of `eq:finalineq` is bounded by a function of `p` alone"). -/
noncomputable def finalBound (p : ℕ) : ℝ :=
  (3 * (p : ℝ)) ^ 19 * (77 * finalM p ^ 18 / (p : ℝ) ^ 21 + 39 * finalM p ^ 19 * finalKappa p) +
    (p : ℝ) * (1 / (p : ℝ) ^ 21 + finalM p * finalKappa p) + 2 / Real.sqrt p

/-- **The constant of the order-19 Bonferroni inequality** (write-up: `eq:nineteen`):
`6^{20}/20! < e^{-6}`. -/
theorem six_pow_twenty_div_factorial_lt_exp :
    (6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) < Real.exp (-6) := by
  have he := Real.exp_one_lt_d9
  have h6 : Real.exp 6 < 2.7182818286 ^ 6 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  have hf : (Nat.factorial 20 : ℝ) = 2432902008176640000 := by
    norm_num [Nat.factorial]
  rw [Real.exp_neg, hf, div_lt_iff₀ (by norm_num), inv_mul_eq_div,
    lt_div_iff₀ (Real.exp_pos 6)]
  nlinarith [Real.exp_pos 6]

/-- **`(1 - 3/p)^{2p} → e^{-6}`** (write-up: proof of `prop:primefactors`, "The left side of
`eq:finalineq` tends to `e^{-6} - 6^{20}/20!`"). -/
theorem tendsto_one_sub_three_div_pow :
    Tendsto (fun p : ℕ => (1 - 3 / (p : ℝ)) ^ (2 * p)) atTop (𝓝 (Real.exp (-6))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-6)).comp
    (tendsto_id.const_mul_atTop' (by norm_num : (0 : ℕ) < 2))
  refine h.congr fun p => ?_
  simp only [Function.comp_apply, id]
  push_cast
  congr 1
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring

/-- An explicit bound: `finalBound p ≤ K / √p` for `p ≥ 1`. -/
theorem finalBound_le (p : ℕ) (hp : 1 ≤ p) :
    finalBound p ≤ (77 * 3 ^ 19 * 513 ^ 18 + 39 * 3 ^ 19 * 513 ^ 19 * 8192 + 1 +
      513 * 8192 + 2) / Real.sqrt p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set w : ℝ := (p : ℝ) ^ ((1 : ℝ) / 12) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hp0 _
  have hw1 : 1 ≤ w := Real.one_le_rpow hp1 (by norm_num)
  have hpw : (p : ℝ) = w ^ 12 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
  have hsq : Real.sqrt p = w ^ 6 := by
    rw [hpw, show (12 : ℕ) = 6 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
  -- `log p ≤ 12 w`, `M ≤ 513 w`
  have hlog : Real.log p ≤ 12 * w := by
    have := Real.log_le_rpow_div hp0.le (show (0 : ℝ) < 1 / 12 by norm_num)
    rw [← hw] at this; linarith
  have hlog0 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hM : finalM p ≤ 513 * w := by unfold finalM; nlinarith
  have hM0 : 0 ≤ finalM p := by unfold finalM; positivity
  -- `κ ≤ 8192 / w^{408}`
  have hκ0 : 0 ≤ finalKappa p := (Real.exp_pos _).le
  have hκ : finalKappa p ≤ 8192 / w ^ 408 := by
    unfold finalKappa
    set y : ℝ := (p : ℝ) ^ 17 / 64 with hy
    have hy0 : 0 ≤ y := by positivity
    have h1 := Real.pow_div_factorial_le_exp y hy0 2
    rw [show -(p : ℝ) ^ 17 / 64 = -y by rw [hy]; ring, Real.exp_neg]
    have hyw : y = w ^ 204 / 64 := by rw [hy, hpw, ← pow_mul]
    rw [hyw] at h1 ⊢
    norm_num [Nat.factorial] at h1
    rw [inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    calc (8192 / w ^ 408)⁻¹ = (w ^ 204 / 64) ^ 2 / 2 := by
          field_simp; ring
      _ ≤ Real.exp (w ^ 204 / 64) := h1
  set M := finalM p with hMdef
  set κ := finalKappa p with hκdef
  have hw6 : ∀ k : ℕ, 6 ≤ k → 1 / w ^ k ≤ 1 / w ^ 6 := fun k hk =>
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hw1 hk)
  have t1 : (3 * (p : ℝ)) ^ 19 * (77 * M ^ 18 / (p : ℝ) ^ 21) ≤
      77 * 3 ^ 19 * 513 ^ 18 / w ^ 6 := by
    calc (3 * (p : ℝ)) ^ 19 * (77 * M ^ 18 / (p : ℝ) ^ 21) = 77 * 3 ^ 19 * M ^ 18 / w ^ 24 := by
          rw [hpw]; field_simp
      _ ≤ 77 * 3 ^ 19 * (513 * w) ^ 18 / w ^ 24 := by gcongr
      _ = 77 * 3 ^ 19 * 513 ^ 18 / w ^ 6 := by field_simp
  have t2 : (3 * (p : ℝ)) ^ 19 * (39 * M ^ 19 * κ) ≤ 39 * 3 ^ 19 * 513 ^ 19 * 8192 / w ^ 6 := by
    calc (3 * (p : ℝ)) ^ 19 * (39 * M ^ 19 * κ)
        ≤ (3 * w ^ 12) ^ 19 * (39 * (513 * w) ^ 19 * (8192 / w ^ 408)) := by
          rw [hpw]; gcongr
      _ = 39 * 3 ^ 19 * 513 ^ 19 * 8192 * (1 / w ^ 161) := by field_simp
      _ ≤ 39 * 3 ^ 19 * 513 ^ 19 * 8192 * (1 / w ^ 6) := by
          exact mul_le_mul_of_nonneg_left (hw6 161 (by norm_num)) (by positivity)
      _ = 39 * 3 ^ 19 * 513 ^ 19 * 8192 / w ^ 6 := by ring
  have t3 : (p : ℝ) * (1 / (p : ℝ) ^ 21) ≤ 1 / w ^ 6 := by
    calc (p : ℝ) * (1 / (p : ℝ) ^ 21) = 1 / w ^ 240 := by rw [hpw]; field_simp
      _ ≤ 1 / w ^ 6 := hw6 240 (by norm_num)
  have t4 : (p : ℝ) * (M * κ) ≤ 513 * 8192 / w ^ 6 := by
    calc (p : ℝ) * (M * κ) ≤ w ^ 12 * ((513 * w) * (8192 / w ^ 408)) := by
          rw [hpw]; gcongr
      _ = 513 * 8192 * (1 / w ^ 395) := by field_simp
      _ ≤ 513 * 8192 * (1 / w ^ 6) :=
          mul_le_mul_of_nonneg_left (hw6 395 (by norm_num)) (by positivity)
      _ = 513 * 8192 / w ^ 6 := by ring
  unfold finalBound
  rw [← hMdef, ← hκdef, hsq]
  have e : (77 * 3 ^ 19 * 513 ^ 18 + 39 * 3 ^ 19 * 513 ^ 19 * 8192 + 1 + 513 * 8192 + 2 : ℝ) /
      w ^ 6 = 77 * 3 ^ 19 * 513 ^ 18 / w ^ 6 + 39 * 3 ^ 19 * 513 ^ 19 * 8192 / w ^ 6 +
        1 / w ^ 6 + 513 * 8192 / w ^ 6 + 2 / w ^ 6 := by ring
  rw [e, mul_add, mul_add]
  linarith

/-- `finalBound p ≥ 0`. -/
theorem finalBound_nonneg (p : ℕ) : 0 ≤ finalBound p := by
  have hM : 0 ≤ finalM p := by unfold finalM; have := Real.log_natCast_nonneg p; positivity
  have hκ : 0 ≤ finalKappa p := (Real.exp_pos _).le
  unfold finalBound
  positivity

/-- **The right side of `eq:finalineq` tends to `0`** (write-up: proof of
`prop:primefactors`, "This function tends to `0` when `p` tends to infinity, because
`M = 9 + 42 ln p` and because `κ` decreases faster than every power of `p`"). -/
theorem tendsto_finalBound : Tendsto finalBound atTop (𝓝 0) := by
  set K : ℝ := 77 * 3 ^ 19 * 513 ^ 18 + 39 * 3 ^ 19 * 513 ^ 19 * 8192 + 1 + 513 * 8192 + 2
  have hup : Tendsto (fun p : ℕ => K / Real.sqrt p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall finalBound_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  exact finalBound_le p hp

/-- **`eq:finalineq` fails for large `p`** (write-up: end of the proof of
`prop:primefactors`).  There is `P` such that
`finalBound p < (1 - 3/p)^{2p} - 6^{20}/20!` for all `p ≥ P`. -/
theorem exists_finalBound_lt :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
      finalBound p < (1 - 3 / (p : ℝ)) ^ (2 * p) - (6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) := by
  have h := (tendsto_one_sub_three_div_pow.sub_const
    ((6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ))).sub tendsto_finalBound
  have hpos : 0 < Real.exp (-6) - (6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) - 0 := by
    have := six_pow_twenty_div_factorial_lt_exp; linarith
  obtain ⟨P, hP⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds hpos))
  exact ⟨P, fun p hp => by have := hP p hp; linarith⟩

/-- **From `eq:expectation` to `eq:finalineq`** (write-up: proof of `prop:primefactors`,
"Inserting these bounds into `eq:expectation` and dividing by `n = qh`" and "Since
`1/N < 1/r = p^{-21}` and `M ≥ 1`").  Let `p ≥ 11`, `n = q h` with `q, h ≥ 1`, `N > p^{21}`,
`r = p^{21}`, `M = finalM p`, `κ = finalKappa p`,
`δ = 76 M^{18}/(r+1) + 39 M^{19} κ + 1/N` (this is `δ_{19}`), and let `H`, `T` be reals with
* `n(p-1) H + q T ≤ n(p-1) (1/2 + 2 p^{-3/2})` (`eq:expectation`, `T = ∑_i ℙ(T_i = 1)`),
* `H ≥ 1/2 - 1/(r+1) - M κ` (`prop:digits`(a)),
* `T ≥ h ((1 - 3/p)^{2p} - 6^{20}/20! - (2p+1)^{19} δ)` (`prop:digits`(c), summed over `i`).

Then `(1 - 3/p)^{2p} - 6^{20}/20! ≤ finalBound p`. -/
theorem le_finalBound_of_expectation {p n q h : ℕ} (hp : 11 ≤ p) (hn : n = q * h)
    (hq : 1 ≤ q) (hh : 1 ≤ h) {N H T : ℝ} (hN : (p : ℝ) ^ 21 < N)
    (hexp : (n : ℝ) * ((p : ℝ) - 1) * H + q * T ≤
      (n : ℝ) * ((p : ℝ) - 1) * (1 / 2 + 2 * (p : ℝ) ^ (-(3 / 2 : ℝ))))
    (hH : 1 / 2 - 1 / ((p : ℝ) ^ 21 + 1) - finalM p * finalKappa p ≤ H)
    (hT : (h : ℝ) * ((1 - 3 / (p : ℝ)) ^ (2 * p) - (6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) -
        (2 * (p : ℝ) + 1) ^ 19 * (76 * finalM p ^ 18 / ((p : ℝ) ^ 21 + 1) +
          39 * finalM p ^ 19 * finalKappa p + 1 / N)) ≤ T) :
    (1 - 3 / (p : ℝ)) ^ (2 * p) - (6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) ≤ finalBound p := by
  have hpR : (11 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hM : 1 ≤ finalM p := by
    unfold finalM; have := Real.log_natCast_nonneg p; linarith
  have hκ : 0 ≤ finalKappa p := (Real.exp_pos _).le
  set M := finalM p with hMdef
  set κ := finalKappa p with hκdef
  set A := (1 - 3 / (p : ℝ)) ^ (2 * p) - (6 : ℝ) ^ 20 / (Nat.factorial 20 : ℝ) with hA
  set δ := 76 * M ^ 18 / ((p : ℝ) ^ 21 + 1) + 39 * M ^ 19 * κ + 1 / N with hδ
  set X := 2 * (p : ℝ) ^ (-(3 / 2 : ℝ)) + 1 / ((p : ℝ) ^ 21 + 1) + M * κ with hX
  clear_value M κ A δ X
  have hr0 : (0 : ℝ) < (p : ℝ) ^ 21 := by positivity
  have hN0 : 0 < N := lt_trans hr0 hN
  have hqh : (n : ℝ) = q * h := by rw [hn]; push_cast; ring
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  -- `A - (2p+1)^{19} δ ≤ (p - 1) X`
  have key : A - (2 * (p : ℝ) + 1) ^ 19 * δ ≤ ((p : ℝ) - 1) * X := by
    have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ) * ((p : ℝ) - 1) := by rw [hqh]; positivity
    have h1 : (n : ℝ) * ((p : ℝ) - 1) * (1 / 2 - 1 / ((p : ℝ) ^ 21 + 1) - M * κ) ≤
        (n : ℝ) * ((p : ℝ) - 1) * H :=
      mul_le_mul_of_nonneg_left hH hn0
    have h2 : (q : ℝ) * ((h : ℝ) * (A - (2 * (p : ℝ) + 1) ^ 19 * δ)) ≤ q * T :=
      mul_le_mul_of_nonneg_left hT hq0.le
    have h3 : ((q : ℝ) * h) * (A - (2 * (p : ℝ) + 1) ^ 19 * δ) ≤
        ((q : ℝ) * h) * (((p : ℝ) - 1) * X) := by
      rw [hqh] at h1 hexp
      have : ((q : ℝ) * h) * (((p : ℝ) - 1) * X) =
          (q : ℝ) * h * ((p : ℝ) - 1) * (1 / 2 + 2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) -
            (q : ℝ) * h * ((p : ℝ) - 1) * (1 / 2 - 1 / ((p : ℝ) ^ 21 + 1) - M * κ) := by
        rw [hX]; ring
      rw [this]
      nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  -- `(2p+1)^{19} δ ≤ (3p)^{19} (77 M^{18}/p^{21} + 39 M^{19} κ)`
  have hδb : δ ≤ 77 * M ^ 18 / (p : ℝ) ^ 21 + 39 * M ^ 19 * κ := by
    have e1 : 76 * M ^ 18 / ((p : ℝ) ^ 21 + 1) ≤ 76 * M ^ 18 / (p : ℝ) ^ 21 :=
      div_le_div_of_nonneg_left (by positivity) hr0 (by linarith)
    have e2 : 1 / N ≤ M ^ 18 / (p : ℝ) ^ 21 := by
      rw [div_le_div_iff₀ hN0 hr0, one_mul]
      have : (1 : ℝ) ≤ M ^ 18 := one_le_pow₀ hM
      nlinarith
    have e3 : 77 * M ^ 18 / (p : ℝ) ^ 21 = 76 * M ^ 18 / (p : ℝ) ^ 21 + M ^ 18 / (p : ℝ) ^ 21 := by
      ring
    rw [hδ, e3]
    linarith
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have h2p : (2 * (p : ℝ) + 1) ^ 19 ≤ (3 * (p : ℝ)) ^ 19 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 19
  have hD : (2 * (p : ℝ) + 1) ^ 19 * δ ≤
      (3 * (p : ℝ)) ^ 19 * (77 * M ^ 18 / (p : ℝ) ^ 21 + 39 * M ^ 19 * κ) :=
    mul_le_mul h2p hδb hδ0 (by positivity)
  -- `(p - 1) X ≤ p (p^{-21} + M κ) + 2/√p`
  have hpow : (p : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / ((p : ℝ) * Real.sqrt p) := by
    rw [Real.rpow_neg hp0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hp0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hsq0 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hX1 : ((p : ℝ) - 1) * (2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 / Real.sqrt p := by
    rw [hpow]
    rw [show ((p : ℝ) - 1) * (2 * (1 / ((p : ℝ) * Real.sqrt p))) =
      2 / Real.sqrt p * (((p : ℝ) - 1) / p) by field_simp]
    have : ((p : ℝ) - 1) / p ≤ 1 := by rw [div_le_one hp0]; linarith
    have h0 : 0 ≤ 2 / Real.sqrt p := by positivity
    exact mul_le_of_le_one_right h0 this
  have hX2 : ((p : ℝ) - 1) * (1 / ((p : ℝ) ^ 21 + 1)) ≤ (p : ℝ) * (1 / (p : ℝ) ^ 21) := by
    have : 1 / ((p : ℝ) ^ 21 + 1) ≤ 1 / (p : ℝ) ^ 21 :=
      one_div_le_one_div_of_le hr0 (by linarith)
    have h0 : 0 ≤ 1 / ((p : ℝ) ^ 21 + 1) := by positivity
    exact mul_le_mul (by linarith) this h0 hp0.le
  have hX3 : ((p : ℝ) - 1) * (M * κ) ≤ (p : ℝ) * (M * κ) := by
    have : 0 ≤ M * κ := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) this
  have hXb : ((p : ℝ) - 1) * X ≤ (p : ℝ) * (1 / (p : ℝ) ^ 21 + M * κ) + 2 / Real.sqrt p := by
    calc ((p : ℝ) - 1) * X = ((p : ℝ) - 1) * (2 * (p : ℝ) ^ (-(3 / 2 : ℝ))) +
          ((p : ℝ) - 1) * (1 / ((p : ℝ) ^ 21 + 1)) + ((p : ℝ) - 1) * (M * κ) := by
          rw [hX]; ring
      _ ≤ 2 / Real.sqrt p + (p : ℝ) * (1 / (p : ℝ) ^ 21) + (p : ℝ) * (M * κ) := by
          linarith [hX1, hX2, hX3]
      _ = (p : ℝ) * (1 / (p : ℝ) ^ 21 + M * κ) + 2 / Real.sqrt p := by ring
  unfold finalBound
  rw [← hMdef, ← hκdef]
  linarith

end DembowskiOstrom
