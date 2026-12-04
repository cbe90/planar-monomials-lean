module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import DembowskiOstrom.Basic.Exponents
public import DembowskiOstrom.Basic.Arith

@[expose] public section

/-!
# Elementary estimates for the proof of `eq:goal`

Write-up: `overview.tex`, Section "Proof of the main theorem" (choice of `R₀`, the
estimates for `s`, `Λ^s`, `e/h` and `2W + eJ + 2`), and the choice of a minimal
counterexample.  The assembly is `noCounterexampleAt_of_large`
(`Main/NoCounterexample.lean`).
-/

namespace DembowskiOstrom

/-- **Minimal counterexamples exist** (write-up: `def:counterexample`, beginning of the
proof of `eq:goal`).  If there is a counterexample at `p`, there is a minimal one. -/
theorem exists_isMinimalCounterexample {p n : ℕ} {d : ZMod (p ^ n - 1)}
    (h : IsCounterexample p n d) : ∃ n' : ℕ, ∃ d' : ZMod (p ^ n' - 1),
      IsMinimalCounterexample p n' d' := by
  classical
  have hP : ∃ k : ℕ, ∃ d' : ZMod (p ^ k - 1), IsCounterexample p k d' := ⟨n, d, h⟩
  obtain ⟨d', hd'⟩ := Nat.find_spec hP
  exact ⟨Nat.find hP, d', hd', fun k hk d'' hc ↦ Nat.find_min hP hk ⟨d'', hc⟩⟩

/-- **`x = (x^{1/8})^8`** for `x ≥ 0` (write-up: proof of `eq:goal`). -/
theorem rpow_inv_eight_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (8⁻¹ : ℝ)) ^ 8 = x := by
  have := Real.rpow_inv_natCast_pow hx (n := 8) (by norm_num)
  exact_mod_cast this

/-- **The constant `R₀`** (write-up: proof of `eq:goal`).  For `ε > 0` there is `R₀`
such that `ln x + 2 ≤ (ε/2) x^{7/8}` for all `x ≥ R₀` (here `x^{7/8} = (x^{1/8})^7`).
Uses `ln x ≤ 8 x^{1/8}`. -/
theorem exists_log_add_two_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℕ, ∀ x : ℝ, (R₀ : ℝ) ≤ x → Real.log x + 2 ≤ ε / 2 * (x ^ (8⁻¹ : ℝ)) ^ 7 := by
  set a : ℝ := 20 / ε + 1 with ha
  have h20 : 0 < 20 / ε := by positivity
  have ha1 : 1 ≤ a := by linarith
  refine ⟨⌈a ^ 8⌉₊, fun x hx ↦ ?_⟩
  have hxa : a ^ 8 ≤ x := le_trans (Nat.le_ceil _) hx
  have hx0 : 0 ≤ x := le_trans (by positivity) hxa
  set y := x ^ (8⁻¹ : ℝ) with hy
  have hya : a ≤ y := by
    have h1 : (a ^ 8) ^ (8⁻¹ : ℝ) ≤ y := Real.rpow_le_rpow (by positivity) hxa (by norm_num)
    have h2 : (a ^ 8) ^ (8⁻¹ : ℝ) = a := by
      have := Real.pow_rpow_inv_natCast (by linarith : (0 : ℝ) ≤ a) (n := 8) (by norm_num)
      exact_mod_cast this
    rwa [h2] at h1
  have hy1 : 1 ≤ y := le_trans ha1 hya
  have hlog : Real.log x ≤ 8 * y := by
    have h := Real.log_le_rpow_div hx0 (by norm_num : (0 : ℝ) < 8⁻¹)
    rwa [div_inv_eq_mul, mul_comm, ← hy] at h
  have hy6 : y ≤ y ^ 6 := le_self_pow₀ hy1 (by norm_num)
  have hay : a * y ≤ y ^ 7 := by
    calc a * y ≤ y * y := mul_le_mul_of_nonneg_right hya (by linarith)
      _ ≤ y ^ 6 * y := mul_le_mul_of_nonneg_right hy6 (by linarith)
      _ = y ^ 7 := by ring
  have key : ε / 2 * (a * y) = (10 + ε / 2) * y := by
    rw [ha]
    field_simp
    ring
  have hεy : 0 ≤ ε / 2 * y := by positivity
  calc Real.log x + 2 ≤ 10 * y := by linarith
    _ ≤ (10 + ε / 2) * y := by linarith
    _ = ε / 2 * (a * y) := key.symm
    _ ≤ ε / 2 * y ^ 7 := mul_le_mul_of_nonneg_left hay (by positivity)

/-- **`ω(n) ln p ≤ ln rad(n)`** if every prime factor of `n` is at least `p` (write-up:
proof of `eq:goal`, "`ω(n) ≤ ln R / ln p`"). -/
theorem numPrimeFactors_mul_log_le_log_radical {p n : ℕ} (hp : 1 ≤ p)
    (h : ∀ ℓ ∈ n.primeFactors, p ≤ ℓ) :
    (numPrimeFactors n : ℝ) * Real.log p ≤ Real.log (radical n) := by
  have hpow : p ^ numPrimeFactors n ≤ radical n := by
    unfold numPrimeFactors radical
    exact Finset.pow_card_le_prod _ _ _ h
  have hpow' : (p : ℝ) ^ numPrimeFactors n ≤ (radical n : ℝ) := by exact_mod_cast hpow
  have hp0 : (0 : ℝ) < (p : ℝ) ^ numPrimeFactors n := pow_pos (by exact_mod_cast hp) _
  rw [← Real.log_pow]
  exact Real.log_le_log hp0 hpow'

/-- **`ω(m) ≤ m`** (write-up: proof of `eq:goal`, bound for `J`). -/
theorem numPrimeFactors_le_self (m : ℕ) : numPrimeFactors m ≤ m := by
  unfold numPrimeFactors
  calc m.primeFactors.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card fun q hq ↦ by
        have h := Nat.mem_primeFactors.mp hq
        exact Finset.mem_Icc.mpr ⟨h.1.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero h.2.2) h.2.1⟩
    _ = m := by simp

/-- **The bound for `s ln Λ`** (write-up: proof of `eq:goal`,
`s ln Λ ≤ ln R/16 + ln R/16`).  If `s ≤ 7 + C K + 2ω`, `K ≥ 1`, `ω ln p ≤ ln R`,
`16 (C + 7) ln Λ · K < ln R` and `32 ln Λ ≤ ln p`, then `s ln Λ ≤ ln R / 8`. -/
theorem mul_log_le_log_div_eight {s K ω C L lp lR : ℝ} (hs : s ≤ 7 + C * K + 2 * ω)
    (hK : 1 ≤ K) (hL : 0 ≤ L) (hω0 : 0 ≤ ω) (hω : ω * lp ≤ lR)
    (hβ : 16 * (C + 7) * L * K < lR) (hpL : 32 * L ≤ lp) : s * L ≤ lR / 8 := by
  have h1 : s * L ≤ (7 + C * K + 2 * ω) * L := mul_le_mul_of_nonneg_right hs hL
  have h2 : (7 + C * K) * L ≤ (C + 7) * K * L :=
    mul_le_mul_of_nonneg_right (by nlinarith) hL
  have h3 : 2 * ω * (32 * L) ≤ 2 * ω * lp := mul_le_mul_of_nonneg_left hpL (by linarith)
  nlinarith

/-- **`e (R^{1/8})^7 ≤ h`** (write-up: proof of `eq:goal`, `e/h ≤ R^{-7/8}`).  If
`e/h ≤ T/R`, `T ≤ y` and `R = y^8` with `y, h > 0`, then `e y^7 ≤ h`. -/
theorem mul_pow_seven_le_of_div_le {e h T R y : ℝ} (hh : 0 < h) (hy : 0 < y)
    (hR : R = y ^ 8) (heh : e / h ≤ T / R) (hT : T ≤ y) : e * y ^ 7 ≤ h := by
  have hR0 : 0 < R := by rw [hR]; positivity
  rw [div_le_div_iff₀ hh hR0, hR] at heh
  have h1 : e * y ^ 7 * y ≤ h * y := by nlinarith
  exact le_of_mul_le_mul_right h1 hy

/-- **The inequality `eq:criterion`** (write-up: proof of `eq:goal`, last display:
`2W + eJ + 2 ≤ ε₀ h`).  From `W ≤ h/Λ`, `Λ ≥ 4/ε₀`, `e ≥ 1`, `e y^7 ≤ h`, `J ≤ ln R`
and `ln R + 2 ≤ (ε₀/2) y^7`. -/
theorem two_mul_add_mul_add_two_le {W e J h Λ ε₀ y lR : ℝ} (hε₀ : 0 < ε₀)
    (hΛ : 4 / ε₀ ≤ Λ) (hΛ0 : 0 < Λ) (hh : 0 ≤ h) (hW : W ≤ h / Λ) (he : 1 ≤ e)
    (hey : e * y ^ 7 ≤ h) (hJ : J ≤ lR) (hR : lR + 2 ≤ ε₀ / 2 * y ^ 7) :
    2 * W + e * J + 2 ≤ ε₀ * h := by
  have h4 : 4 ≤ ε₀ * Λ := by
    rw [div_le_iff₀ hε₀] at hΛ
    linarith
  have h1 : h / Λ ≤ ε₀ * h / 4 := by
    rw [div_le_iff₀ hΛ0]
    nlinarith
  have h2 : e * J + 2 ≤ e * (lR + 2) := by nlinarith
  have h3 : e * (lR + 2) ≤ e * (ε₀ / 2 * y ^ 7) := mul_le_mul_of_nonneg_left hR (by linarith)
  have h5 : e * (ε₀ / 2 * y ^ 7) = ε₀ / 2 * (e * y ^ 7) := by ring
  have h6 : ε₀ / 2 * (e * y ^ 7) ≤ ε₀ / 2 * h := mul_le_mul_of_nonneg_left hey (by linarith)
  linarith

end DembowskiOstrom
