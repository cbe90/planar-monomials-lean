module

public import DembowskiOstrom.PrimeFactors.ClassR
public import DembowskiOstrom.Configurations.DigitsCyclic

@[expose] public section

/-!
# Random elements with small Fourier coefficients: the standing data

Write-up: `primefactors.tex`, Section "Random elements with small Fourier coefficients"
(`sec:equidistribution`): the data `k, r, κ, Y` fixed after `lem:arc`, the condition
`eq:kappa`, the number `M = 9 + 2 ln r`, and the numbers `δ_j` of `prop:digits`.

Modelling choices.

* A random element `Y` of `ℤ/Nℤ` is a function `Y : α → ℤ/Nℤ` of the value of a random
  element `Ξ : FinDist α` of a finite set (as `Y₀` in `FourierSetup`, `Fourier/Setup.lean`).
  In the application (proof of `prop:primefactors`) `α = ℛ_n` and `Y = d Ξ(p)`.
* `ℙ(Ξ ∈ P)` is `FinDist.prob Ξ P`, the expectation of the indicator function of `P`.
  Expectations are `FinDist.expect`; a few basic rules for them are proved here.
* The digit `Y_i` of `⟨Y⟩` at the place `i ∈ ℤ/nℤ` is `residueDigit p n Y i`.
* The standing data are bundled in `DigitsSetup p n α`.  The standing assumption "`p ≥ 11`
  is a prime" of the chapter is weakened to `p ≥ 11` (primality is not used in this
  section); `n ≥ 1` is supplied as `[NeZero n]` where needed.
-/

namespace DembowskiOstrom

open CyclicPoly

/-! ### Probabilities and expectations for `FinDist` -/

namespace FinDist

variable {α : Type*}

open Classical in
/-- `ℙ(P)`: the probability that the value of the random element `X` has the property `P`,
i.e. the expectation of the indicator function of `P` (write-up: `sec:measures`). -/
noncomputable def prob (X : FinDist α) (P : α → Prop) : ℝ :=
  X.expect fun a => if P a then (1 : ℝ) else 0

/-- Linearity of the expectation: sums. -/
theorem expect_add (X : FinDist α) (f g : α → ℝ) :
    X.expect (fun a => f a + g a) = X.expect f + X.expect g := by
  simp only [FinDist.expect, smul_add, Finset.sum_add_distrib]

/-- Linearity of the expectation: constant factors. -/
theorem expect_const_mul (X : FinDist α) (c : ℝ) (f : α → ℝ) :
    X.expect (fun a => c * f a) = c * X.expect f := by
  simp only [FinDist.expect, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Linearity of the expectation: finite sums. -/
theorem expect_sum {ι : Type*} (X : FinDist α) (s : Finset ι) (f : ι → α → ℝ) :
    X.expect (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, X.expect (f i) := by
  simp only [FinDist.expect, Finset.smul_sum]
  exact Finset.sum_comm

/-- The expectation of a constant. -/
theorem expect_const (X : FinDist α) (c : ℝ) : X.expect (fun _ => c) = c := by
  simp only [FinDist.expect, ← Finset.sum_smul, X.sum_wt, one_smul]

/-- Monotonicity of the expectation. -/
theorem expect_mono (X : FinDist α) {f g : α → ℝ} (h : ∀ a ∈ X.supp, f a ≤ g a) :
    X.expect f ≤ X.expect g :=
  Finset.sum_le_sum fun a ha => smul_le_smul_of_nonneg_left (h a ha) (X.wt_nonneg a ha)

/-- The expectation of a real function, viewed in `ℂ`. -/
theorem expect_ofReal (X : FinDist α) (f : α → ℝ) :
    X.expect (fun a => ((f a : ℝ) : ℂ)) = ((X.expect f : ℝ) : ℂ) := by
  simp only [FinDist.expect, Complex.ofReal_sum, Complex.real_smul, smul_eq_mul,
    Complex.ofReal_mul]

/-- `0 ≤ ℙ(P)`. -/
theorem prob_nonneg (X : FinDist α) (P : α → Prop) : 0 ≤ X.prob P := by
  classical
  have h := X.expect_mono (f := fun _ => (0 : ℝ)) (g := fun a => if P a then (1 : ℝ) else 0)
    (fun a _ => by split_ifs <;> norm_num)
  rw [expect_const] at h
  simpa [prob] using h

/-- `ℙ(P) ≤ 1`. -/
theorem prob_le_one (X : FinDist α) (P : α → Prop) : X.prob P ≤ 1 := by
  classical
  have h := X.expect_mono (f := fun a => if P a then (1 : ℝ) else 0) (g := fun _ => (1 : ℝ))
    (fun a _ => by split_ifs <;> norm_num)
  rw [expect_const] at h
  simpa [prob] using h

end FinDist

/-! ### The standing data of `sec:equidistribution` -/

/-- **The standing data of `sec:equidistribution`** (write-up: primefactors.tex, after the
proof of `lem:arc`): integers `k, r ≥ 1` with `r < N`, a real `κ ≥ 0`, and a random element
`Y` of `ℤ/Nℤ` (a function of the value of `Xi`) with
`|𝔼 e(A(p) Y / N)| ≤ κ` for all `A ∈ ℛ_n^*(k, r)` (`eq:kappa`). -/
structure DigitsSetup (p n : ℕ) (α : Type*) where
  /-- The bound `k` for the number of terms. -/
  k : ℕ
  /-- The bound `r` for the coefficients (and the degree of the trigonometric
  polynomials). -/
  r : ℕ
  /-- The bound `κ` for the Fourier coefficients. -/
  κ : ℝ
  /-- The underlying random element of a finite set. -/
  Xi : FinDist α
  /-- The random element `Y` of `ℤ/Nℤ`, as a function of the value of `Xi`. -/
  Y : α → ZMod (p ^ n - 1)
  eleven_le : 11 ≤ p
  one_le_k : 1 ≤ k
  one_le_r : 1 ≤ r
  r_lt : r < p ^ n - 1
  κ_nonneg : 0 ≤ κ
  /-- The condition `eq:kappa`. -/
  norm_expect_le : ∀ A ∈ classRStar p n k r,
    ‖Xi.expect (fun X => circleExp (divN p n (evalAtP p n A * Y X)))‖ ≤ κ

namespace DigitsSetup

variable {p n : ℕ} {α : Type*} (S : DigitsSetup p n α)

/-- `M = 9 + 2 ln r` (write-up: `sec:equidistribution`, after `eq:kappa`). -/
noncomputable def M : ℝ := 9 + 2 * Real.log S.r

/-- `δ_j = 4j M^{j-1}/(r+1) + (2j+1) M^j κ + 1/N` (write-up: `prop:digits`). -/
noncomputable def δ (j : ℕ) : ℝ :=
  4 * j * S.M ^ (j - 1) / ((S.r : ℝ) + 1) + (2 * j + 1) * S.M ^ j * S.κ +
    1 / ((p ^ n - 1 : ℕ) : ℝ)

/-- `M ≥ 9`, in particular `M ≥ 1`. -/
theorem nine_le_M : 9 ≤ S.M := by
  have h : (1 : ℝ) ≤ S.r := by exact_mod_cast S.one_le_r
  have := Real.log_nonneg h
  unfold M
  linarith

end DigitsSetup

end DembowskiOstrom
