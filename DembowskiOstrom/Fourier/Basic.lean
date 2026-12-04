module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import DembowskiOstrom.Basic.CyclicPoly
public import DembowskiOstrom.Basic.CyclicPolyAPI
public import DembowskiOstrom.Basic.Configurations
public import DembowskiOstrom.Configurations.Heights

@[expose] public section

/-!
# The Fourier inequality: basic notions and the statement

Write-up: `fourier.tex`, Section "Statement of the inequality"
(`def:block`, `def:classA`, `eq:htx`, the quantity `E_T(y)`, the set `ℛ_n^+`, and the
statement of `thm:fourier`).

Modelling choices (used throughout `DembowskiOstrom/Fourier` and `DembowskiOstrom/Sparse`):

* `e(u) = exp(2πiũ)` for `u ∈ ℝ/ℤ` is `circleExp u`, defined through Mathlib's
  `AddCircle.toCircle`; `cos(2πu)` and `sin(2πu)` are `cosT u = Re e(u)` and
  `sinT u = Im e(u)`, exactly as in the write-up.
* `z/N ∈ ℝ/ℤ` for `z ∈ ℤ/Nℤ` is `divN p n z`; note `x(z)_g = p^g z/N`
  (`toConfig_eq_divN`).
* `E_T(y)` is `energy p n T y`.
* A "random element of a finite set" is a `FinDist α`: a finite support with
  nonnegative real weights summing to `1`; expectations are finite sums
  (`FinDist.expect`, valued in any real vector space, in practice `ℝ` or `ℂ`).
* `ℛ_n^+` is `{A | A.IsNonneg}`; for `Ξ ∈ ℛ_n^+` the sum of the coefficients is
  `l1Norm Ξ`.
* Sums over `ℤ/nℤ` need `[NeZero n]` (i.e. `n ≥ 1`).
* The statement of `thm:fourier` is the `Prop` `IsFourierConstant C₀ E₀`; the theorem
  `exists_fourierConstant` (in `Fourier/Proof.lean`) says such constants exist.
-/

namespace DembowskiOstrom

open CyclicPoly

/-! ### The character `e(u)` -/

/-- `e(u) = exp(2πiũ)` for `u ∈ ℝ/ℤ` (write-up: `sec:fourierstatement`, after `eq:htx`;
`sec:measures`).  Defined through `AddCircle.toCircle`. -/
noncomputable def circleExp (u : UnitAddCircle) : ℂ :=
  (AddCircle.toCircle u : ℂ)

/-- `cos(2πu) = Re e(u)` for `u ∈ ℝ/ℤ`. -/
noncomputable def cosT (u : UnitAddCircle) : ℝ :=
  (circleExp u).re

/-- `sin(2πu) = Im e(u)` for `u ∈ ℝ/ℤ`. -/
noncomputable def sinT (u : UnitAddCircle) : ℝ :=
  (circleExp u).im

theorem circleExp_add (u v : UnitAddCircle) :
    circleExp (u + v) = circleExp u * circleExp v := by
  simp [circleExp, AddCircle.toCircle_add]

theorem circleExp_zero : circleExp 0 = 1 := by
  simp [circleExp]

/-- `e(t mod 1) = exp(2πit)`. -/
theorem circleExp_coe (t : ℝ) :
    circleExp (t : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * t) := by
  simp only [circleExp, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  push_cast
  ring_nf

/-- `|e(u)| = 1`. -/
theorem norm_circleExp (u : UnitAddCircle) : ‖circleExp u‖ = 1 := by
  simp [circleExp]

/-- `e(-u) = conj e(u)`. -/
theorem circleExp_neg (u : UnitAddCircle) :
    circleExp (-u) = (starRingEnd ℂ) (circleExp u) := by
  rw [circleExp, circleExp, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

/-- `e(h u) = e(u)^h`. -/
theorem circleExp_zsmul (h : ℤ) (u : UnitAddCircle) :
    circleExp (h • u) = circleExp u ^ h := by
  simp [circleExp, AddCircle.toCircle_zsmul]

/-! ### Residue classes modulo `N` as points of `ℝ/ℤ` -/

/-- `z/N ∈ ℝ/ℤ`: the class of `⟨z⟩/N` (write-up: `sec:fourierstatement`).  For
`N = p^n - 1 ≥ 1` the map `z ↦ z/N` is a group homomorphism (`divN_add`). -/
noncomputable def divN (p n : ℕ) (z : ZMod (p ^ n - 1)) : UnitAddCircle :=
  (((z.val : ℝ) / ((p ^ n - 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)

/-- `z/N = x(z)_0`. -/
theorem divN_eq_toConfig_zero (p n : ℕ) (z : ZMod (p ^ n - 1)) :
    divN p n z = toConfig p n z 0 := by
  simp [divN, toConfig]

/-- `z ↦ z/N` is additive (from `toConfig_add`, `lem:cyclic`(a)). -/
theorem divN_add {p n : ℕ} (hp : 2 ≤ p) [NeZero n] (z z' : ZMod (p ^ n - 1)) :
    divN p n (z + z') = divN p n z + divN p n z' := by
  rw [divN_eq_toConfig_zero, divN_eq_toConfig_zero, divN_eq_toConfig_zero, toConfig_add hp]
  rfl

/-- `z ↦ z/N` as an additive homomorphism. -/
noncomputable def divNHom {p n : ℕ} (hp : 2 ≤ p) [NeZero n] :
    ZMod (p ^ n - 1) →+ UnitAddCircle :=
  AddMonoidHom.mk' (divN p n) (divN_add hp)

/-- `(h z)/N = h · (z/N)` for integers `h`. -/
theorem divN_intCast_mul {p n : ℕ} (hp : 2 ≤ p) [NeZero n] (h : ℤ) (z : ZMod (p ^ n - 1)) :
    divN p n ((h : ZMod (p ^ n - 1)) * z) = h • divN p n z := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (divNHom hp) h z

/-- `x(z)_g = p^g z / N` (write-up: `sec:fourierstatement`, display before `eq:htx`; from
`frac_toConfig`). -/
theorem toConfig_eq_divN {p n : ℕ} (hp : 2 ≤ p) [NeZero n] (z : ZMod (p ^ n - 1))
    (g : ZMod n) : toConfig p n z g = divN p n ((p : ZMod (p ^ n - 1)) ^ g.val * z) := by
  have h1 : ((frac (toConfig p n z g) : ℝ) : UnitAddCircle) = toConfig p n z g := by
    simp [frac]
  rw [← h1, frac_toConfig hp z g]
  rfl

/-- **Height as an average** (write-up: `eq:htx`):
`ht(z) = n⁻¹ ∑_g {x(z)_g}`; this is `familyHeight_toConfig` (`lem:heights`(d)). -/
theorem height_eq_average_frac {p n : ℕ} [NeZero n] (hp : 2 ≤ p) (z : ZMod (p ^ n - 1)) :
    height p n z = (∑ g : ZMod n, frac (toConfig p n z g)) / n := by
  rw [← familyHeight_toConfig hp z, familyHeight, ZMod.card]

/-! ### The quantity `E_T(y)` -/

/-- `E_T(y) = ∑_{g ∈ ℤ/nℤ} min(1, T² ‖x(y)_g‖²)` (write-up: `sec:fourierstatement`, also
`sec:sparse` of `overview.tex`). -/
noncomputable def energy (p n : ℕ) [NeZero n] (T : ℝ) (y : ZMod (p ^ n - 1)) : ℝ :=
  ∑ g : ZMod n, min 1 (T ^ 2 * ‖toConfig p n y g‖ ^ 2)

/-- `0 ≤ E_T(y)` (write-up: after the definition of `E_T`). -/
theorem energy_nonneg (p n : ℕ) [NeZero n] (T : ℝ) (y : ZMod (p ^ n - 1)) :
    0 ≤ energy p n T y :=
  Finset.sum_nonneg fun _ _ => le_min zero_le_one (by positivity)

/-- `E_T(y) ≤ n` (write-up: after the definition of `E_T`). -/
theorem energy_le (p n : ℕ) [NeZero n] (T : ℝ) (y : ZMod (p ^ n - 1)) :
    energy p n T y ≤ n := by
  refine (Finset.sum_le_sum fun g _ => min_le_left _ _).trans ?_
  simp [ZMod.card]

/-- `E_T(y)` is monotone in `T ≥ 0`. -/
theorem energy_mono (p n : ℕ) [NeZero n] {T T' : ℝ} (hT : 0 ≤ T) (hTT' : T ≤ T')
    (y : ZMod (p ^ n - 1)) : energy p n T y ≤ energy p n T' y := by
  refine Finset.sum_le_sum fun g _ => min_le_min_left _ ?_
  gcongr

/-! ### Nonnegative elements, block decompositions and the classes `𝒜(B)` -/

/-- `A ∈ ℛ_n^+`: all coefficients of `A` are nonnegative (write-up:
`sec:fourierstatement`).  For such `A`, `l1Norm A` is the sum of the coefficients. -/
def CyclicPoly.IsNonneg {n : ℕ} (A : CyclicPoly n) : Prop :=
  ∀ a, 0 ≤ A.coeff a

/-- A block decomposition of `z` of type `(s, D)` (write-up: `def:block`):
`z = ∑_{b < len} c_b p^{j_b}` in `ℤ/Nℤ` with `len ≤ s`, `c_b ≠ 0`, `k_b > 0`,
`|c_b| < p^{k_b}` and `∑_b k_b ≤ D`.  Here `c = coeff`, `j = place`, `k = size`,
and `p^{j_b}` is `p ^ (j_b).val`. -/
structure BlockDecomposition (p n s D : ℕ) (z : ZMod (p ^ n - 1)) where
  /-- The number `s'` of blocks. -/
  len : ℕ
  len_le : len ≤ s
  /-- The integers `c_b`. -/
  coeff : Fin len → ℤ
  /-- The places `j_b ∈ ℤ/nℤ`. -/
  place : Fin len → ZMod n
  /-- The numbers of digits `k_b`. -/
  size : Fin len → ℕ
  coeff_ne_zero : ∀ b, coeff b ≠ 0
  size_pos : ∀ b, 0 < size b
  abs_coeff_lt : ∀ b, |coeff b| < (p : ℤ) ^ size b
  sum_size_le : ∑ b, size b ≤ D
  eq_sum : z = ∑ b, (coeff b : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ (place b).val

/-- `z` has a block decomposition of type `(s, D)` (write-up: `def:block`). -/
def HasBlockDecomposition (p n s D : ℕ) (z : ZMod (p ^ n - 1)) : Prop :=
  Nonempty (BlockDecomposition p n s D z)

/-- `𝒜(B)`: the elements `h X^a + W` of `ℛ_n` with `|h| ≤ B` and `‖W‖₁ ≤ 6`
(write-up: `def:classA`). -/
def classA (n : ℕ) (B : ℝ) : Set (CyclicPoly n) :=
  {A | ∃ h : ℤ, |(h : ℝ)| ≤ B ∧ ∃ a : ZMod n, ∃ W : CyclicPoly n,
    l1Norm W ≤ 6 ∧ A = monomial a h + W}

/-- A monomial has at most one term. -/
theorem numTerms_monomial_le (a : ZMod n) (c : ℤ) : numTerms (monomial a c) ≤ 1 := by
  unfold numTerms monomial
  rw [AddMonoidAlgebra.coeff_single]
  exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

/-- `|(c : ℝ)| = natAbs c`. -/
theorem abs_intCast_eq_natAbs (c : ℤ) : |(c : ℝ)| = (c.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- Every element of `𝒜(B)` has at most `7` terms (write-up: after
`def:classA`). -/
theorem numTerms_le_seven_of_mem_classA {n : ℕ} {B : ℝ} {A : CyclicPoly n}
    (hA : A ∈ classA n B) : numTerms A ≤ 7 := by
  obtain ⟨h, -, a, W, hW, rfl⟩ := hA
  have h1 := numTerms_monomial_le a h
  have h2 := numTerms_add_le (monomial a h) W
  have h3 := numTerms_le_l1Norm W
  omega

/-- The coefficients of an element of `𝒜(B)` have absolute value at most
`B + 6`. -/
theorem abs_coeff_le_of_mem_classA {n : ℕ} {B : ℝ} {A : CyclicPoly n}
    (hA : A ∈ classA n B) (a : ZMod n) : |(A.coeff a : ℝ)| ≤ B + 6 := by
  obtain ⟨h, hh, b, W, hW, rfl⟩ := hA
  have h1 : |((monomial b h).coeff a : ℝ)| ≤ |(h : ℝ)| := by
    unfold monomial
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  have h2 : |(W.coeff a : ℝ)| ≤ 6 := by
    have := natAbs_coeff_le_l1Norm W a
    rw [abs_intCast_eq_natAbs]
    exact_mod_cast this.trans hW
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (h1.trans hh) h2)

/-- `‖A‖₁ ≤ B + 6` for `A ∈ 𝒜(B)`. -/
theorem l1Norm_le_of_mem_classA {n : ℕ} {B : ℝ} {A : CyclicPoly n}
    (hA : A ∈ classA n B) : (l1Norm A : ℝ) ≤ B + 6 := by
  obtain ⟨h, hh, b, W, hW, rfl⟩ := hA
  have h1 := l1Norm_add_le (monomial b h) W
  rw [l1Norm_monomial] at h1
  have h1' : (l1Norm (monomial b h + W) : ℝ) ≤ (h.natAbs : ℝ) + (l1Norm W : ℝ) := by
    exact_mod_cast h1
  rw [← abs_intCast_eq_natAbs] at h1'
  have hW' : (l1Norm W : ℝ) ≤ 6 := by exact_mod_cast hW
  linarith

/-- `𝒜(B) ⊆ 𝒜(B')` for `B ≤ B'`. -/
theorem classA_mono {n : ℕ} {B B' : ℝ} (h : B ≤ B') : classA n B ⊆ classA n B' := by
  rintro A ⟨k, hk, a, W, hW, rfl⟩
  exact ⟨k, hk.trans h, a, W, hW, rfl⟩

/-- `𝒜(B)` is finite (write-up: `sec:minima`, before `prop:smallE`). -/
theorem classA_finite (n : ℕ) [NeZero n] (B : ℝ) : (classA n B).Finite := by
  let e : CyclicPoly n ≃ (ZMod n → ℤ) :=
    AddMonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite
  have hS : {W : CyclicPoly n | l1Norm W ≤ 6}.Finite := by
    have hpi : (Set.pi Set.univ fun _ : ZMod n => Set.Icc (-6 : ℤ) 6).Finite :=
      Set.Finite.pi fun _ => Set.finite_Icc _ _
    refine (hpi.preimage e.injective.injOn).subset ?_
    intro W hW
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro a
    have h1 := natAbs_coeff_le_l1Norm W a
    have hW' : l1Norm W ≤ 6 := hW
    have h2 : e W a = W.coeff a := rfl
    rw [h2]
    omega
  have hH : (Set.Icc (-⌈B⌉) ⌈B⌉ : Set ℤ).Finite := Set.finite_Icc _ _
  refine ((hH.prod (Set.finite_univ.prod hS)).image
    fun x : ℤ × ZMod n × CyclicPoly n => monomial x.2.1 x.1 + x.2.2).subset ?_
  rintro A ⟨h, hh, a, W, hW, rfl⟩
  refine ⟨(h, a, W), ⟨?_, Set.mem_univ _, hW⟩, rfl⟩
  rw [abs_le] at hh
  have hc := Int.le_ceil B
  have h1 : ((-h : ℤ) : ℝ) ≤ (⌈B⌉ : ℝ) := by push_cast; linarith
  have h2 : ((h : ℤ) : ℝ) ≤ (⌈B⌉ : ℝ) := by linarith
  have h1' : -h ≤ ⌈B⌉ := by exact_mod_cast h1
  have h2' : h ≤ ⌈B⌉ := by exact_mod_cast h2
  exact ⟨by omega, h2'⟩

/-! ### Random elements of finite sets -/

/-- A random element of a finite subset of `α` (write-up: `sec:measures`): a finite set
`supp` with nonnegative real weights `wt` summing to `1` over `supp`. -/
structure FinDist (α : Type*) where
  /-- The finite set of possible values. -/
  supp : Finset α
  /-- The probabilities `ℙ(Ξ = a)`. -/
  wt : α → ℝ
  wt_nonneg : ∀ a ∈ supp, 0 ≤ wt a
  sum_wt : ∑ a ∈ supp, wt a = 1

/-- The expectation `𝔼 f(Ξ) = ∑_a ℙ(Ξ = a) f(a)`, for `f` valued in a real vector space
(in practice `ℝ` or `ℂ`). -/
def FinDist.expect {α M : Type*} [AddCommMonoid M] [Module ℝ M] (X : FinDist α)
    (f : α → M) : M :=
  ∑ a ∈ X.supp, X.wt a • f a

/-! ### The statement of the Fourier inequality -/

/-- **The Fourier inequality for the constants `C₀`, `E₀`** (write-up: `thm:fourier`).
For every prime `p ≥ 11`, every `n ≥ 1`, every `d ∈ ℤ/Nℤ` satisfying (A3), every real
`T ≥ p` and every `A ∈ ℛ_n` with `E = E_T(dA(p)) ≥ E₀`; for all `s, D ∈ ℕ` such that
`ν A(p)` has a block decomposition of type `(s, D)` for `1 ≤ ν ≤ ⌈4T⌉`; and for every
random element `Ξ` of a finite subset of `ℛ_n^+` such that, with `Y₀ = d Ξ(p)`,
`|𝔼 e(A'(p) Y₀/N)| ≤ E^{-4}` for all `A' ∈ 𝒜(⌈E⌉)` with `A'(p) ≠ 0`
(`eq:smallcoeff`): with `γ = 𝔼‖Ξ‖₁ / (n(p-1))`,
`√E ≤ C₀ (D + s E^{1/3}/(p-1) + E^{4/3} (γ + 1/(n(p-1))))` (`eq:fourier`).
The quantities `E` and `γ` are introduced as variables with defining equations. -/
def IsFourierConstant (C₀ E₀ : ℝ) : Prop :=
  ∀ (p n : ℕ) [NeZero n], p.Prime → 11 ≤ p →
    ∀ d : ZMod (p ^ n - 1), SatisfiesA3 p n d →
    ∀ T : ℝ, (p : ℝ) ≤ T → ∀ A : CyclicPoly n,
    ∀ E : ℝ, E = energy p n T (d * evalAtP p n A) → E₀ ≤ E →
    ∀ s D : ℕ, (∀ ν : ℕ, 1 ≤ ν → ν ≤ ⌈4 * T⌉₊ →
      HasBlockDecomposition p n s D ((ν : ZMod (p ^ n - 1)) * evalAtP p n A)) →
    ∀ Ξ : FinDist (CyclicPoly n), (∀ X ∈ Ξ.supp, X.IsNonneg) →
    (∀ A' ∈ classA n (⌈E⌉₊ : ℝ), evalAtP p n A' ≠ 0 →
      ‖Ξ.expect (fun X => circleExp (divN p n (evalAtP p n A' * (d * evalAtP p n X))))‖ ≤
        (E ^ 4)⁻¹) →
    ∀ γ : ℝ, γ = Ξ.expect (fun X => (l1Norm X : ℝ)) / ((n : ℝ) * ((p : ℝ) - 1)) →
    Real.sqrt E ≤ C₀ * ((D : ℝ) + (s : ℝ) * E ^ ((1 : ℝ) / 3) / ((p : ℝ) - 1) +
      E ^ ((4 : ℝ) / 3) * (γ + 1 / ((n : ℝ) * ((p : ℝ) - 1))))

end DembowskiOstrom
