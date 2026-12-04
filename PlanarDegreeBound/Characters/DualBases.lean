module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PlanarDegreeBound.Characters.Additive
public import PlanarDegreeBound.Characters.MultiplicativeMonoid

@[expose] public section

/-!
# Explicit dual character bases

The formulas make the endpoint behavior explicit. In particular, the dual of
character `0` is `δ₀`, and the dual of character `q-1` has the additional
`-δ₀` term.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Characters

universe u v

noncomputable def additiveDualCoefficient
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (u x : K) : C :=
  (Fintype.card K : C)⁻¹ * additiveCharacter A (-u) x

noncomputable def multiplicativeDualCoefficient
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (j : ℕ) (x : K) : C := by
  classical
  exact
    if j = 0 then
      if x = 0 then 1 else 0
    else if x = 0 then
      if j = Planar.exponentModulus p n then -1 else 0
    else
      (Planar.exponentModulus p n : C)⁻¹ *
        multiplicativeCharacter A (inverseExponent p n j) x

/-- The exceptional zero-coordinate correction in the multiplicative dual. -/
noncomputable def multiplicativeDualCorrection
    {K : Type u} {C : Type v} [Zero K] [Field C]
    (p n j : ℕ) (x : K) : C := by
  classical
  exact if x = 0 ∧ j = Planar.exponentModulus p n then -1 else 0

theorem sum_multiplicativeDualCorrection
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [Field C] (j : ℕ) :
    ∑ x : K, multiplicativeDualCorrection (C := C) p n j x =
      if j = Planar.exponentModulus p n then -1 else 0 := by
  classical
  by_cases hjtop : j = Planar.exponentModulus p n
  · subst j
    simp [multiplicativeDualCorrection]
  · simp [multiplicativeDualCorrection, hjtop]

theorem multiplicativeDualCoefficient_eq_correction_add
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    {j : ℕ} (htop : 0 < Planar.exponentModulus p n)
    (hj : InExponentRange p n j) (hj0 : j ≠ 0) (x : K) :
    multiplicativeDualCoefficient A j x =
      multiplicativeDualCorrection p n j x +
        (Planar.exponentModulus p n : C)⁻¹ *
          (teichmullerMulChar A hA ^ inverseExponent p n j) x := by
  classical
  have hinvpos := inverseExponent_pos htop hj hj0
  by_cases hx : x = 0
  · subst x
    have hpowzero :
        (teichmullerMulChar A hA ^ inverseExponent p n j) (0 : K) = 0 := by
      rw [MulChar.pow_apply' _ hinvpos.ne', teichmullerMulChar_apply,
        hA.teichmuller_zero, zero_pow hinvpos.ne']
    by_cases hjtop : j = Planar.exponentModulus p n
    · subst j
      simp [multiplicativeDualCoefficient, multiplicativeDualCorrection,
        htop.ne', hpowzero]
    · simp [multiplicativeDualCoefficient, multiplicativeDualCorrection,
        hj0, hjtop, hpowzero]
  · simp [multiplicativeDualCoefficient, multiplicativeDualCorrection, hj0, hx,
      multiplicativeCharacter_eq_pow A hA hinvpos.ne' x]

/-- Every bounded multiplicative-dual coefficient is integral. -/
theorem multiplicativeDualCoefficient_integral
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    {j : ℕ} (hj : InExponentRange p n j) (x : K) :
    A.integral (multiplicativeDualCoefficient A j x) := by
  classical
  by_cases hj0 : j = 0
  · subst j
    by_cases hx : x = 0
    · simp only [multiplicativeDualCoefficient, ite_eq_left hx]
      exact hA.integral_one
    · simp only [multiplicativeDualCoefficient, ite_eq_right hx]
      exact hA.integral_zero
  · have htop : 0 < Planar.exponentModulus p n :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hj0) hj
    by_cases hx : x = 0
    · by_cases hjtop : j = Planar.exponentModulus p n
      · simp only [multiplicativeDualCoefficient, ite_eq_right hj0, ite_eq_left hx,
          ite_eq_left hjtop]
        exact Arithmetic.integral_neg_one A hA
      · simp only [multiplicativeDualCoefficient, ite_eq_right hj0, ite_eq_left hx,
          ite_eq_right hjtop]
        exact hA.integral_zero
    · simp only [multiplicativeDualCoefficient, ite_eq_right hj0, ite_eq_right hx]
      exact hA.integral_mul
        (Arithmetic.integral_exponentModulus_inv_of_pos A hA htop)
        (multiplicativeCharacter_integral A hA (inverseExponent p n j) x)

theorem additive_dual_basis
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (u v : K) :
    (v = u →
      ∑ x : K,
        additiveCharacter A v x * additiveDualCoefficient A u x = 1) ∧
    (v ≠ u →
      ∑ x : K,
        additiveCharacter A v x * additiveDualCoefficient A u x = 0) := by
  have hsum :
      (∑ x : K,
        additiveCharacter A v x * additiveDualCoefficient A u x) =
        (Fintype.card K : C)⁻¹ *
          ∑ x : K, additiveCharacter A (v + -u) x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    unfold additiveDualCoefficient additiveCharacter
    rw [hA.additive_add_index]
    ring
  have hcard : (Fintype.card K : C) ≠ 0 :=
    Arithmetic.cardCast_ne_zero A hA
  constructor
  · intro hv
    subst v
    rw [hsum, add_neg_cancel,
      (additive_orthogonality A hA 0).1 rfl]
    exact inv_mul_cancel₀ hcard
  · intro hv
    have hindex : v + -u ≠ 0 := by
      simpa [sub_eq_add_neg] using sub_ne_zero.mpr hv
    rw [hsum, (additive_orthogonality A hA (v + -u)).2 hindex,
      mul_zero]

/-- The additive dual matrix is also a right inverse.  This is the completeness
identity obtained from the square-matrix form of `additive_dual_basis`. -/
theorem additive_dual_basis_indices
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C] [DecidableEq K]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (x y : K) :
    ∑ uIndex : K,
      additiveDualCoefficient A uIndex x * additiveCharacter A uIndex y =
        if x = y then 1 else 0 := by
  classical
  let characterMatrix : Matrix K K C :=
    fun uIndex z ↦ additiveCharacter A uIndex z
  let dualMatrix : Matrix K K C :=
    fun z uIndex ↦ additiveDualCoefficient A uIndex z
  have hleft : characterMatrix * dualMatrix = 1 := by
    ext vIndex uIndex
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases h : vIndex = uIndex
    · simpa only [characterMatrix, dualMatrix, ite_eq_left h] using
        (additive_dual_basis A hA uIndex vIndex).1 h
    · simpa only [characterMatrix, dualMatrix, ite_eq_right h] using
        (additive_dual_basis A hA uIndex vIndex).2 h
  have hright : dualMatrix * characterMatrix = 1 :=
    mul_eq_one_symm hleft
  have hentry : (dualMatrix * characterMatrix) x y = (1 : Matrix K K C) x y := by
    rw [hright]
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  exact hentry

/-- Reconstruction of an arbitrary function from its additive-dual
coefficients. -/
theorem additive_reconstruction
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (f : K → C) (y : K) :
    ∑ uIndex : K,
      (∑ x : K, f x * additiveDualCoefficient A uIndex x) *
        additiveCharacter A uIndex y = f y := by
  classical
  calc
    (∑ uIndex : K,
        (∑ x : K, f x * additiveDualCoefficient A uIndex x) *
          additiveCharacter A uIndex y) =
        ∑ x : K, f x *
          ∑ uIndex : K,
            additiveDualCoefficient A uIndex x *
              additiveCharacter A uIndex y := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro uIndex _
          ring
    _ = ∑ x : K, f x * (if x = y then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [additive_dual_basis_indices A hA x y]
    _ = f y := by simp

/-- **Multiplicative dual basis**: the multiplicative dual coefficients are dual to the
multiplicative characters with exponents in `{0, …, q - 1}`. -/
theorem multiplicative_dual_basis
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {i j : ℕ} (hi : InExponentRange p n i)
    (hj : InExponentRange p n j) :
    ∑ x : K,
      multiplicativeCharacter A i x * multiplicativeDualCoefficient A j x =
        if i = j then 1 else 0 := by
  classical
  have hcardEq : Fintype.card K = p ^ n := by
    simpa [PlanarDegreeBound.HasFieldOrder, fieldOrder] using hcard
  have htop : 0 < Planar.exponentModulus p n := by
    rw [Planar.exponentModulus, ← hcardEq]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  have htopC : (Planar.exponentModulus p n : C) ≠ 0 :=
    Arithmetic.exponentModulusCast_ne_zero A hA hcard
  by_cases hj0 : j = 0
  · subst j
    by_cases hi0 : i = 0
    · subst i
      simp [multiplicativeDualCoefficient]
    · simp [multiplicativeDualCoefficient, hi0, multiplicativeCharacter,
        hA.teichmuller_zero, zero_pow hi0]
  by_cases hi0 : i = 0
  · subst i
    calc
      (∑ x : K,
          multiplicativeCharacter A 0 x * multiplicativeDualCoefficient A j x) =
          ∑ x : K, multiplicativeDualCoefficient A j x := by simp
      _ = ∑ x : K,
          (multiplicativeDualCorrection (C := C) p n j x +
            (Planar.exponentModulus p n : C)⁻¹ *
              (teichmullerMulChar A hA ^ inverseExponent p n j) x) := by
            apply Finset.sum_congr rfl
            intro x _
            exact multiplicativeDualCoefficient_eq_correction_add
              A hA htop hj hj0 x
      _ = (∑ x : K, multiplicativeDualCorrection (C := C) p n j x) +
          ∑ x : K, (Planar.exponentModulus p n : C)⁻¹ *
            (teichmullerMulChar A hA ^ inverseExponent p n j) x :=
            Finset.sum_add_distrib
      _ = (if j = Planar.exponentModulus p n then -1 else 0) +
          (Planar.exponentModulus p n : C)⁻¹ *
            ∑ x : K, (teichmullerMulChar A hA ^ inverseExponent p n j) x := by
            rw [sum_multiplicativeDualCorrection, Finset.mul_sum]
      _ = (if j = Planar.exponentModulus p n then -1 else 0) +
          (Planar.exponentModulus p n : C)⁻¹ *
            (if Planar.exponentModulus p n ∣ inverseExponent p n j then
              (Planar.exponentModulus p n : C) else 0) := by
            rw [sum_teichmullerMulChar_pow A hA hcard]
      _ = 0 := by
            simp only [exponentModulus_dvd_inverseExponent_iff htop hj hj0]
            by_cases hjtop : j = Planar.exponentModulus p n
            · simp [hjtop, htopC]
            · simp [hjtop]
      _ = if 0 = j then 1 else 0 := by simp [Ne.symm hj0]
  · have hinvpos := inverseExponent_pos htop hj hj0
    have hterm (x : K) :
        multiplicativeCharacter A i x * multiplicativeDualCoefficient A j x =
          (Planar.exponentModulus p n : C)⁻¹ *
            (teichmullerMulChar A hA ^ (i + inverseExponent p n j)) x := by
      rw [multiplicativeCharacter_eq_pow A hA hi0 x,
        multiplicativeDualCoefficient_eq_correction_add A hA htop hj hj0 x]
      by_cases hx : x = 0
      · subst x
        have hpowi : (teichmullerMulChar A hA ^ i) (0 : K) = 0 := by
          rw [MulChar.pow_apply' _ hi0, teichmullerMulChar_apply,
            hA.teichmuller_zero, zero_pow hi0]
        have hpowinv :
            (teichmullerMulChar A hA ^ inverseExponent p n j) (0 : K) = 0 := by
          rw [MulChar.pow_apply' _ hinvpos.ne', teichmullerMulChar_apply,
            hA.teichmuller_zero, zero_pow hinvpos.ne']
        have hsumpos : 0 < i + inverseExponent p n j :=
          Nat.add_pos_left (Nat.pos_of_ne_zero hi0) _
        have hpowsum :
            (teichmullerMulChar A hA ^ (i + inverseExponent p n j)) (0 : K) = 0 := by
          rw [MulChar.pow_apply' _ hsumpos.ne', teichmullerMulChar_apply,
            hA.teichmuller_zero, zero_pow hsumpos.ne']
        rw [hpowi, hpowinv, hpowsum]
        simp
      · rw [show multiplicativeDualCorrection (C := C) p n j x = 0 by
          simp [multiplicativeDualCorrection, hx]]
        rw [zero_add, pow_add, MulChar.mul_apply]
        ring
    calc
      (∑ x : K,
          multiplicativeCharacter A i x * multiplicativeDualCoefficient A j x) =
          ∑ x : K, (Planar.exponentModulus p n : C)⁻¹ *
            (teichmullerMulChar A hA ^ (i + inverseExponent p n j)) x := by
              apply Finset.sum_congr rfl
              intro x _
              exact hterm x
      _ = (Planar.exponentModulus p n : C)⁻¹ *
          ∑ x : K,
            (teichmullerMulChar A hA ^ (i + inverseExponent p n j)) x := by
              rw [Finset.mul_sum]
      _ = (Planar.exponentModulus p n : C)⁻¹ *
          (if Planar.exponentModulus p n ∣ i + inverseExponent p n j then
            (Planar.exponentModulus p n : C) else 0) := by
              rw [sum_teichmullerMulChar_pow A hA hcard]
      _ = if i = j then 1 else 0 := by
            simp only [exponentModulus_dvd_add_inverseExponent_iff htop hi hj hi0 hj0]
            by_cases hij : i = j
            · simp [hij, htopC]
            · simp [hij]

end PlanarDegreeBound.Characters
