module

public import PlanarDegreeBound.FiniteField.AlgebraicDegree
public import PlanarDegreeBound.Fourier.Transition

@[expose] public section

/-!
# Reduction of transition entries to polynomial coefficients

This module proves integrality and identifies transition residues with
interpolating-polynomial coefficients.
-/

namespace PlanarDegreeBound.Fourier

universe u v

/-- **Integrality of transition entries**: for a column exponent in `{0, …, q - 1}`,
every transition entry is integral. -/
theorem transition_integral
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (F : K → K) (rowExponent : ℕ) {columnExponent : ℕ}
    (hcolumn : PlanarDegreeBound.InExponentRange p n columnExponent) :
    A.integral (transitionEntry A F rowExponent columnExponent) := by
  classical
  unfold transitionEntry
  apply Arithmetic.integral_fintype_sum A hA
  intro x
  exact hA.integral_mul
    (Characters.multiplicativeCharacter_integral A hA rowExponent (F x))
    (Characters.multiplicativeDualCoefficient_integral A hA hcolumn x)

/-- **Residues of transition entries are coefficients**: the residue of a transition
entry is the corresponding coefficient of the interpolating polynomial of `F^row`. -/
theorem transition_residue_eq_coefficient
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    (F : K → K) (rowExponent : ℕ) {columnExponent : ℕ}
    (hcolumn : PlanarDegreeBound.InExponentRange p n columnExponent) :
    A.residue (transitionEntry A F rowExponent columnExponent) =
      (PlanarDegreeBound.interpolatingPolynomial
        (fun x : K ↦ F x ^ rowExponent)).coeff columnExponent := by
  classical
  have hcardEq : Fintype.card K = p ^ n := by
    simpa [PlanarDegreeBound.HasFieldOrder, PlanarDegreeBound.fieldOrder] using hcard
  have hdualIntegral (x : K) :
      A.integral
        (Characters.multiplicativeDualCoefficient A columnExponent x) :=
    Characters.multiplicativeDualCoefficient_integral A hA hcolumn x
  have htransitionResidue :
      A.residue (transitionEntry A F rowExponent columnExponent) =
        ∑ x : K, F x ^ rowExponent *
          A.residue
            (Characters.multiplicativeDualCoefficient A columnExponent x) := by
    unfold transitionEntry
    calc
      A.residue
          (∑ x : K,
            Characters.multiplicativeCharacter A rowExponent (F x) *
              Characters.multiplicativeDualCoefficient A columnExponent x) =
          ∑ x : K,
            A.residue
              (Characters.multiplicativeCharacter A rowExponent (F x) *
                Characters.multiplicativeDualCoefficient A columnExponent x) :=
            Arithmetic.residue_fintype_sum A hA _ (fun x ↦
              hA.integral_mul
                (Characters.multiplicativeCharacter_integral
                  A hA rowExponent (F x))
                (hdualIntegral x))
      _ = ∑ x : K, F x ^ rowExponent *
          A.residue
            (Characters.multiplicativeDualCoefficient A columnExponent x) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hA.residue_mul
              (Characters.multiplicativeCharacter_integral
                A hA rowExponent (F x))
              (hdualIntegral x),
              Characters.residue_multiplicativeCharacter A hA rowExponent (F x)]
  have horthogonality (i : ℕ) (hi : PlanarDegreeBound.InExponentRange p n i) :
      (∑ x : K, x ^ i *
          A.residue
            (Characters.multiplicativeDualCoefficient A columnExponent x)) =
        if i = columnExponent then 1 else 0 := by
    have hbasis := Characters.multiplicative_dual_basis
      A hA hcard hi hcolumn
    calc
      (∑ x : K, x ^ i *
          A.residue
            (Characters.multiplicativeDualCoefficient A columnExponent x)) =
          ∑ x : K,
            A.residue
              (Characters.multiplicativeCharacter A i x *
                Characters.multiplicativeDualCoefficient A columnExponent x) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [hA.residue_mul
              (Characters.multiplicativeCharacter_integral A hA i x)
              (hdualIntegral x),
              Characters.residue_multiplicativeCharacter A hA i x]
      _ = A.residue
          (∑ x : K,
            Characters.multiplicativeCharacter A i x *
              Characters.multiplicativeDualCoefficient A columnExponent x) :=
            (Arithmetic.residue_fintype_sum A hA _ (fun x ↦
              hA.integral_mul
                (Characters.multiplicativeCharacter_integral A hA i x)
                (hdualIntegral x))).symm
      _ = A.residue (if i = columnExponent then 1 else 0) := by rw [hbasis]
      _ = if i = columnExponent then 1 else 0 := by
            by_cases h : i = columnExponent
            · simp [h, hA.residue_one]
            · simp [h, hA.residue_zero]
  rw [htransitionResidue]
  calc
    (∑ x : K, F x ^ rowExponent *
        A.residue
          (Characters.multiplicativeDualCoefficient A columnExponent x)) =
        ∑ x : K,
          (∑ i ∈ Finset.range (Fintype.card K),
              (PlanarDegreeBound.interpolatingPolynomial
                (fun y : K ↦ F y ^ rowExponent)).coeff i * x ^ i) *
            A.residue
              (Characters.multiplicativeDualCoefficient A columnExponent x) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [← congrFun
            (PlanarDegreeBound.interpolatingPolynomial_as_power_sum
              (fun y : K ↦ F y ^ rowExponent)) x]
    _ = ∑ i ∈ Finset.range (Fintype.card K),
        (PlanarDegreeBound.interpolatingPolynomial
          (fun y : K ↦ F y ^ rowExponent)).coeff i *
          ∑ x : K, x ^ i *
            A.residue
              (Characters.multiplicativeDualCoefficient A columnExponent x) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = ∑ i ∈ Finset.range (Fintype.card K),
        (PlanarDegreeBound.interpolatingPolynomial
          (fun y : K ↦ F y ^ rowExponent)).coeff i *
          (if i = columnExponent then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [horthogonality i]
          have hi' : i < Fintype.card K := Finset.mem_range.mp hi
          change i ≤ Planar.exponentModulus p n
          rw [Planar.exponentModulus, ← hcardEq]
          omega
    _ = (PlanarDegreeBound.interpolatingPolynomial
        (fun y : K ↦ F y ^ rowExponent)).coeff columnExponent := by
          have hjlt : columnExponent < Fintype.card K := by
            have hjle := hcolumn
            change columnExponent ≤ p ^ n - 1 at hjle
            rw [← hcardEq] at hjle
            have hcardpos : 0 < Fintype.card K := Fintype.card_pos
            omega
          simp [hjlt]

end PlanarDegreeBound.Fourier
