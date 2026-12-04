module

public import PlanarDegreeBound.Characters.DualBases
public import PlanarDegreeBound.Fourier.Correlation

@[expose] public section

/-!
# Multiplicative transition and change-of-basis entries

The first exponent of `transitionEntry` is the row character (the power of
`F`); the second is the column character (the output monomial coefficient).
-/

open scoped BigOperators

namespace PlanarDegreeBound.Fourier

universe u v

noncomputable def transitionEntry
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (F : K → K)
    (rowExponent columnExponent : ℕ) : C :=
  ∑ x : K,
    Characters.multiplicativeCharacter A rowExponent (F x) *
      Characters.multiplicativeDualCoefficient A columnExponent x

/-- Entry of `ℱ ᵊ⁻¹`, with additive row and multiplicative column. -/
noncomputable def additiveFromMultiplicativeEntry
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (uIndex : K)
    (j : ℕ) : C :=
  ∑ x : K,
    Characters.additiveCharacter A uIndex x *
      Characters.multiplicativeDualCoefficient A j x

/-- Entry of `ᵊ ℱ⁻¹`, with multiplicative row and additive column. -/
noncomputable def multiplicativeFromAdditiveEntry
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (j : ℕ)
    (uIndex : K) : C :=
  ∑ x : K,
    Characters.multiplicativeCharacter A j x *
      Characters.additiveDualCoefficient A uIndex x

/-- **Change of basis**: a transition entry is the double sum, over the additive
characters, of the change-of-basis entries times the correlation entries.  The proof
reconstructs functions from their additive-dual coefficients, so the identity holds for
all natural exponents. -/
theorem change_of_basis_identity
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (F : K → K) (rowExponent columnExponent : ℕ) :
    transitionEntry A F rowExponent columnExponent =
      ∑ vIndex : K, ∑ uIndex : K,
        multiplicativeFromAdditiveEntry A rowExponent vIndex *
          correlationEntry A F vIndex uIndex *
            additiveFromMultiplicativeEntry A uIndex columnExponent := by
  classical
  have hcorrelation (vIndex uIndex : K) :
      correlationEntry A F vIndex uIndex =
        ∑ x : K,
          Characters.additiveCharacter A vIndex (F x) *
            Characters.additiveDualCoefficient A uIndex x := by
    unfold correlationEntry Characters.additiveDualCoefficient
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  have hinner (vIndex : K) :
      (∑ uIndex : K,
          correlationEntry A F vIndex uIndex *
            additiveFromMultiplicativeEntry A uIndex columnExponent) =
        ∑ x : K,
          Characters.additiveCharacter A vIndex (F x) *
            Characters.multiplicativeDualCoefficient A columnExponent x := by
    simp_rw [hcorrelation, additiveFromMultiplicativeEntry]
    calc
      (∑ uIndex : K,
          (∑ x : K,
              Characters.additiveCharacter A vIndex (F x) *
                Characters.additiveDualCoefficient A uIndex x) *
            ∑ y : K,
              Characters.additiveCharacter A uIndex y *
                Characters.multiplicativeDualCoefficient A columnExponent y) =
          ∑ y : K,
            (∑ uIndex : K,
                (∑ x : K,
                    Characters.additiveCharacter A vIndex (F x) *
                      Characters.additiveDualCoefficient A uIndex x) *
                  Characters.additiveCharacter A uIndex y) *
              Characters.multiplicativeDualCoefficient A columnExponent y := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro uIndex _
            ring
      _ = ∑ y : K,
          Characters.additiveCharacter A vIndex (F y) *
            Characters.multiplicativeDualCoefficient A columnExponent y := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Characters.additive_reconstruction A hA
              (fun x ↦ Characters.additiveCharacter A vIndex (F x)) y]
  unfold transitionEntry
  calc
    (∑ x : K,
        Characters.multiplicativeCharacter A rowExponent (F x) *
          Characters.multiplicativeDualCoefficient A columnExponent x) =
        ∑ x : K,
          (∑ vIndex : K,
              multiplicativeFromAdditiveEntry A rowExponent vIndex *
                Characters.additiveCharacter A vIndex (F x)) *
            Characters.multiplicativeDualCoefficient A columnExponent x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [show
            (∑ vIndex : K,
                multiplicativeFromAdditiveEntry A rowExponent vIndex *
                  Characters.additiveCharacter A vIndex (F x)) =
              Characters.multiplicativeCharacter A rowExponent (F x) by
                simpa only [multiplicativeFromAdditiveEntry] using
                  Characters.additive_reconstruction A hA
                    (fun y ↦ Characters.multiplicativeCharacter A rowExponent y) (F x)]
    _ = ∑ vIndex : K,
        multiplicativeFromAdditiveEntry A rowExponent vIndex *
          ∑ x : K,
            Characters.additiveCharacter A vIndex (F x) *
              Characters.multiplicativeDualCoefficient A columnExponent x := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro vIndex _
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = ∑ vIndex : K,
        multiplicativeFromAdditiveEntry A rowExponent vIndex *
          ∑ uIndex : K,
            correlationEntry A F vIndex uIndex *
              additiveFromMultiplicativeEntry A uIndex columnExponent := by
          apply Finset.sum_congr rfl
          intro vIndex _
          rw [hinner vIndex]
    _ = ∑ vIndex : K, ∑ uIndex : K,
        multiplicativeFromAdditiveEntry A rowExponent vIndex *
          correlationEntry A F vIndex uIndex *
            additiveFromMultiplicativeEntry A uIndex columnExponent := by
          apply Finset.sum_congr rfl
          intro vIndex _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro uIndex _
          ring

end PlanarDegreeBound.Fourier
