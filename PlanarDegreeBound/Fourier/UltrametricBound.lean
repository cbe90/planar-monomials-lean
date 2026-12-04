module

public import PlanarDegreeBound.Fourier.ChangeOfBasisValuation
public import PlanarDegreeBound.Fourier.CoefficientReduction

@[expose] public section

/-!
# Ultrametric transition bound and coefficient vanishing

The first theorem applies the nonarchimedean triangle inequality to the
explicit double change-of-basis sum. The second combines that lower bound with
coefficient reduction.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Fourier

universe u v

private lemma orderAtLeast_finset_sum
    {p n : ℕ} {K : Type u} {C : Type v} {ι : Type*}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (s : Finset ι) (f : ι → C) (z : ℤ)
    (hf : ∀ i ∈ s, Arithmetic.OrderAtLeast A (f i) z) :
    Arithmetic.OrderAtLeast A (∑ i ∈ s, f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hA.order_add
        (hf a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma orderAtLeast_fintype_sum
    {p n : ℕ} {K : Type u} {C : Type v} {ι : Type*}
    [Field K] [Fintype K] [CharP K p] [Field C] [Fintype ι]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (f : ι → C) (z : ℤ)
    (hf : ∀ i, Arithmetic.OrderAtLeast A (f i) z) :
    Arithmetic.OrderAtLeast A (∑ i, f i) z :=
  orderAtLeast_finset_sum A hA Finset.univ f z (fun i _ ↦ hf i)

private lemma correlationEntry_zero_row
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (F : K → K) {uIndex : K} (hu : uIndex ≠ 0) :
    correlationEntry A F 0 uIndex = 0 := by
  classical
  unfold correlationEntry
  have hsum :
      (∑ x : K,
        Characters.additiveCharacter A 0 (F x) *
          Characters.additiveCharacter A (-uIndex) x) = 0 := by
    calc
      (∑ x : K,
          Characters.additiveCharacter A 0 (F x) *
            Characters.additiveCharacter A (-uIndex) x) =
          ∑ x : K, Characters.additiveCharacter A (-uIndex) x := by
            apply Finset.sum_congr rfl
            intro x _
            simp [Characters.additiveCharacter, hA.additive_zero_index]
      _ = 0 :=
        (Characters.additive_orthogonality A hA (-uIndex)).2
          (neg_ne_zero.mpr hu)
  rw [hsum, mul_zero]

theorem planar_transition_lowerBound
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hstick : Arithmetic.ExactStickelberger A)
    (hn : 0 < n) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {F : K → K} (hF : Planar.IsPlanar F)
    {rowExponent columnExponent : ℕ}
    (hrow0 : rowExponent ≠ 0) (hcolumn0 : columnExponent ≠ 0)
    (hrow : PlanarDegreeBound.InExponentRange p n rowExponent)
    (hcolumn : PlanarDegreeBound.InExponentRange p n columnExponent) :
    Arithmetic.TwiceOrderAtLeast A
      (transitionEntry A F rowExponent columnExponent)
      (2 * ((Planar.digitWeight p columnExponent : ℕ) : ℤ) -
        2 * ((Planar.digitWeight p rowExponent : ℕ) : ℤ) -
        ((n * (p - 1) : ℕ) : ℤ)) := by
  let reference := correlationEntry A F (1 : K) (1 : K)
  have href := planar_correlation_twice_order A hA hcard hF
    (1 : K) (vIndex := (1 : K)) one_ne_zero
  have hrefOrder := href.2
  change 2 * A.order reference = -((n * (p - 1) : ℕ) : ℤ) at hrefOrder
  let b : ℤ :=
    -((Planar.digitWeight p rowExponent : ℕ) : ℤ) +
      A.order reference +
        ((Planar.digitWeight p columnExponent : ℕ) : ℤ)
  have htarget :
      2 * ((Planar.digitWeight p columnExponent : ℕ) : ℤ) -
          2 * ((Planar.digitWeight p rowExponent : ℕ) : ℤ) -
          ((n * (p - 1) : ℕ) : ℤ) = 2 * b := by
    dsimp [b]
    omega
  have hterm (vIndex uIndex : K) :
      Arithmetic.OrderAtLeast A
        (multiplicativeFromAdditiveEntry A rowExponent vIndex *
          correlationEntry A F vIndex uIndex *
            additiveFromMultiplicativeEntry A uIndex columnExponent) b := by
    by_cases hu : uIndex = 0
    · subst uIndex
      rw [trivialAdditive_changeEntry_zero A hA hcard hcolumn0 hcolumn]
      exact Or.inl (by simp)
    by_cases hv : vIndex = 0
    · subst vIndex
      rw [correlationEntry_zero_row A hA F hu]
      exact Or.inl (by simp)
    have hleft := multiplicativeFromAdditive_hasOrder
      A hA hstick hn hcard hv hrow0 hrow
    have hmiddle := planar_correlation_twice_order
      A hA hcard hF uIndex hv
    have hright := additiveFromMultiplicative_hasOrder
      A hA hstick hn hcard hu hcolumn0 hcolumn
    have hmiddleOrderRaw := hmiddle.2
    change 2 * A.order (correlationEntry A F vIndex uIndex) =
      -((n * (p - 1) : ℕ) : ℤ) at hmiddleOrderRaw
    have hmiddleOrder : A.order (correlationEntry A F vIndex uIndex) =
        A.order reference := by
      omega
    have hleftMiddle :
        multiplicativeFromAdditiveEntry A rowExponent vIndex *
          correlationEntry A F vIndex uIndex ≠ 0 :=
      mul_ne_zero hleft.1 hmiddle.1
    have hproduct :
        multiplicativeFromAdditiveEntry A rowExponent vIndex *
          correlationEntry A F vIndex uIndex *
            additiveFromMultiplicativeEntry A uIndex columnExponent ≠ 0 :=
      mul_ne_zero hleftMiddle hright.1
    right
    rw [hA.order_mul hleftMiddle hright.1,
      hA.order_mul hleft.1 hmiddle.1, hleft.2, hright.2, hmiddleOrder]
  rw [change_of_basis_identity A hA F rowExponent columnExponent]
  have hsum : Arithmetic.OrderAtLeast A
      (∑ vIndex : K, ∑ uIndex : K,
        multiplicativeFromAdditiveEntry A rowExponent vIndex *
          correlationEntry A F vIndex uIndex *
            additiveFromMultiplicativeEntry A uIndex columnExponent) b :=
    orderAtLeast_fintype_sum A hA _ b (fun vIndex ↦
      orderAtLeast_fintype_sum A hA _ b (fun uIndex ↦ hterm vIndex uIndex))
  rcases hsum with hzero | horder
  · exact Or.inl hzero
  · exact Or.inr (by omega)

theorem power_coefficient_weight_bound
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hstick : Arithmetic.ExactStickelberger A)
    (hn : 0 < n) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {F : K → K} (hF : Planar.IsPlanar F)
    {rowExponent columnExponent : ℕ}
    (hrow : PlanarDegreeBound.InExponentRange p n rowExponent)
    (hcolumn : PlanarDegreeBound.InExponentRange p n columnExponent)
    (hcoeff : PlanarDegreeBound.HasPowerCoefficient
      (fun x : K ↦ F x ^ rowExponent) columnExponent) :
    2 * Planar.digitWeight p columnExponent ≤
      2 * Planar.digitWeight p rowExponent + n * (p - 1) := by
  by_cases hcolumn0 : columnExponent = 0
  · subst columnExponent
    simp [Planar.digitWeight]
  by_cases hrow0 : rowExponent = 0
  · subst rowExponent
    have hdegree : PlanarDegreeBound.algebraicDegree p
        (fun x : K ↦ F x ^ 0) = 0 := by
      simpa [Planar.digitWeight] using
        (PlanarDegreeBound.algebraicDegree_monomial (K := K) p 0
          Fintype.card_pos)
    have hweight :=
      (PlanarDegreeBound.algebraicDegree_le_iff
        (p := p) (B := 0) (f := fun x : K ↦ F x ^ 0)).mp
        (by rw [hdegree]) columnExponent hcoeff
    have hweight0 : Planar.digitWeight p columnExponent = 0 := by
      omega
    omega
  have hintegral := transition_integral A hA F rowExponent hcolumn
  have hresidue : A.residue
      (transitionEntry A F rowExponent columnExponent) ≠ 0 := by
    rw [transition_residue_eq_coefficient A hA hcard F rowExponent hcolumn]
    exact hcoeff
  have horder : A.order (transitionEntry A F rowExponent columnExponent) = 0 :=
    Arithmetic.order_eq_zero_of_integral_of_residue_ne_zero
      A hA hintegral hresidue
  have hbound := planar_transition_lowerBound
    A hA hstick hn hcard hF hrow0 hcolumn0 hrow hcolumn
  rcases hbound with hzero | hlower
  · exfalso
    apply hresidue
    rw [hzero, hA.residue_zero]
  · rw [horder] at hlower
    have hz :
        2 * ((Planar.digitWeight p columnExponent : ℕ) : ℤ) ≤
          2 * ((Planar.digitWeight p rowExponent : ℕ) : ℤ) +
            ((n * (p - 1) : ℕ) : ℤ) := by
      omega
    exact_mod_cast hz

end PlanarDegreeBound.Fourier
