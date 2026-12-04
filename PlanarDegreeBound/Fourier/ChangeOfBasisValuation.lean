module

public import PlanarDegreeBound.Arithmetic.Stickelberger
public import PlanarDegreeBound.Fourier.Transition

@[expose] public section

/-!
# Valuations of the change-of-basis entries

This module proves the valuations for the explicit additive and multiplicative
change-of-basis entries. Orders are scaled by `p - 1`, so the displayed values are
`s_p(j)` and `-s_p(j)`.  The exceptional multiplicative endpoint is
evaluated directly as `-q / (q - 1)`.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Fourier

universe u v

private lemma additiveFromMultiplicativeEntry_formula
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    {uIndex : K} {j : ℕ} (hj0 : j ≠ 0)
    (hj : PlanarDegreeBound.InExponentRange p n j) :
    additiveFromMultiplicativeEntry A uIndex j =
      (if j = Planar.exponentModulus p n then -1 else 0) -
        (Planar.exponentModulus p n : C)⁻¹ *
          Arithmetic.inverseCharacterGaussSum A uIndex j := by
  classical
  have htop : 0 < Planar.exponentModulus p n := by
    have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    exact lt_of_lt_of_le hjpos hj
  unfold additiveFromMultiplicativeEntry
  simp_rw [Characters.multiplicativeDualCoefficient_eq_correction_add
    A hA htop hj hj0]
  simp_rw [mul_add]
  rw [Finset.sum_add_distrib]
  have hcorrection :
      (∑ x : K, Characters.additiveCharacter A uIndex x *
        Characters.multiplicativeDualCorrection (C := C) p n j x) =
        if j = Planar.exponentModulus p n then -1 else 0 := by
    by_cases hjtop : j = Planar.exponentModulus p n
    · subst j
      simp [Characters.multiplicativeDualCorrection,
        Characters.additiveCharacter, hA.additive_zero_argument]
    · simp [Characters.multiplicativeDualCorrection, hjtop]
  rw [hcorrection]
  have hgauss :
      Arithmetic.inverseCharacterGaussSum A uIndex j =
        -∑ x : K,
          (Characters.teichmullerMulChar A hA ^
              PlanarDegreeBound.inverseExponent p n j) x *
            Characters.additiveCharacter A uIndex x := by
    unfold Arithmetic.inverseCharacterGaussSum
    rw [Arithmetic.gaussSum_eq_neg_mathlibGaussSum A hA uIndex
      (PlanarDegreeBound.inverseExponent p n j)]
    rfl
  have hsum :
      (∑ x : K, Characters.additiveCharacter A uIndex x *
        ((Planar.exponentModulus p n : C)⁻¹ *
          (Characters.teichmullerMulChar A hA ^
            PlanarDegreeBound.inverseExponent p n j) x)) =
        (Planar.exponentModulus p n : C)⁻¹ *
          ∑ x : K,
            (Characters.teichmullerMulChar A hA ^
              PlanarDegreeBound.inverseExponent p n j) x *
              Characters.additiveCharacter A uIndex x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsum, hgauss]
  ring

theorem additiveFromMultiplicative_hasOrder
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hstick : Arithmetic.ExactStickelberger A)
    (hn : 0 < n) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {uIndex : K} {j : ℕ} (hu : uIndex ≠ 0)
    (hj0 : j ≠ 0) (hj : PlanarDegreeBound.InExponentRange p n j) :
    Arithmetic.HasOrder A (additiveFromMultiplicativeEntry A uIndex j)
      (Planar.digitWeight p j) := by
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have htop : 0 < Planar.exponentModulus p n :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hj0) hj
  have htopC : (Planar.exponentModulus p n : C) ≠ 0 :=
    Arithmetic.exponentModulusCast_ne_zero_of_pos A hA htop
  have htopOrder :
      A.order (Planar.exponentModulus p n : C) = 0 := by
    apply Arithmetic.order_eq_zero_of_integral_of_residue_ne_zero A hA
    · exact Arithmetic.integral_natCast A hA _
    · rw [Arithmetic.residue_exponentModulus_of_pos A hA htop]
      exact neg_ne_zero.mpr one_ne_zero
  rw [additiveFromMultiplicativeEntry_formula A hA hj0 hj]
  by_cases hjtop : j = Planar.exponentModulus p n
  · subst j
    rw [ite_eq_left rfl,
      Arithmetic.inverseCharacterGaussSum_top_eq_one A hA hcard htop hu]
    have htopCard :
        Planar.exponentModulus p n + 1 = Fintype.card K := by
      have hcardEq : Fintype.card K = p ^ n := by
        simpa [PlanarDegreeBound.HasFieldOrder,
          PlanarDegreeBound.fieldOrder] using hcard
      calc
        Planar.exponentModulus p n + 1 =
            p ^ n := by
          unfold Planar.exponentModulus at htop ⊢
          omega
        _ = Fintype.card K := by
          exact hcardEq.symm
    have hcardCast : (Fintype.card K : C) =
        (Planar.exponentModulus p n : C) + 1 := by
      simpa using congrArg (fun m : ℕ ↦ (m : C)) htopCard.symm
    have hentry :
        (-1 : C) - (Planar.exponentModulus p n : C)⁻¹ * 1 =
          -(Fintype.card K : C) *
            (Planar.exponentModulus p n : C)⁻¹ := by
      rw [hcardCast]
      field_simp
      ring
    rw [hentry]
    have hcardC : (Fintype.card K : C) ≠ 0 :=
      Arithmetic.cardCast_ne_zero A hA
    have hnegCard : -(Fintype.card K : C) ≠ 0 := neg_ne_zero.mpr hcardC
    have hinvTop : (Planar.exponentModulus p n : C)⁻¹ ≠ 0 :=
      inv_ne_zero htopC
    refine ⟨mul_ne_zero hnegCard hinvTop, ?_⟩
    rw [hA.order_mul hnegCard hinvTop,
      Arithmetic.order_neg A hA hcardC, Arithmetic.order_cardCast A hA hcard,
      hA.order_inv htopC, htopOrder, neg_zero, add_zero,
      PlanarDegreeBound.digitWeight_exponentModulus hn]
  · rw [ite_eq_right hjtop, zero_sub]
    have hg := hstick uIndex j hu hj
    rw [ite_eq_right hjtop] at hg
    have hinvTop : (Planar.exponentModulus p n : C)⁻¹ ≠ 0 :=
      inv_ne_zero htopC
    have hprod :
        (Planar.exponentModulus p n : C)⁻¹ *
          Arithmetic.inverseCharacterGaussSum A uIndex j ≠ 0 :=
      mul_ne_zero hinvTop hg.1
    refine ⟨neg_ne_zero.mpr hprod, ?_⟩
    rw [Arithmetic.order_neg A hA hprod,
      hA.order_mul hinvTop hg.1, hA.order_inv htopC,
      htopOrder, neg_zero, zero_add, hg.2]

theorem trivialAdditive_changeEntry_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {j : ℕ} (hj0 : j ≠ 0)
    (hj : PlanarDegreeBound.InExponentRange p n j) :
    additiveFromMultiplicativeEntry A 0 j = 0 := by
  have hbasis := Characters.multiplicative_dual_basis
    A hA hcard (i := 0) (j := j) (by simp [PlanarDegreeBound.InExponentRange]) hj
  simpa [additiveFromMultiplicativeEntry, Characters.additiveCharacter,
    hA.additive_zero_index, hj0, Ne.symm hj0] using hbasis

private lemma inverseExponent_involutive
    {p n j : ℕ} (htop : 0 < Planar.exponentModulus p n)
    (hj : PlanarDegreeBound.InExponentRange p n j) (hj0 : j ≠ 0) :
    PlanarDegreeBound.inverseExponent p n
      (PlanarDegreeBound.inverseExponent p n j) = j := by
  by_cases hjtop : j = Planar.exponentModulus p n
  · subst j
    simp [PlanarDegreeBound.inverseExponent, htop.ne']
  · have hjlt : j < Planar.exponentModulus p n :=
      lt_of_le_of_ne hj hjtop
    have hinv0 : Planar.exponentModulus p n - j ≠ 0 := by omega
    have hinvtop : Planar.exponentModulus p n - j ≠
        Planar.exponentModulus p n := by omega
    simp [PlanarDegreeBound.inverseExponent, hj0, hjtop, hinv0, hinvtop]
    omega

private lemma inverseExponent_mem
    {p n j : ℕ} (hj0 : j ≠ 0) :
    PlanarDegreeBound.InExponentRange p n
      (PlanarDegreeBound.inverseExponent p n j) := by
  unfold PlanarDegreeBound.InExponentRange PlanarDegreeBound.inverseExponent
  rw [ite_eq_right hj0]
  split_ifs
  · exact le_rfl
  · exact Nat.sub_le _ _

private lemma multiplicativeFromAdditiveEntry_formula
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    {uIndex : K} {j : ℕ} (hj0 : j ≠ 0) :
    multiplicativeFromAdditiveEntry A j uIndex =
      -((Fintype.card K : C)⁻¹ * Arithmetic.gaussSum A (-uIndex) j) := by
  classical
  unfold multiplicativeFromAdditiveEntry Characters.additiveDualCoefficient
  simp_rw [Characters.multiplicativeCharacter_eq_pow A hA hj0]
  have hsum :
      (∑ x : K,
        (Characters.teichmullerMulChar A hA ^ j) x *
          ((Fintype.card K : C)⁻¹ *
            Characters.additiveCharacter A (-uIndex) x)) =
        (Fintype.card K : C)⁻¹ *
          ∑ x : K,
            (Characters.teichmullerMulChar A hA ^ j) x *
              Characters.additiveCharacter A (-uIndex) x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsum, Arithmetic.gaussSum_eq_neg_mathlibGaussSum A hA (-uIndex) j]
  unfold _root_.gaussSum
  simp only [Characters.additiveCharacterHom_apply]
  ring

theorem multiplicativeFromAdditive_hasOrder
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hstick : Arithmetic.ExactStickelberger A)
    (hn : 0 < n) (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {uIndex : K} {j : ℕ} (hu : uIndex ≠ 0)
    (hj0 : j ≠ 0) (hj : PlanarDegreeBound.InExponentRange p n j) :
    Arithmetic.HasOrder A (multiplicativeFromAdditiveEntry A j uIndex)
      (-((Planar.digitWeight p j : ℕ) : ℤ)) := by
  let : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have htop : 0 < Planar.exponentModulus p n :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero hj0) hj
  have hnegU : -uIndex ≠ 0 := neg_ne_zero.mpr hu
  have hcardC : (Fintype.card K : C) ≠ 0 :=
    Arithmetic.cardCast_ne_zero A hA
  have hinvCard : (Fintype.card K : C)⁻¹ ≠ 0 := inv_ne_zero hcardC
  rw [multiplicativeFromAdditiveEntry_formula A hA hj0]
  by_cases hjtop : j = Planar.exponentModulus p n
  · subst j
    have hg := hstick (-uIndex) (Planar.exponentModulus p n)
      hnegU (by exact le_rfl)
    rw [ite_eq_left rfl] at hg
    change Arithmetic.HasOrder A
      (Arithmetic.gaussSum A (-uIndex)
        (PlanarDegreeBound.inverseExponent p n
          (Planar.exponentModulus p n))) 0 at hg
    rw [show PlanarDegreeBound.inverseExponent p n
        (Planar.exponentModulus p n) =
          Planar.exponentModulus p n by
      simp [PlanarDegreeBound.inverseExponent, htop.ne']] at hg
    have hprod : (Fintype.card K : C)⁻¹ *
        Arithmetic.gaussSum A (-uIndex)
          (Planar.exponentModulus p n) ≠ 0 :=
      mul_ne_zero hinvCard hg.1
    refine ⟨neg_ne_zero.mpr hprod, ?_⟩
    rw [Arithmetic.order_neg A hA hprod,
      hA.order_mul hinvCard hg.1, hA.order_inv hcardC,
      Arithmetic.order_cardCast A hA hcard, hg.2,
      PlanarDegreeBound.digitWeight_exponentModulus hn]
    ring
  · let k := PlanarDegreeBound.inverseExponent p n j
    have hk0 : k ≠ 0 :=
      (PlanarDegreeBound.inverseExponent_pos htop hj hj0).ne'
    have hk : PlanarDegreeBound.InExponentRange p n k :=
      inverseExponent_mem hj0
    have hktop : k ≠ Planar.exponentModulus p n := by
      intro h
      have hdiv : Planar.exponentModulus p n ∣ k := h ▸ dvd_refl _
      exact hjtop ((PlanarDegreeBound.exponentModulus_dvd_inverseExponent_iff
        htop hj hj0).mp hdiv)
    have hinvol : PlanarDegreeBound.inverseExponent p n k = j :=
      inverseExponent_involutive htop hj hj0
    have hg := hstick (-uIndex) k hnegU hk
    rw [ite_eq_right hktop] at hg
    change Arithmetic.HasOrder A
      (Arithmetic.gaussSum A (-uIndex)
        (PlanarDegreeBound.inverseExponent p n k))
      (Planar.digitWeight p k) at hg
    rw [hinvol] at hg
    have hprod : (Fintype.card K : C)⁻¹ *
        Arithmetic.gaussSum A (-uIndex) j ≠ 0 :=
      mul_ne_zero hinvCard hg.1
    refine ⟨neg_ne_zero.mpr hprod, ?_⟩
    have hweight₁ := PlanarDegreeBound.digitWeight_inverseExponent
      (p := p) (n := n) (j := j) hn hj hj0 hjtop
    change Planar.digitWeight p k =
      n * (p - 1) - Planar.digitWeight p j at hweight₁
    have hweight₂ := PlanarDegreeBound.digitWeight_inverseExponent
      (p := p) (n := n) (j := k) hn hk hk0 hktop
    rw [hinvol] at hweight₂
    have hweightSum : Planar.digitWeight p k +
        Planar.digitWeight p j = n * (p - 1) := by
      omega
    have hweightSumZ := congrArg (fun m : ℕ ↦ (m : ℤ)) hweightSum
    push_cast at hweightSumZ
    rw [Arithmetic.order_neg A hA hprod,
      hA.order_mul hinvCard hg.1, hA.order_inv hcardC,
      Arithmetic.order_cardCast A hA hcard, hg.2]
    omega

end PlanarDegreeBound.Fourier
