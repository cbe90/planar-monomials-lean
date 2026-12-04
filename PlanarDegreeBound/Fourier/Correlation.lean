module

public import PlanarDegreeBound.Characters.DualBases
public import PlanarDegreeBound.FiniteField.Basic

@[expose] public section

/-!
# Additive correlation entries and planarity

The main computation expands the product of a correlation entry with its conjugate,
changes variables, and uses the bijectivity of the derivatives of a planar function and
the orthogonality of additive characters.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Fourier

universe u v

noncomputable def correlationEntry
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (F : K → K)
    (vIndex uIndex : K) : C :=
  (Fintype.card K : C)⁻¹ *
    ∑ x : K,
      Characters.additiveCharacter A vIndex (F x) *
        Characters.additiveCharacter A (-uIndex) x

/-- Conjugating a correlation entry negates both additive-character indices. -/
theorem conjugate_correlationEntry
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (F : K → K) (vIndex uIndex : K) :
    A.conjugate (correlationEntry A F vIndex uIndex) =
      (Fintype.card K : C)⁻¹ *
        ∑ x : K,
          Characters.additiveCharacter A (-vIndex) (F x) *
            Characters.additiveCharacter A uIndex x := by
  classical
  unfold correlationEntry
  rw [map_mul, map_inv₀, map_natCast, map_sum]
  apply congrArg ((Fintype.card K : C)⁻¹ * ·)
  apply Finset.sum_congr rfl
  intro x _
  unfold Characters.additiveCharacter
  rw [map_mul, hA.conjugate_additive, hA.conjugate_additive, neg_neg]

/-- Pointwise change of variables used in the planar correlation calculation. -/
theorem correlation_summand_shift
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (F : K → K) (uIndex vIndex a x : K) :
    (Characters.additiveCharacter A (-vIndex) (F x) *
        Characters.additiveCharacter A uIndex x) *
      (Characters.additiveCharacter A vIndex (F (x + a)) *
        Characters.additiveCharacter A (-uIndex) (x + a)) =
      Characters.additiveCharacter A vIndex
          (PlanarDegreeBound.normalizedDerivative F a x) *
        Characters.additiveCharacter A vIndex (F a) *
          Characters.additiveCharacter A (-uIndex) a := by
  have hvcombine :
      Characters.additiveCharacter A (-vIndex) (F x) *
          Characters.additiveCharacter A vIndex (F (x + a)) =
        Characters.additiveCharacter A vIndex (F (x + a) - F x) := by
    rw [Characters.additiveCharacter_neg_index_eq_neg_argument A hA]
    unfold Characters.additiveCharacter
    rw [← hA.additive_add_argument]
    congr 1
    ring
  have hucombine :
      Characters.additiveCharacter A uIndex x *
          Characters.additiveCharacter A (-uIndex) (x + a) =
        Characters.additiveCharacter A (-uIndex) a := by
    unfold Characters.additiveCharacter
    rw [hA.additive_add_argument]
    have hinverse :
        A.additiveCharacter uIndex x * A.additiveCharacter (-uIndex) x = 1 := by
      rw [← hA.additive_add_index, add_neg_cancel, hA.additive_zero_index]
    calc
      A.additiveCharacter uIndex x *
          (A.additiveCharacter (-uIndex) x * A.additiveCharacter (-uIndex) a) =
          (A.additiveCharacter uIndex x * A.additiveCharacter (-uIndex) x) *
            A.additiveCharacter (-uIndex) a := by ring
      _ = A.additiveCharacter (-uIndex) a := by rw [hinverse, one_mul]
  have hvnormalize :
      Characters.additiveCharacter A vIndex (F (x + a) - F x) =
        Characters.additiveCharacter A vIndex
            (PlanarDegreeBound.normalizedDerivative F a x) *
          Characters.additiveCharacter A vIndex (F a) := by
    unfold Characters.additiveCharacter
    rw [← hA.additive_add_argument]
    congr 1
    unfold PlanarDegreeBound.normalizedDerivative
    ring
  calc
    (Characters.additiveCharacter A (-vIndex) (F x) *
        Characters.additiveCharacter A uIndex x) *
      (Characters.additiveCharacter A vIndex (F (x + a)) *
        Characters.additiveCharacter A (-uIndex) (x + a)) =
        (Characters.additiveCharacter A (-vIndex) (F x) *
          Characters.additiveCharacter A vIndex (F (x + a))) *
        (Characters.additiveCharacter A uIndex x *
          Characters.additiveCharacter A (-uIndex) (x + a)) := by ring
    _ = Characters.additiveCharacter A vIndex (F (x + a) - F x) *
        Characters.additiveCharacter A (-uIndex) a := by
          rw [hvcombine, hucombine]
    _ = Characters.additiveCharacter A vIndex
          (PlanarDegreeBound.normalizedDerivative F a x) *
        Characters.additiveCharacter A vIndex (F a) *
          Characters.additiveCharacter A (-uIndex) a := by rw [hvnormalize]

/-- **Absolute value of a correlation entry**: for planar `F` and a nontrivial row
character `vIndex`, a correlation entry times its conjugate is `|K|⁻¹`. -/
theorem planar_correlation_product
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    {F : K → K} (hF : Planar.IsPlanar F)
    (uIndex : K) {vIndex : K} (hv : vIndex ≠ 0) :
    A.conjugate (correlationEntry A F vIndex uIndex) *
        correlationEntry A F vIndex uIndex =
      (Fintype.card K : C)⁻¹ := by
  classical
  have hderivativeSum {a : K} (ha : a ≠ 0) :
      (∑ x : K,
          Characters.additiveCharacter A vIndex
            (PlanarDegreeBound.normalizedDerivative F a x)) = 0 := by
    calc
      (∑ x : K,
          Characters.additiveCharacter A vIndex
            (PlanarDegreeBound.normalizedDerivative F a x)) =
          ∑ z : K, Characters.additiveCharacter A vIndex z :=
            (hF a ha).sum_comp
              (fun z ↦ Characters.additiveCharacter A vIndex z)
      _ = 0 := (Characters.additive_orthogonality A hA vIndex).2 hv
  have hshift (a : K) :
      (∑ x : K,
          (Characters.additiveCharacter A (-vIndex) (F x) *
              Characters.additiveCharacter A uIndex x) *
            (Characters.additiveCharacter A vIndex (F (x + a)) *
              Characters.additiveCharacter A (-uIndex) (x + a))) =
        if a = 0 then (Fintype.card K : C) else 0 := by
    by_cases ha : a = 0
    · subst a
      rw [ite_eq_left rfl]
      simp only [add_zero]
      calc
        (∑ x : K,
            (Characters.additiveCharacter A (-vIndex) (F x) *
                Characters.additiveCharacter A uIndex x) *
              (Characters.additiveCharacter A vIndex (F x) *
                Characters.additiveCharacter A (-uIndex) x)) =
            ∑ _x : K, (1 : C) := by
              apply Finset.sum_congr rfl
              intro x _
              have hvone :
                  Characters.additiveCharacter A (-vIndex) (F x) *
                    Characters.additiveCharacter A vIndex (F x) = 1 := by
                unfold Characters.additiveCharacter
                rw [← hA.additive_add_index, neg_add_cancel,
                  hA.additive_zero_index]
              have huone :
                  Characters.additiveCharacter A uIndex x *
                    Characters.additiveCharacter A (-uIndex) x = 1 := by
                unfold Characters.additiveCharacter
                rw [← hA.additive_add_index, add_neg_cancel,
                  hA.additive_zero_index]
              calc
                (Characters.additiveCharacter A (-vIndex) (F x) *
                    Characters.additiveCharacter A uIndex x) *
                  (Characters.additiveCharacter A vIndex (F x) *
                    Characters.additiveCharacter A (-uIndex) x) =
                    (Characters.additiveCharacter A (-vIndex) (F x) *
                      Characters.additiveCharacter A vIndex (F x)) *
                    (Characters.additiveCharacter A uIndex x *
                      Characters.additiveCharacter A (-uIndex) x) := by ring
                _ = 1 := by rw [hvone, huone, one_mul]
        _ = (Fintype.card K : C) := by simp
    · rw [ite_eq_right ha]
      calc
        (∑ x : K,
            (Characters.additiveCharacter A (-vIndex) (F x) *
                Characters.additiveCharacter A uIndex x) *
              (Characters.additiveCharacter A vIndex (F (x + a)) *
                Characters.additiveCharacter A (-uIndex) (x + a))) =
            ∑ x : K,
              Characters.additiveCharacter A vIndex
                  (PlanarDegreeBound.normalizedDerivative F a x) *
                Characters.additiveCharacter A vIndex (F a) *
                  Characters.additiveCharacter A (-uIndex) a := by
              apply Finset.sum_congr rfl
              intro x _
              exact correlation_summand_shift A hA F uIndex vIndex a x
        _ = (Characters.additiveCharacter A vIndex (F a) *
              Characters.additiveCharacter A (-uIndex) a) *
            ∑ x : K,
              Characters.additiveCharacter A vIndex
                (PlanarDegreeBound.normalizedDerivative F a x) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              ring
        _ = 0 := by rw [hderivativeSum ha, mul_zero]
  let pairEquiv : K × K ≃ K × K := {
    toFun z := (z.2, z.2 + z.1)
    invFun z := (z.2 - z.1, z.1)
    left_inv z := by rcases z with ⟨a, x⟩; simp
    right_inv z := by rcases z with ⟨x, y⟩; simp
  }
  have hreindex :
      (∑ x : K, ∑ y : K,
          (Characters.additiveCharacter A (-vIndex) (F x) *
              Characters.additiveCharacter A uIndex x) *
            (Characters.additiveCharacter A vIndex (F y) *
              Characters.additiveCharacter A (-uIndex) y)) =
        ∑ a : K, ∑ x : K,
          (Characters.additiveCharacter A (-vIndex) (F x) *
              Characters.additiveCharacter A uIndex x) *
            (Characters.additiveCharacter A vIndex (F (x + a)) *
              Characters.additiveCharacter A (-uIndex) (x + a)) := by
    let summand : K × K → C := fun z ↦
      (Characters.additiveCharacter A (-vIndex) (F z.1) *
          Characters.additiveCharacter A uIndex z.1) *
        (Characters.additiveCharacter A vIndex (F z.2) *
          Characters.additiveCharacter A (-uIndex) z.2)
    calc
      (∑ x : K, ∑ y : K,
          (Characters.additiveCharacter A (-vIndex) (F x) *
              Characters.additiveCharacter A uIndex x) *
            (Characters.additiveCharacter A vIndex (F y) *
              Characters.additiveCharacter A (-uIndex) y)) =
          ∑ z : K × K, summand z := by rw [Fintype.sum_prod_type]
      _ = ∑ z : K × K, summand (pairEquiv z) :=
        (pairEquiv.sum_comp summand).symm
      _ = ∑ a : K, ∑ x : K, summand (pairEquiv (a, x)) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ a : K, ∑ x : K,
          (Characters.additiveCharacter A (-vIndex) (F x) *
              Characters.additiveCharacter A uIndex x) *
            (Characters.additiveCharacter A vIndex (F (x + a)) *
              Characters.additiveCharacter A (-uIndex) (x + a)) := by rfl
  have hraw :
      (∑ x : K,
          Characters.additiveCharacter A (-vIndex) (F x) *
            Characters.additiveCharacter A uIndex x) *
        (∑ y : K,
          Characters.additiveCharacter A vIndex (F y) *
            Characters.additiveCharacter A (-uIndex) y) =
        (Fintype.card K : C) := by
    calc
      (∑ x : K,
          Characters.additiveCharacter A (-vIndex) (F x) *
            Characters.additiveCharacter A uIndex x) *
        (∑ y : K,
          Characters.additiveCharacter A vIndex (F y) *
            Characters.additiveCharacter A (-uIndex) y) =
          ∑ x : K, ∑ y : K,
            (Characters.additiveCharacter A (-vIndex) (F x) *
                Characters.additiveCharacter A uIndex x) *
              (Characters.additiveCharacter A vIndex (F y) *
                Characters.additiveCharacter A (-uIndex) y) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.mul_sum]
      _ = ∑ a : K, ∑ x : K,
          (Characters.additiveCharacter A (-vIndex) (F x) *
              Characters.additiveCharacter A uIndex x) *
            (Characters.additiveCharacter A vIndex (F (x + a)) *
              Characters.additiveCharacter A (-uIndex) (x + a)) := hreindex
      _ = ∑ a : K, if a = 0 then (Fintype.card K : C) else 0 := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hshift a]
      _ = (Fintype.card K : C) := by simp
  have hcard : (Fintype.card K : C) ≠ 0 :=
    Arithmetic.cardCast_ne_zero A hA
  rw [conjugate_correlationEntry A hA F vIndex uIndex]
  unfold correlationEntry
  calc
    ((Fintype.card K : C)⁻¹ *
        ∑ x : K,
          Characters.additiveCharacter A (-vIndex) (F x) *
            Characters.additiveCharacter A uIndex x) *
      ((Fintype.card K : C)⁻¹ *
        ∑ y : K,
          Characters.additiveCharacter A vIndex (F y) *
            Characters.additiveCharacter A (-uIndex) y) =
        (Fintype.card K : C)⁻¹ * (Fintype.card K : C)⁻¹ *
          ((∑ x : K,
              Characters.additiveCharacter A (-vIndex) (F x) *
                Characters.additiveCharacter A uIndex x) *
            ∑ y : K,
              Characters.additiveCharacter A vIndex (F y) *
                Characters.additiveCharacter A (-uIndex) y) := by ring
    _ = (Fintype.card K : C)⁻¹ * (Fintype.card K : C)⁻¹ *
        (Fintype.card K : C) := by rw [hraw]
    _ = (Fintype.card K : C)⁻¹ *
        ((Fintype.card K : C)⁻¹ * (Fintype.card K : C)) := by ring
    _ = (Fintype.card K : C)⁻¹ := by rw [inv_mul_cancel₀ hcard, mul_one]

/-- **Valuation of a correlation entry**: for planar `F` and a nontrivial row character
`vIndex`, a correlation entry has doubled order `-n(p-1)`. -/
theorem planar_correlation_twice_order
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K)
    {F : K → K} (hF : Planar.IsPlanar F)
    (uIndex : K) {vIndex : K} (hv : vIndex ≠ 0) :
    Arithmetic.HasTwiceOrder A (correlationEntry A F vIndex uIndex)
      (-((n * (p - 1) : ℕ) : ℤ)) := by
  let c := correlationEntry A F vIndex uIndex
  have hproduct : A.conjugate c * c = (Fintype.card K : C)⁻¹ :=
    planar_correlation_product A hA hF uIndex hv
  have hcardC : (Fintype.card K : C) ≠ 0 :=
    Arithmetic.cardCast_ne_zero A hA
  have hc : c ≠ 0 := by
    intro hc
    have hzero : (0 : C) = (Fintype.card K : C)⁻¹ := by
      simpa [hc] using hproduct
    exact (inv_ne_zero hcardC) hzero.symm
  have hconjugate : A.conjugate c ≠ 0 := by
    intro hzero
    apply hc
    apply A.conjugate.injective
    simpa using hzero
  have horder := congrArg A.order hproduct
  rw [hA.order_mul hconjugate hc, hA.conjugate_order hc,
    hA.order_inv hcardC, Arithmetic.order_cardCast A hA hcard] at horder
  constructor
  · exact hc
  · simpa [two_mul] using horder

end PlanarDegreeBound.Fourier
