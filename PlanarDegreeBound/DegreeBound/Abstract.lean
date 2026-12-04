module

public import PlanarDegreeBound.DegreeBound.Statement
public import PlanarDegreeBound.Fourier.UltrametricBound

@[expose] public section

/-!
# The degree bound for a given arithmetic setup

The degree bound is proved here for an arbitrary arithmetic setup (`SetupData`) for which
the exact Stickelberger valuation holds.  `DegreeBound.General` applies it to the
concrete Witt--cyclotomic construction.
-/

open scoped BigOperators

namespace PlanarDegreeBound

universe u v

private lemma interpolatingPolynomial_comp_eq_sum
    {K : Type*} [Field K] [Fintype K] (F G : K → K) :
    interpolatingPolynomial (G ∘ F) =
      ∑ i ∈ Finset.range (Fintype.card K),
        Polynomial.C ((interpolatingPolynomial G).coeff i) *
          interpolatingPolynomial (fun x : K ↦ F x ^ i) := by
  classical
  have hfunction : G ∘ F = fun x : K ↦
      ∑ i ∈ Finset.range (Fintype.card K),
        (interpolatingPolynomial G).coeff i * F x ^ i := by
    funext x
    exact congrFun (interpolatingPolynomial_as_power_sum G) (F x)
  have hsumFunction :
      (fun x : K ↦
        ∑ i ∈ Finset.range (Fintype.card K),
          (interpolatingPolynomial G).coeff i * F x ^ i) =
        ∑ i ∈ Finset.range (Fintype.card K),
          (interpolatingPolynomial G).coeff i • (fun x : K ↦ F x ^ i) := by
    funext x
    simp [Pi.smul_apply]
  unfold interpolatingPolynomial
  rw [hfunction, hsumFunction, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul]
  exact Polynomial.smul_eq_C_mul _

private lemma interpolatingPolynomial_comp_coeff
    {K : Type*} [Field K] [Fintype K] (F G : K → K) (j : ℕ) :
    (interpolatingPolynomial (G ∘ F)).coeff j =
      ∑ i ∈ Finset.range (Fintype.card K),
        (interpolatingPolynomial G).coeff i *
          (interpolatingPolynomial (fun x : K ↦ F x ^ i)).coeff j := by
  rw [interpolatingPolynomial_comp_eq_sum F G,
    Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.coeff_C_mul]

/-- Conditional Fourier form of the degree bound. The statement includes the
hypothesis `G ≠ 0`; the doubled natural-number inequality proved here also
holds for the zero function. -/
theorem degreeBound_under_setup
    {p n : ℕ} {K : Type u}
    [Fact p.Prime] [kField : Field K] [kFintype : Fintype K]
    [kCharP : CharP K p]
    (P : Arithmetic.Package p n K)
    (hstick : Arithmetic.PackageSatisfiesStickelberger P)
    (hn : 0 < n) (hcard : HasFieldOrder p n K)
    {F G : K → K} (hF : Planar.IsPlanar F) (_hG : G ≠ 0) :
    DegreeBoundInequality p n F G := by
  classical
  have hcardEq : Fintype.card K = p ^ n := by
    simpa [HasFieldOrder, fieldOrder] using hcard
  let : Field P.Coeff := P.coeffField
  let A := P.data
  let hA := P.laws
  change Arithmetic.ExactStickelberger A at hstick
  by_cases hs : (interpolatingPolynomial (G ∘ F)).support.Nonempty
  · obtain ⟨j, hjSupport, hjDegree⟩ :=
      Finset.exists_mem_eq_sup
        (interpolatingPolynomial (G ∘ F)).support hs (Planar.digitWeight p)
    have hdegreeComp : algebraicDegree p (G ∘ F) = Planar.digitWeight p j :=
      hjDegree
    have hjCoeff : HasPowerCoefficient (G ∘ F) j :=
      Polynomial.mem_support_iff.mp hjSupport
    have hjRange : InExponentRange p n j := by
      change j ≤ Planar.exponentModulus p n
      have hjLt : j < Fintype.card K := lt_of_le_of_lt
        (Polynomial.le_natDegree_of_ne_zero hjCoeff)
        (interpolatingPolynomial_spec (G ∘ F)).1
      rw [Planar.exponentModulus, ← hcardEq]
      omega
    have hsumNe :
        (∑ i ∈ Finset.range (Fintype.card K),
          (interpolatingPolynomial G).coeff i *
            (interpolatingPolynomial (fun x : K ↦ F x ^ i)).coeff j) ≠ 0 := by
      rw [← interpolatingPolynomial_comp_coeff F G j]
      exact hjCoeff
    obtain ⟨i, hiMem, hiProduct⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero hsumNe
    have hiGCoeff : HasPowerCoefficient G i := by
      intro hiZero
      apply hiProduct
      simp [hiZero]
    have hiFCoeff : HasPowerCoefficient (fun x : K ↦ F x ^ i) j := by
      intro hjZero
      apply hiProduct
      simp [hjZero]
    have hiRange : InExponentRange p n i := by
      change i ≤ Planar.exponentModulus p n
      have hiLt : i < Fintype.card K := Finset.mem_range.mp hiMem
      rw [Planar.exponentModulus, ← hcardEq]
      omega
    have hweight := Fourier.power_coefficient_weight_bound
      A hA hstick hn hcard hF hiRange hjRange hiFCoeff
    have hiDegree : Planar.digitWeight p i ≤ algebraicDegree p G :=
      (algebraicDegree_le_iff
        (p := p) (B := algebraicDegree p G) (f := G)).mp
        le_rfl i hiGCoeff
    unfold DegreeBoundInequality
    rw [hdegreeComp]
    omega
  · have hsEmpty : (interpolatingPolynomial (G ∘ F)).support = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hs
    unfold DegreeBoundInequality algebraicDegree
    rw [hsEmpty]
    simp

end PlanarDegreeBound
