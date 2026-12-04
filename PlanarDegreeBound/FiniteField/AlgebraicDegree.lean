module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import PlanarDegreeBound.FiniteField.BoundedExponent
public import PlanarDegreeBound.FiniteField.Interpolation

@[expose] public section

/-!
# Algebraic degree

The algebraic degree is the maximum base-`p` digit weight occurring in the
support of the canonical interpolating polynomial.  `Finset.sup` gives value
zero for the zero function, while the public degree bound retains the
hypothesis `G ≠ 0`.
-/

namespace PlanarDegreeBound

/-- Algebraic degree of a finite-field function. -/
noncomputable def algebraicDegree
    {K : Type*} [Field K] [Fintype K] (p : ℕ) (f : K → K) : ℕ := by
  classical
  exact (interpolatingPolynomial f).support.sup (Planar.digitWeight p)

/-- A coefficient-support formulation used in the last proof step. -/
noncomputable def HasPowerCoefficient
    {K : Type*} [Field K] [Fintype K]
    (f : K → K) (i : ℕ) : Prop :=
  (interpolatingPolynomial f).coeff i ≠ 0

theorem algebraicDegree_monomial
    {K : Type*} [Field K] [Fintype K]
    (p e : ℕ) (he : e < Fintype.card K) :
    algebraicDegree p (fun x : K ↦ x ^ e) = Planar.digitWeight p e := by
  classical
  have hcanonical :
      IsCanonicalInterpolant ((Polynomial.X : Polynomial K) ^ e) (fun x : K ↦ x ^ e) := by
    constructor
    · simpa [IsNormalizedPolynomial] using he
    · intro x
      simp
  have hpoly :
      (Polynomial.X : Polynomial K) ^ e = interpolatingPolynomial (fun x : K ↦ x ^ e) :=
    interpolatingPolynomial_unique hcanonical
  unfold algebraicDegree
  rw [← hpoly, Polynomial.support_X_pow, Finset.sup_singleton]

theorem algebraicDegree_le_iff
    {K : Type*} [Field K] [Fintype K]
    {p B : ℕ} {f : K → K} :
    algebraicDegree p f ≤ B ↔
      ∀ i : ℕ, HasPowerCoefficient f i → Planar.digitWeight p i ≤ B := by
  classical
  simp [algebraicDegree, HasPowerCoefficient, Finset.sup_le_iff,
    Polynomial.mem_support_iff]

theorem interpolatingPolynomial_as_power_sum
    {K : Type*} [Field K] [Fintype K] (f : K → K) :
    f = fun x : K ↦
      ∑ i ∈ Finset.range (Fintype.card K),
        (interpolatingPolynomial f).coeff i * x ^ i := by
  funext x
  calc
    f x = Polynomial.eval x (interpolatingPolynomial f) :=
      (eval_interpolatingPolynomial f x).symm
    _ = ∑ i ∈ Finset.range (Fintype.card K),
          (interpolatingPolynomial f).coeff i * x ^ i :=
      Polynomial.eval_eq_sum_range' (interpolatingPolynomial_spec f).1 x

end PlanarDegreeBound
