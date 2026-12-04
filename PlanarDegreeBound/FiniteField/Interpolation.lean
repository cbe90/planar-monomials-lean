module

public import Mathlib.LinearAlgebra.Lagrange
public import PlanarDegreeBound.FiniteField.Basic

@[expose] public section

/-!
# Canonical finite-field interpolation

`interpolatingPolynomial f` is the Lagrange interpolant on every point of the
finite field.  Its evaluation, degree, and uniqueness properties are proved
directly from the Lagrange interpolation API.
-/

namespace PlanarDegreeBound

/-- The canonical polynomial representing a function on a finite field. -/
noncomputable def interpolatingPolynomial
    {K : Type*} [Field K] [Fintype K] (f : K → K) : Polynomial K := by
  classical
  exact (Lagrange.interpolate (Finset.univ : Finset K) id) f

/-- A polynomial represents a function pointwise. -/
def RepresentsFunction {K : Type*} [Field K]
    (P : Polynomial K) (f : K → K) : Prop :=
  ∀ x : K, Polynomial.eval x P = f x

/-- Degree normalization for the quotient `K[X] / (X^q - X)`. -/
def IsNormalizedPolynomial {K : Type*} [Field K] [Fintype K]
    (P : Polynomial K) : Prop :=
  P.natDegree < Fintype.card K

/-- The characterising property of the canonical interpolant: a polynomial of degree
`< |K|` that represents `f`. -/
def IsCanonicalInterpolant {K : Type*} [Field K] [Fintype K]
    (P : Polynomial K) (f : K → K) : Prop :=
  IsNormalizedPolynomial P ∧ RepresentsFunction P f

theorem interpolatingPolynomial_spec
    {K : Type*} [Field K] [Fintype K] (f : K → K) :
    IsCanonicalInterpolant (interpolatingPolynomial f) f := by
  classical
  have hinj : Set.InjOn (id : K → K) (Finset.univ : Finset K) :=
    Function.injective_id.injOn
  constructor
  · unfold IsNormalizedPolynomial interpolatingPolynomial
    by_cases hzero : Lagrange.interpolate (Finset.univ : Finset K) id f = 0
    · simp [hzero, Fintype.card_pos]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mpr
        (Lagrange.degree_interpolate_lt f hinj)
  · intro x
    unfold interpolatingPolynomial
    simpa using Lagrange.eval_interpolate_at_node f hinj (Finset.mem_univ x)

theorem interpolatingPolynomial_unique
    {K : Type*} [Field K] [Fintype K]
    {P : Polynomial K} {f : K → K}
    (hP : IsCanonicalInterpolant P f) :
    P = interpolatingPolynomial f := by
  classical
  have hinj : Set.InjOn (id : K → K) (Finset.univ : Finset K) :=
    Function.injective_id.injOn
  have hdegree : P.degree < (Fintype.card K : WithBot ℕ) := by
    by_cases hzero : P = 0
    · simp [hzero]
    · exact (Polynomial.natDegree_lt_iff_degree_lt hzero).mp hP.1
  unfold interpolatingPolynomial
  apply Lagrange.eq_interpolate_of_eval_eq f hinj hdegree
  intro x hx
  exact hP.2 x

theorem eval_interpolatingPolynomial
    {K : Type*} [Field K] [Fintype K] (f : K → K) (x : K) :
    Polynomial.eval x (interpolatingPolynomial f) = f x :=
  (interpolatingPolynomial_spec f).2 x

end PlanarDegreeBound
