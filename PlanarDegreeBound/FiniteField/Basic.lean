module

public import PlanarDegreeBound.Planar

@[expose] public section

/-!
# Finite-field support for the degree bound

Planarity is `Planar.IsPlanar` (`PlanarDegreeBound.Planar`).  This file adds the
hypothesis `HasFieldOrder p n K` (`|K| = p^n`) and the normalized derivative used in the
Fourier calculations.
-/

namespace PlanarDegreeBound

/-- The target order `q = p^n` of the finite field. -/
def fieldOrder (p n : ℕ) : ℕ := p ^ n

/-- The normalized additive derivative. -/
def normalizedDerivative {K : Type*} [Field K]
    (f : K → K) (a : K) : K → K :=
  fun x ↦ f (x + a) - f x - f a

/-- The cardinality hypothesis tying a finite field to the parameters `p` and `n`. -/
def HasFieldOrder (p n : ℕ) (K : Type*) [Fintype K] : Prop :=
  Fintype.card K = fieldOrder p n

end PlanarDegreeBound
