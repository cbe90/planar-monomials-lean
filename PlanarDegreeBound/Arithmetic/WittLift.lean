module

public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller
public import PlanarDegreeBound.Arithmetic.Setup

@[expose] public section

/-!
# Unramified Witt-vector lift

The unramified base ring `WittRing p K = WittVector p K` of the concrete arithmetic
package (`Arithmetic.Cyclotomic`); for a perfect field `K` of characteristic `p` it is a
discrete valuation ring (Mathlib).
-/

namespace PlanarDegreeBound.Arithmetic

universe u

/-- Ring of integers of the unramified coefficient field. -/
abbrev WittRing (p : ℕ) (K : Type u) := WittVector p K

end PlanarDegreeBound.Arithmetic
