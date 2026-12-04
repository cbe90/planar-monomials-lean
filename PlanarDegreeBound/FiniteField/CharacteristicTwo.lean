module

public import Mathlib.Algebra.CharP.Two
public import PlanarDegreeBound.FiniteField.Basic

@[expose] public section

/-!
# The characteristic-two case

There are no planar functions in characteristic two: for `a ≠ 0` the difference
`x ↦ f(x + a) - f(x) - f(a)` takes the same value at `x = 0` and `x = a`.  This is why
the degree bound (`DegreeBound.General`) needs no hypothesis that `p` is odd.
-/

namespace PlanarDegreeBound

theorem not_isPlanar_charTwo
    {K : Type*} [Field K] [CharP K 2] (f : K → K) :
    ¬ Planar.IsPlanar f := by
  intro hplanar
  have hinjective := (hplanar (1 : K) one_ne_zero).1
  have hcollision :
      normalizedDerivative f 1 0 = normalizedDerivative f 1 1 := by
    simp [normalizedDerivative, CharTwo.sub_eq_add, CharTwo.add_self_eq_zero,
      add_comm, add_left_comm]
  exact zero_ne_one (hinjective hcollision)

end PlanarDegreeBound
