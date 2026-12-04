module

public import PlanarDegreeBound.FiniteField.AlgebraicDegree

@[expose] public section

/-!
# The inequality of the degree bound

The inequality of the degree bound is stated doubled and rearranged in `ℕ`:

`2 d_alg(G ∘ F) ≤ 2 d_alg(G) + n(p-1)`.

This doubled form avoids both truncated natural subtraction and rational
division.
-/

namespace PlanarDegreeBound

/-- The inequality `2 d_alg(G ∘ F) ≤ 2 d_alg(G) + n(p-1)` of the degree bound. -/
def DegreeBoundInequality
    {K : Type*} [Field K] [Fintype K]
    (p n : ℕ) (F G : K → K) : Prop :=
  2 * algebraicDegree p (G ∘ F) ≤
    2 * algebraicDegree p G + n * (p - 1)

end PlanarDegreeBound
