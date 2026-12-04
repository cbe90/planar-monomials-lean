module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Elementary arithmetic notation

Write-up: `introduction.tex` (Section "Organization and notation") and
`overview.tex` (Section "A criterion for DO exponents").

* `centredResidue h a` is `[a]_h`, the integer in `(-h/2, h/2]` congruent to `a`
  modulo `h`.  For `a ∈ ℤ/nℤ` with `h ∣ n` one writes `centredResidue h (e * a.val)`
  for `[e a]_h`.
* `radical n = rad(n)`, `numPrimeFactors n = ω(n)`, and `Nat.minFac m = P⁻(m)`.
-/

namespace DembowskiOstrom

/-- `[a]_h`: the integer in the interval `(-h/2, h/2]` that is congruent to `a`
modulo `h` (for `h ≥ 1`). -/
def centredResidue (h : ℕ) (a : ℤ) : ℤ :=
  if (h : ℤ) < 2 * (a % (h : ℤ)) then a % (h : ℤ) - h else a % (h : ℤ)

/-- `rad(n)`: the product of the distinct prime factors of `n`. -/
def radical (n : ℕ) : ℕ :=
  ∏ ℓ ∈ n.primeFactors, ℓ

/-- `ω(n)`: the number of distinct prime factors of `n`. -/
def numPrimeFactors (n : ℕ) : ℕ :=
  n.primeFactors.card

end DembowskiOstrom
