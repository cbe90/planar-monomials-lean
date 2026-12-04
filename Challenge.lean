module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Planar monomials in large characteristic

The question is which exponents can occur in a planar power map on a finite field.
-/

@[expose] public section

namespace DembowskiOstrom

/-- A function is planar if every nonzero shift gives a bijective difference map. -/
def IsPlanar {F : Type*} [Field F] (f : F → F) : Prop :=
  ∀ a ≠ (0 : F), Function.Bijective (fun x : F ↦ f (x + a) - f x)

/-- For every sufficiently large prime `p` and all positive `n` and `d`,
the monomial `x ↦ x ^ d` on the field of order `p ^ n` is planar if and only if
there are indices `0 ≤ i ≤ j < n` such that `d ≡ p ^ i + p ^ j [MOD p ^ n - 1]`
and `n / Nat.gcd (j - i) n` is odd. -/
theorem planar_monomial_exponent_of_large_characteristic :
    ∃ k : ℕ, ∀ p ≥ k, ∀ [Fact p.Prime], ∀ n > 0, ∀ d > 0,
      IsPlanar (fun x : GaloisField p n ↦ x ^ d) ↔
        ∃ i j : ℕ, i ≤ j ∧ j < n ∧
          d ≡ p ^ i + p ^ j [MOD p ^ n - 1] ∧
          Odd (n / Nat.gcd (j - i) n) := by
  sorry

end DembowskiOstrom
