module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Digits.Defs

@[expose] public section

/-!
# Planar functions and the digit operations of the degree bound

Write-up: `overview.tex`, proof of `prop:reduction`, part (A3) (the operation `a ⋆ D` and
the inequality `eq:BB` of Beierle–Beyne, Cor. 1.3); `introduction.tex`, `eq:BBintro`.

The basic notions in which the degree bound of `PlanarDegreeBound/` is stated: planar
functions (`IsPlanar`), the base-`p` digit sum (`digitWeight`), the representative in
`{1, …, N}` of a residue modulo `N = p^m - 1` (`distinguishedResidue`, `residue`), the
operation `e ⋆ d` (`star`), and the inequality `2 (s_p(e ⋆ d) - s_p(e)) ≤ m(p-1)`
(`DegreeInequality`).
-/

namespace Planar

/-- A function is planar when every nonzero additive difference, normalised
by subtracting `f a`, is a permutation. -/
def IsPlanar {F : Type*} [Field F] (f : F → F) : Prop :=
  ∀ a : F, a ≠ 0 → Function.Bijective (fun x => f (x + a) - f x - f a)

/-- The exponent modulus `p^n - 1` for monomials over `𝔽_{p^n}`. -/
def exponentModulus (p n : ℕ) : ℕ := p ^ n - 1

/-- `P = p - 1`. -/
def digitTop (p : ℕ) : ℕ := p - 1

/-- Ordinary base-`p` digit sum. -/
def digitWeight (p z : ℕ) : ℕ := (Nat.digits p z).sum

/-- The representative in `{1, …, N}`; multiples of `N`, including zero, are
represented by `N`.  The `N = 0` branch keeps the definition total. -/
def distinguishedResidue (N a : ℕ) : ℕ :=
  if N = 0 then a else if a % N = 0 then N else a % N

/-- The distinguished residue modulo `p^m - 1`. -/
def residue (p m a : ℕ) : ℕ :=
  distinguishedResidue (exponentModulus p m) a

/-- The operation `e ⋆_m d`. -/
def star (p m e d : ℕ) : ℕ := residue p m (e * d)

/-- `Δ_m(e,d) = s_p(e ⋆ d) - s_p(e)`, as an integer. -/
def delta (p m e d : ℕ) : ℤ :=
  (digitWeight p (star p m e d) : ℤ) - digitWeight p e

/-- The multiplier range `{1, …, p^m - 1}`. -/
def AdmissibleMultiplier (p m e : ℕ) : Prop :=
  1 ≤ e ∧ e ≤ exponentModulus p m

/-- The doubled degree inequality `2 Δ_m(e,d) ≤ m(p-1)`. -/
def DegreeInequality (p m e d : ℕ) : Prop :=
  2 * delta p m e d ≤ ((m * digitTop p : ℕ) : ℤ)

theorem residue_pos {p m a : ℕ} (hN : 0 < exponentModulus p m) :
    0 < residue p m a := by
  unfold residue distinguishedResidue
  simp only [ne_of_gt hN, ite_false]
  split
  · exact hN
  · exact Nat.pos_of_ne_zero (by assumption)

theorem residue_le_modulus {p m a : ℕ} (hN : 0 < exponentModulus p m) :
    residue p m a ≤ exponentModulus p m := by
  unfold residue distinguishedResidue
  simp only [ne_of_gt hN, ite_false]
  split
  · exact le_rfl
  · exact (Nat.mod_lt _ hN).le

end Planar
