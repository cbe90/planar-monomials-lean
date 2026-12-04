module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# Exponents, digit sums, admissible and Dembowski–Ostrom exponents

Write-up: the definitions of `overview.tex`, Section "Admissible exponents" and
Section "Minimal counterexamples".

Conventions (used throughout the project):

* `p n : ℕ` are explicit arguments; `N_n = p ^ n - 1`.
* A residue class modulo `N_n` is an element of `ZMod (p ^ n - 1)`; its
  representative `⟨z⟩ ∈ {0, …, N_n - 1}` is `z.val`.
* Inequalities with a factor `1/2` are doubled so that they live in `ℕ`.
-/

namespace DembowskiOstrom

/-- `w_n(z)`: the sum of the base-`p` digits of the representative
`⟨z⟩ ∈ {0, …, p^n - 2}` of `z ∈ ℤ/(p^n-1)ℤ`. -/
def digitSum (p n : ℕ) (z : ZMod (p ^ n - 1)) : ℕ :=
  (Nat.digits p z.val).sum

/-- The height `ht_n(z) = w_n(z) / (n (p-1)) ∈ [0,1)` (write-up: `def:height`). -/
noncomputable def height (p n : ℕ) (z : ZMod (p ^ n - 1)) : ℝ :=
  (digitSum p n z : ℝ) / ((n * (p - 1) : ℕ) : ℝ)

/-- The image of `d ∈ ℤ/N_nℤ` in `ℤ/N_hℤ`, defined through the representative
`⟨d⟩`.  It is the image under the reduction map when `h ∣ n` (then `N_h ∣ N_n`). -/
def reduceExponent (p n h : ℕ) (d : ZMod (p ^ n - 1)) : ZMod (p ^ h - 1) :=
  (d.val : ZMod (p ^ h - 1))

/-- Condition (A1): `d ≡ 2 (mod p-1)`. -/
def SatisfiesA1 (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop :=
  ((d.val : ℕ) : ZMod (p - 1)) = 2

/-- Condition (A2): `gcd(d, N) = 2`. -/
def SatisfiesA2 (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop :=
  Nat.gcd d.val (p ^ n - 1) = 2

/-- Condition (A3), the Beierle–Beyne inequality, doubled:
`n(p-1) ≤ 2 (w(z) + w(-dz))` for all `z ≠ 0`. -/
def SatisfiesA3 (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop :=
  ∀ z : ZMod (p ^ n - 1), z ≠ 0 →
    n * (p - 1) ≤ 2 * (digitSum p n z + digitSum p n (-(d * z)))

/-- Inequality `eq:upper`, doubled: `2 w(dz) ≤ 2 w(z) + n(p-1)` for all `z`.
Under (A2) it is equivalent to (A3). -/
def SatisfiesUpperBound (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop :=
  ∀ z : ZMod (p ^ n - 1),
    2 * digitSum p n (d * z) ≤ 2 * digitSum p n z + n * (p - 1)

/-- An admissible exponent (write-up: `def:admissible`). -/
structure IsAdmissible (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop where
  a1 : SatisfiesA1 p n d
  a2 : SatisfiesA2 p n d
  a3 : SatisfiesA3 p n d

/-- A Dembowski–Ostrom exponent: `d = p^i + p^j` in `ℤ/N_nℤ` for some
`0 ≤ i ≤ j < n` (write-up: `def:DO`). -/
def IsDOExponent (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop :=
  ∃ i j : ℕ, i ≤ j ∧ j < n ∧
    d = (p : ZMod (p ^ n - 1)) ^ i + (p : ZMod (p ^ n - 1)) ^ j

/-- A counterexample at `p` of degree `n` (write-up: `def:counterexample`). -/
def IsCounterexample (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop :=
  0 < n ∧ IsAdmissible p n d ∧ ¬ IsDOExponent p n d

/-- A counterexample of least degree. -/
def IsMinimalCounterexample (p n : ℕ) (d : ZMod (p ^ n - 1)) : Prop :=
  IsCounterexample p n d ∧
    ∀ n' < n, ∀ d' : ZMod (p ^ n' - 1), ¬ IsCounterexample p n' d'

/-- There is no counterexample at `p`: every admissible exponent, in every
degree, is a DO exponent. -/
def NoCounterexampleAt (p : ℕ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ d : ZMod (p ^ n - 1), IsAdmissible p n d → IsDOExponent p n d

end DembowskiOstrom
