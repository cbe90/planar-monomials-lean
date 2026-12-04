module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.Nat.Log
public import DembowskiOstrom.Basic.Exponents

@[expose] public section

/-!
# The ring `ℛ_n = ℤ[X]/(X^n - 1)` and relations

Write-up: `overview.tex`, Section "Sparse relations" (`def:relation`).

`ℛ_n` is realised as the group ring `ℤ[ℤ/nℤ] = AddMonoidAlgebra ℤ (ZMod n)`;
an element `A = ∑ A_a X^a` has coefficients `A.coeff a`, support
`A.coeff.support` (the "exponents" of `A`), number of terms
`A.coeff.support.card` and `ℓ¹`-norm `l1Norm A`.
-/

namespace DembowskiOstrom

/-- `ℛ_n = ℤ[X]/(X^n - 1)`, as the group ring of `ℤ/nℤ` over `ℤ`. -/
abbrev CyclicPoly (n : ℕ) := AddMonoidAlgebra ℤ (ZMod n)

namespace CyclicPoly

/-- The monomial `c X^a`. -/
noncomputable def monomial {n : ℕ} (a : ZMod n) (c : ℤ) : CyclicPoly n :=
  AddMonoidAlgebra.single a c

/-- The set of exponents `supp A = {a : A_a ≠ 0}`. -/
noncomputable def supp {n : ℕ} (A : CyclicPoly n) : Finset (ZMod n) :=
  A.coeff.support

/-- The number of terms `|supp A|`. -/
noncomputable def numTerms {n : ℕ} (A : CyclicPoly n) : ℕ :=
  A.coeff.support.card

/-- The norm `‖A‖₁ = ∑ |A_a|`. -/
noncomputable def l1Norm {n : ℕ} (A : CyclicPoly n) : ℕ :=
  A.coeff.sum fun _ c => c.natAbs

/-- Evaluation at `p`: `A(p) = ∑ A_a p^a ∈ ℤ/N_nℤ`.  For `n ≥ 1` this is a ring
homomorphism `ℛ_n → ℤ/N_nℤ` because `p^n ≡ 1 (mod N_n)`. -/
noncomputable def evalAtP (p n : ℕ) (A : CyclicPoly n) : ZMod (p ^ n - 1) :=
  A.coeff.sum fun a c => (c : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ a.val

end CyclicPoly

open CyclicPoly

/-- `(A, B)` is a relation for `d`: `d · A(p) = B(p)` in `ℤ/N_nℤ`
(write-up: `def:relation`). -/
def IsRelation (p n : ℕ) (d : ZMod (p ^ n - 1)) (A B : CyclicPoly n) : Prop :=
  d * evalAtP p n A = evalAtP p n B

/-- `K(p,n) = ⌈log_p (2 n^4)⌉ + 2`. -/
def sparsityParam (p n : ℕ) : ℕ :=
  Nat.clog p (2 * n ^ 4) + 2

/-- A `C`-sparse relation for `d` (write-up: `def:relation`).  The write-up allows
a real constant `C ≥ 1`; since the notion is monotone in `C`, natural `C`
suffices for the proof. -/
def IsSparseRelation (p n C : ℕ) (d : ZMod (p ^ n - 1)) (A B : CyclicPoly n) : Prop :=
  IsRelation p n d A B ∧ evalAtP p n A ≠ 0 ∧ numTerms A ≤ 7 ∧
    numTerms B ≤ C * sparsityParam p n ∧
    l1Norm A + l1Norm B ≤ p ^ (C * sparsityParam p n)

end DembowskiOstrom
