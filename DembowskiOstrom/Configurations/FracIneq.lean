module

public import Mathlib.Algebra.Order.Floor.Ring
public import DembowskiOstrom.Basic.Circle

@[expose] public section

/-!
# Two inequalities for the fractional part

Write-up: `digits.tex`, Section "Heights", `lem:fracineq` (for real numbers), and the
versions for points of `ℝ/ℤ` that the proof of `cor:heightineq` uses ("applied to
representatives").  Part (b) is used in circulants.tex (`eq:pairineq`).
-/

namespace DembowskiOstrom

/-- **Subadditivity of the fractional part** (write-up: `lem:fracineq`(a), digits.tex):
`{ξ + ξ'} ≤ {ξ} + {ξ'}`.  (Mathlib: `Int.fract_add_le`.) -/
theorem fract_add_le_fract_add_fract (ξ ξ' : ℝ) :
    Int.fract (ξ + ξ') ≤ Int.fract ξ + Int.fract ξ' :=
  Int.fract_add_le ξ ξ'

/-- **Equality case** (write-up: `lem:fracineq`(a), digits.tex): equality holds iff
`{ξ} + {ξ'} < 1`.  (Mathlib: `Int.fract_add_eq_add_iff`.) -/
theorem fract_add_eq_iff (ξ ξ' : ℝ) :
    Int.fract (ξ + ξ') = Int.fract ξ + Int.fract ξ' ↔ Int.fract ξ + Int.fract ξ' < 1 :=
  Int.fract_add_eq_add_iff

/-- **Averaged bound** (write-up: `lem:fracineq`(b), digits.tex):
`{ξ + ξ'} ≤ ({ξ} + {ξ'})/2 + 1/2`.  Used in circulants.tex. -/
theorem fract_add_le_half (ξ ξ' : ℝ) :
    Int.fract (ξ + ξ') ≤ (Int.fract ξ + Int.fract ξ') / 2 + 1 / 2 := by
  have h1 := Int.fract_lt_one (ξ + ξ')
  have h2 := Int.fract_lt_one ξ
  have h3 := Int.fract_lt_one ξ'
  rcases Int.fract_add_eq_or ξ ξ' with h | h <;> linarith

/-- `lem:fracineq`(a) for points of `ℝ/ℤ` (write-up: proof of `cor:heightineq`(a),
digits.tex): `{ξ + ξ'} ≤ {ξ} + {ξ'}`. -/
theorem frac_add_le (ξ ξ' : UnitAddCircle) : frac (ξ + ξ') ≤ frac ξ + frac ξ' := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective ξ'
  have h := fract_add_le_fract_add_fract t t'
  rwa [← frac_coe, ← frac_coe, ← frac_coe, AddCircle.coe_add] at h

/-- `lem:fracineq`(b) for points of `ℝ/ℤ` (write-up: proof of `cor:heightineq`(b),
digits.tex): `{ξ + ξ'} ≤ ({ξ} + {ξ'})/2 + 1/2`. -/
theorem frac_add_le_half (ξ ξ' : UnitAddCircle) :
    frac (ξ + ξ') ≤ (frac ξ + frac ξ') / 2 + 1 / 2 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective ξ'
  have h := fract_add_le_half t t'
  rwa [← frac_coe, ← frac_coe, ← frac_coe, AddCircle.coe_add] at h

end DembowskiOstrom
