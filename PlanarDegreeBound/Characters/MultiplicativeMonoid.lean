module

public import Mathlib.NumberTheory.MulChar.Basic
public import PlanarDegreeBound.Arithmetic.Setup
public import PlanarDegreeBound.FiniteField.BoundedExponent

@[expose] public section

/-!
# Characters of the multiplicative monoid

`multiplicativeCharacter A j x = τ(x)^j` gives all `q` monoid characters.
The index `0` is the constant character, whereas `q-1` is zero at zero and one
on the unit group, so these two characters are different.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Characters

universe u v

def multiplicativeCharacter
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (j : ℕ) (x : K) : C :=
  A.teichmuller x ^ j

@[simp] theorem multiplicativeCharacter_index_zero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (x : K) :
    multiplicativeCharacter A 0 x = 1 := by
  simp [multiplicativeCharacter]

/-- Every Teichmuller monoid-character value is integral. -/
theorem multiplicativeCharacter_integral
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (j : ℕ) (x : K) :
    A.integral (multiplicativeCharacter A j x) := by
  unfold multiplicativeCharacter
  exact Arithmetic.integral_pow A hA (hA.teichmuller_integral x) j

/-- Reduction of a Teichmuller monoid character is the corresponding power. -/
theorem residue_multiplicativeCharacter
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (j : ℕ) (x : K) :
    A.residue (multiplicativeCharacter A j x) = x ^ j := by
  unfold multiplicativeCharacter
  rw [Arithmetic.residue_pow A hA (hA.teichmuller_integral x),
    hA.residue_teichmuller]

/-- The Teichmuller lift as a mathlib multiplicative character. -/
def teichmullerMulChar
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A) :
    MulChar K C where
  toFun := A.teichmuller
  map_one' := hA.teichmuller_one
  map_mul' := hA.teichmuller_mul
  map_nonunit' := by
    intro x hx
    have hx0 : x = 0 := by
      by_contra hx0
      exact hx (isUnit_iff_ne_zero.mpr hx0)
    simpa [hx0] using hA.teichmuller_zero

@[simp] theorem teichmullerMulChar_apply
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (x : K) :
    teichmullerMulChar A hA x = A.teichmuller x :=
  rfl

theorem teichmuller_injective
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A) :
    Function.Injective A.teichmuller := by
  intro x y hxy
  apply_fun A.residue at hxy
  simpa only [hA.residue_teichmuller] using hxy

theorem teichmuller_pow
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (x : K) (m : ℕ) :
    A.teichmuller (x ^ m) = A.teichmuller x ^ m := by
  induction m with
  | zero => simpa using hA.teichmuller_one
  | succ m ih =>
      rw [pow_succ, pow_succ, hA.teichmuller_mul, ih]

theorem multiplicativeCharacter_eq_pow
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    {j : ℕ} (hj : j ≠ 0) (x : K) :
    multiplicativeCharacter A j x = (teichmullerMulChar A hA ^ j) x := by
  simpa [multiplicativeCharacter] using
    (MulChar.pow_apply' (teichmullerMulChar A hA) hj x).symm

/-- The Teichmuller character has exact order `q - 1`. -/
theorem teichmullerMulChar_pow_eq_one_iff
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K) (m : ℕ) :
    teichmullerMulChar A hA ^ m = 1 ↔ Planar.exponentModulus p n ∣ m := by
  have htop : Planar.exponentModulus p n = Fintype.card K - 1 := by
    change Fintype.card K = p ^ n at hcard
    rw [Planar.exponentModulus, ← hcard]
  rw [htop, ← FiniteField.forall_pow_eq_one_iff K m]
  constructor
  · intro hchar x
    apply Units.ext
    change (x : K) ^ m = 1
    apply teichmuller_injective A hA
    rw [teichmuller_pow A hA, hA.teichmuller_one]
    have hx := congrArg (fun χ : MulChar K C ↦ χ x) hchar
    simpa only [MulChar.pow_apply_coe, MulChar.one_apply_coe,
      teichmullerMulChar_apply] using hx
  · intro hall
    apply MulChar.ext
    intro x
    have hx : (x : K) ^ m = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun y : Kˣ ↦ (y : K)) (hall x)
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe,
      teichmullerMulChar_apply, ← teichmuller_pow A hA, hx,
      hA.teichmuller_one]

/-- Sum of a power of the Teichmuller character over the whole field. -/
theorem sum_teichmullerMulChar_pow
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K) (m : ℕ) :
    ∑ x : K, (teichmullerMulChar A hA ^ m) x =
      if Planar.exponentModulus p n ∣ m then (Planar.exponentModulus p n : C) else 0 := by
  classical
  by_cases hdiv : Planar.exponentModulus p n ∣ m
  · have hchar := (teichmullerMulChar_pow_eq_one_iff A hA hcard m).2 hdiv
    rw [hchar, ite_eq_left hdiv, MulChar.sum_one_eq_card_units, Fintype.card_units]
    congr 1
    change Fintype.card K = p ^ n at hcard
    rw [Planar.exponentModulus, ← hcard]
  · rw [ite_eq_right hdiv]
    exact MulChar.sum_eq_zero_of_ne_one
      (fun hchar ↦ hdiv ((teichmullerMulChar_pow_eq_one_iff A hA hcard m).1 hchar))

/-- The character with index `q - 1` is `0` at `0` and `1` on `K^×`. -/
theorem multiplicative_endpoint_top
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (hcard : PlanarDegreeBound.HasFieldOrder p n K) :
    multiplicativeCharacter A (Planar.exponentModulus p n) 0 = 0 ∧
      ∀ x : K, x ≠ 0 →
        multiplicativeCharacter A (Planar.exponentModulus p n) x = 1 := by
  have htop : 0 < Planar.exponentModulus p n := by
    change Fintype.card K = p ^ n at hcard
    rw [Planar.exponentModulus, ← hcard]
    exact Nat.sub_pos_of_lt Fintype.one_lt_card
  constructor
  · simp [multiplicativeCharacter, hA.teichmuller_zero, zero_pow htop.ne']
  · intro x hx
    have hxpow : x ^ Planar.exponentModulus p n = 1 := by
      change x ^ (p ^ n - 1) = 1
      change Fintype.card K = p ^ n at hcard
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    rw [multiplicativeCharacter, ← teichmuller_pow A hA, hxpow,
      hA.teichmuller_one]

end PlanarDegreeBound.Characters
