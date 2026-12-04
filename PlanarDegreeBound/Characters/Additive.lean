module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import PlanarDegreeBound.Arithmetic.Setup

@[expose] public section

/-!
# Additive characters

The character indexed by `u` is the function stored in the arithmetic setup.  This file
proves the finite-sum identities for these characters that the Fourier proof uses.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Characters

universe u v

def additiveCharacter
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (u x : K) : C :=
  A.additiveCharacter u x

/-- The project additive character packaged as mathlib's `AddChar`. -/
def additiveCharacterHom
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (u : K) : AddChar K C where
  toFun := additiveCharacter A u
  map_zero_eq_one' := hA.additive_zero_argument u
  map_add_eq_mul' := hA.additive_add_argument u

@[simp] theorem additiveCharacterHom_apply
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (u x : K) :
    additiveCharacterHom A hA u x = additiveCharacter A u x :=
  rfl

/-- Negating an additive-character index takes the multiplicative inverse. -/
theorem additiveCharacter_neg_index
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (u x : K) :
    additiveCharacter A (-u) x = (additiveCharacter A u x)⁻¹ := by
  unfold additiveCharacter
  apply eq_inv_of_mul_eq_one_left
  rw [← hA.additive_add_index, neg_add_cancel, hA.additive_zero_index]

/-- Negating an additive-character argument takes the multiplicative inverse. -/
theorem additiveCharacter_neg_argument
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (u x : K) :
    additiveCharacter A u (-x) = (additiveCharacter A u x)⁻¹ := by
  unfold additiveCharacter
  apply eq_inv_of_mul_eq_one_left
  rw [← hA.additive_add_argument, neg_add_cancel, hA.additive_zero_argument]

/-- Moving a minus sign between the two arguments of the setup bicharacter. -/
theorem additiveCharacter_neg_index_eq_neg_argument
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (u x : K) :
    additiveCharacter A (-u) x = additiveCharacter A u (-x) := by
  rw [additiveCharacter_neg_index A hA, additiveCharacter_neg_argument A hA]

theorem additiveCharacterHom_ne_one
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    {u : K} (hu : u ≠ 0) :
    additiveCharacterHom A hA u ≠ 1 := by
  rw [AddChar.ne_one_iff]
  obtain ⟨x, hx⟩ := hA.additive_nontrivial hu
  exact ⟨x, hx⟩

theorem additive_orthogonality
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : Arithmetic.SetupData p n K C) (hA : Arithmetic.SetupLaws A)
    (u : K) :
    (u = 0 →
      ∑ x : K, additiveCharacter A u x = (Fintype.card K : C)) ∧
    (u ≠ 0 → ∑ x : K, additiveCharacter A u x = 0) := by
  constructor
  · intro hu
    subst u
    simp [additiveCharacter, hA.additive_zero_index]
  · intro hu
    change ∑ x : K, additiveCharacterHom A hA u x = 0
    exact AddChar.sum_eq_zero_of_ne_one (additiveCharacterHom_ne_one A hA hu)

end PlanarDegreeBound.Characters
