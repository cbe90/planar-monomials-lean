module

public import Mathlib.NumberTheory.GaussSum
public import PlanarDegreeBound.Characters.DualBases

@[expose] public section

/-!
# Gauss sums

The sign convention is `G(χ,λ) = -∑_{x≠0} χ(x)λ(x)`.  This file relates it to
Mathlib's `gaussSum`; the valuation of Gauss sums is proved in `Arithmetic.Stickelberger`.
-/

open scoped BigOperators

namespace PlanarDegreeBound.Arithmetic

universe u v

noncomputable def gaussSum
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (u : K) (j : ℕ) : C := by
  classical
  exact -∑ x ∈ (Finset.univ.erase (0 : K)),
    PlanarDegreeBound.Characters.additiveCharacter A u x *
      PlanarDegreeBound.Characters.multiplicativeCharacter A j x

/-- The Gauss sum formed with the inverse multiplicative character. -/
noncomputable def inverseCharacterGaussSum
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (u : K) (j : ℕ) : C :=
  gaussSum A u (PlanarDegreeBound.inverseExponent p n j)

/-- Bridge from the project's sign and zero-excluding convention to mathlib's
generic Gauss sum. -/
theorem gaussSum_eq_neg_mathlibGaussSum
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A) (u : K) (j : ℕ) :
    gaussSum A u j =
      -_root_.gaussSum
        (PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ j)
        (PlanarDegreeBound.Characters.additiveCharacterHom A hA u) := by
  classical
  unfold gaussSum _root_.gaussSum
  congr 1
  calc
    (∑ x ∈ (Finset.univ.erase (0 : K)),
        PlanarDegreeBound.Characters.additiveCharacter A u x *
          PlanarDegreeBound.Characters.multiplicativeCharacter A j x) =
        ∑ x ∈ (Finset.univ.erase (0 : K)),
          (PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ j) x *
            PlanarDegreeBound.Characters.additiveCharacterHom A hA u x := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
          by_cases hj0 : j = 0
          · subst j
            rw [pow_zero, MulChar.one_apply (isUnit_iff_ne_zero.mpr hx0)]
            simp [PlanarDegreeBound.Characters.multiplicativeCharacter]
          · rw [PlanarDegreeBound.Characters.multiplicativeCharacter_eq_pow
              A hA hj0 x]
            simpa only [PlanarDegreeBound.Characters.additiveCharacterHom_apply] using
              mul_comm
                (PlanarDegreeBound.Characters.additiveCharacter A u x)
                ((PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ j) x)
    _ = ∑ x : K,
        (PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ j) x *
          PlanarDegreeBound.Characters.additiveCharacterHom A hA u x := by
          have hzero :
              (PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ j) (0 : K) = 0 :=
            (PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ j).map_zero
          rw [Finset.sum_eq_sum_sdiff_singleton_add
            (Finset.mem_univ (0 : K)), hzero]
          simp

/-- Gauss sums with a nontrivial additive character are nonzero. -/
theorem gaussSum_nonzero
    {p n : ℕ} {K : Type u} {C : Type v}
    [Field K] [Fintype K] [CharP K p] [Field C]
    (A : SetupData p n K C) (hA : SetupLaws A)
    {u : K} (hu : u ≠ 0) (j : ℕ) :
    gaussSum A u j ≠ 0 := by
  have hψ :
      PlanarDegreeBound.Characters.additiveCharacterHom A hA u ≠ 1 :=
    PlanarDegreeBound.Characters.additiveCharacterHom_ne_one A hA hu
  have hprimitive :
      AddChar.IsPrimitive
        (PlanarDegreeBound.Characters.additiveCharacterHom A hA u) :=
    AddChar.IsPrimitive.of_ne_one hψ
  rw [gaussSum_eq_neg_mathlibGaussSum A hA u j]
  by_cases hχ :
      PlanarDegreeBound.Characters.teichmullerMulChar A hA ^ j = 1
  · rw [hχ, _root_.gaussSum_one_left hψ]
    simp
  · exact neg_ne_zero.mpr
      (_root_.gaussSum_ne_zero_of_nontrivial
        (cardCast_ne_zero A hA) hχ hprimitive)

end PlanarDegreeBound.Arithmetic
