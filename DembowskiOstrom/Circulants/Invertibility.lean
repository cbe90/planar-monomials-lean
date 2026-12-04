module

public import Mathlib.Algebra.Module.Submodule.Union
public import DembowskiOstrom.Circulants.Setting
public import DembowskiOstrom.Circulants.Sawtooth

@[expose] public section

/-!
# Invertibility

Write-up: `circulants.tex`, Section "Invertibility", label `lem:singular`: a circulant
satisfying the standing assumptions is invertible when `t` is odd.

The proof of `lem:singular` is split into three steps:
1. `exists_circulant_eq_zero_forall_ne_zero`: a kernel vector `z` without vanishing
   coordinates (uses only shift invariance of the kernel);
2. `CirculantSetting.sum_sawtooth_eq_zero_of_circulant_eq_zero`: `∑_g ψ(u z_g) = 0`
   (the analytic step, testing `eq:test` at `x = 𝟏/2 ± u z - ε 𝟏`);
3. `even_card_of_coordMult_eq_coordMult_neg`: counting via `lem:multiset`(a).
-/

namespace DembowskiOstrom

variable {t : ℕ} [NeZero t]

/-- **A kernel vector with no zero coordinate** (write-up: first paragraph of the proof
of `lem:singular`, circulants.tex).  If the integral circulant `Γ` is not injective on
`ℝ^{ℤ/tℤ}`, there is `z` with `Γ z = 0` and `z_g ≠ 0` for all `g`.  (No hypothesis on
the coefficients is needed: the kernel is shift invariant, and a real vector space is
not a finite union of proper subspaces.) -/
theorem exists_circulant_eq_zero_forall_ne_zero (c : ZMod t → ℤ)
    (hc : ¬ Function.Injective (circulant c : (ZMod t → ℝ) → (ZMod t → ℝ))) :
    ∃ z : ZMod t → ℝ, circulant c z = 0 ∧ ∀ g, z g ≠ 0 := by
  set L := realCirculantLinearMap (fun a ↦ (c a : ℝ))
  have hL : ∀ x, L x = circulant c x := fun x ↦ (circulant_eq_realCirculant c x).symm
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : ZMod t → ℝ, circulant c x = circulant c y ∧ x ≠ y := by
    simp only [Function.Injective, not_forall] at hc
    obtain ⟨x, y, h1, h2⟩ := hc
    exact ⟨x, y, h1, h2⟩
  have hz0 : L (x - y) = 0 := by rw [map_sub, hL, hL, hxy, sub_self]
  obtain ⟨h, hh⟩ : ∃ h, (x - y) h ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hne (sub_eq_zero.mp (funext hall))
  have hshift : ∀ a, shift a (x - y) ∈ LinearMap.ker L := by
    intro a
    rw [LinearMap.mem_ker]
    show realCirculant _ (shift a (x - y)) = 0
    rw [realCirculant_shift]
    have : realCirculant (fun a ↦ (c a : ℝ)) (x - y) = 0 := hz0
    rw [this]
    rfl
  obtain ⟨z, hzker, hz⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (LinearMap.ker L) (fun g ↦ (LinearMap.proj g : (ZMod t → ℝ) →ₗ[ℝ] ℝ)) fun g ↦
      ⟨shift (h - g) (x - y), hshift _, by
        simp only [LinearMap.proj_apply, shift, add_sub_cancel]
        exact hh⟩
  refine ⟨z, ?_, fun g ↦ hz g⟩
  rw [← hL]
  exact hzker

/-- **Even cardinality from symmetric multiplicities** (write-up: last display of the
proof of `lem:singular`, circulants.tex).  If no coordinate of `v` vanishes and
`n_β(v) = n_{-β}(v)` for all `β > 0`, then the number of coordinates is even. -/
theorem even_card_of_coordMult_eq_coordMult_neg {X : Type*} [Fintype X] (v : X → ℝ)
    (hv : ∀ g, v g ≠ 0) (h : ∀ β : ℝ, 0 < β → coordMult v β = coordMult v (-β)) :
    Even (Fintype.card X) := by
  have h' := sum_comp_eq_sum_posAbsValues v (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h'
  have h0 : coordMult v 0 = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun g _ ↦ hv g)
  rw [h0, zero_add] at h'
  rw [h', Finset.sum_congr rfl fun β hβ ↦ by
    rw [← h β (Finset.mem_filter.mp hβ).2, ← two_mul], ← Finset.mul_sum]
  exact even_two_mul _

namespace CirculantSetting

variable (S : CirculantSetting t)

/-- **Sawtooth sums over a kernel vector vanish** (write-up: second paragraph of the
proof of `lem:singular`, circulants.tex).  If `Γ z = 0` and no `u z_g` lies in
`ℤ + 1/2`, then `∑_g ψ(u z_g) = 0`.  (Obtained by applying `eq:test` to
`x = 𝟏/2 + ϑ u z - ε 𝟏` for `ϑ = ±1` and letting `ε → 0`.) -/
theorem sum_sawtooth_eq_zero_of_circulant_eq_zero (z : ZMod t → ℝ)
    (hz : circulant S.c z = 0) (u : ℝ) (hu : ∀ g, ¬ IsHalfInteger (u * z g)) :
    ∑ g, sawtooth (u * z g) = 0 := by
  have key : ∀ θ : ℝ, (∀ g, ¬ IsHalfInteger (θ * (u * z g))) →
      0 ≤ ∑ g, sawtooth (θ * (u * z g)) := by
    intro θ hθ
    have hw0 : circulant S.c (fun g ↦ θ * (u * z g)) = 0 := by
      funext g
      rw [circulant_apply_eq_sum]
      have h0 := congrFun hz g
      rw [circulant_apply_eq_sum] at h0
      simp only [Pi.zero_apply] at h0 ⊢
      rw [show ∑ a, (S.c a : ℝ) * (θ * (u * z (g + a))) =
          θ * u * ∑ a, (S.c a : ℝ) * z (g + a) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring, h0, mul_zero]
    have h := S.le_sum_of_half_add_sub_mul (fun g ↦ θ * (u * z g)) (fun _ ↦ 1)
      (fun g ↦ Int.fract (1 / 2 + θ * (u * z g)))
      (fun g ↦ Or.inl ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h ↦
        hθ g (isHalfInteger_iff_fract_eq_zero.mpr h.symm), rfl⟩)
      (fun g ↦ Or.inr (by rw [S.circulant_one]; norm_num))
    rw [hw0] at h
    simp only [Pi.zero_apply, neg_zero, Int.fract_zero, Finset.sum_const_zero, add_zero,
      fract_half_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul] at h
    linarith
  have hpos := key 1 fun g ↦ by rw [one_mul]; exact hu g
  have hneg := key (-1) fun g ↦ by rw [neg_one_mul, isHalfInteger_neg_iff]; exact hu g
  simp only [one_mul] at hpos
  simp only [neg_one_mul] at hneg
  rw [Finset.sum_congr rfl fun g _ ↦ sawtooth_neg (hu g), Finset.sum_neg_distrib] at hneg
  linarith

/-- **A singular circulant has even size** (write-up: `lem:singular`, circulants.tex).
If `Γ` is not invertible (not injective on `ℝ^{ℤ/tℤ}`), then `t` is even. -/
theorem even_of_not_injective
    (h : ¬ Function.Injective (circulant S.c : (ZMod t → ℝ) → (ZMod t → ℝ))) :
    Even t := by
  obtain ⟨z, hz, hz0⟩ := exists_circulant_eq_zero_forall_ne_zero S.c h
  have hmult := coordMult_eq_coordMult_neg_of_sum_sawtooth_eq_zero z
    {u : ℝ | ∃ g, IsHalfInteger (u * z g)} (countable_setOf_isHalfInteger_mul z)
    fun u hu ↦ S.sum_sawtooth_eq_zero_of_circulant_eq_zero z hz u fun g hg ↦ hu ⟨g, hg⟩
  have := even_card_of_coordMult_eq_coordMult_neg z hz0 hmult
  rwa [ZMod.card] at this

/-- **Odd size forces invertibility** (write-up: `lem:singular`, contrapositive, as used
in the proof of `thm:circulant`, circulants.tex). -/
theorem injective_of_odd (ht : Odd t) :
    Function.Injective (circulant S.c : (ZMod t → ℝ) → (ZMod t → ℝ)) := by
  by_contra h
  exact (Nat.not_even_iff_odd.mpr ht) (S.even_of_not_injective h)

end CirculantSetting

end DembowskiOstrom
