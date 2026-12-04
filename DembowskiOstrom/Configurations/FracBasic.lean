module

public import Mathlib.Algebra.Order.Floor.Ring
public import DembowskiOstrom.Basic.Circle

@[expose] public section

/-!
# Basic facts about `ℝ/ℤ` and the fractional part

Write-up: notation `{ξ}` of `introduction.tex` (Section "Organization and notation"),
used throughout `digits.tex`.  Small lemmas shared by the files of the chapter
"Digit sums and admissible exponents": `frac ξ ∈ [0, 1)`, `↑(frac ξ) = ξ`, integers
vanish in `ℝ/ℤ`.
-/

namespace DembowskiOstrom

/-- Integers are `0` in `ℝ/ℤ` (notation, `introduction.tex`). -/
theorem coe_intCast_unitAddCircle (k : ℤ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨k, by simp⟩

/-- Natural numbers are `0` in `ℝ/ℤ` (notation, `introduction.tex`). -/
theorem coe_natCast_unitAddCircle (k : ℕ) : ((k : ℝ) : UnitAddCircle) = 0 := by
  have := coe_intCast_unitAddCircle k
  exact_mod_cast this

/-- Two reals that differ by an integer have the same class in `ℝ/ℤ`. -/
theorem coe_eq_coe_of_sub_eq_intCast {t t' : ℝ} {k : ℤ} (h : t - t' = k) :
    (t : UnitAddCircle) = (t' : UnitAddCircle) := by
  have : t = t' + k := by linarith
  rw [this, AddCircle.coe_add, coe_intCast_unitAddCircle, add_zero]

/-- `0 ≤ {ξ}` (notation `{ξ}`, `introduction.tex`). -/
theorem frac_nonneg (ξ : UnitAddCircle) : 0 ≤ frac ξ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  exact (frac_coe t).symm ▸ Int.fract_nonneg t

/-- `{ξ} < 1` (notation `{ξ}`, `introduction.tex`). -/
theorem frac_lt_one (ξ : UnitAddCircle) : frac ξ < 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  exact (frac_coe t).symm ▸ Int.fract_lt_one t

/-- `{ξ}` represents `ξ` (notation `{ξ}`, `introduction.tex`). -/
theorem coe_frac (ξ : UnitAddCircle) : ((frac ξ : ℝ) : UnitAddCircle) = ξ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  rw [frac_coe]
  exact coe_eq_coe_of_sub_eq_intCast (k := -⌊t⌋) (by rw [← Int.self_sub_floor]; push_cast; ring)

/-- `{ξ} = s` for the representative `s ∈ [0, 1)` of `ξ`. -/
theorem frac_eq_of_mem_Ico {ξ : UnitAddCircle} {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1)
    (h : (s : UnitAddCircle) = ξ) : frac ξ = s := by
  rw [← h, frac_coe, Int.fract_eq_self.mpr ⟨h0, h1⟩]

/-- `{0} = 0`. -/
theorem frac_zero : frac (0 : UnitAddCircle) = 0 := by
  have := frac_coe 0
  simpa using this

/-- `{ξ} = 0 ↔ ξ = 0`. -/
theorem frac_eq_zero_iff (ξ : UnitAddCircle) : frac ξ = 0 ↔ ξ = 0 := by
  constructor
  · intro h
    rw [← coe_frac ξ, h, AddCircle.coe_zero]
  · rintro rfl
    exact frac_zero

/-- `{-ξ} = 1 - {ξ}` for `ξ ≠ 0`. -/
theorem frac_neg_of_ne_zero {ξ : UnitAddCircle} (hξ : ξ ≠ 0) : frac (-ξ) = 1 - frac ξ := by
  have h0 : frac ξ ≠ 0 := fun h ↦ hξ ((frac_eq_zero_iff ξ).mp h)
  have hpos : 0 < frac ξ := lt_of_le_of_ne (frac_nonneg ξ) (Ne.symm h0)
  apply frac_eq_of_mem_Ico (by linarith [frac_lt_one ξ]) (by linarith)
  rw [AddCircle.coe_sub, coe_frac]
  have : ((1 : ℝ) : UnitAddCircle) = 0 := by exact_mod_cast coe_natCast_unitAddCircle 1
  rw [this, zero_sub]

/-- `{t} = Int.fract t` as a function on `ℝ`, composed with the projection. -/
theorem frac_comp_coe : (fun t : ℝ ↦ frac (t : UnitAddCircle)) = Int.fract := by
  funext t
  exact frac_coe t

end DembowskiOstrom
