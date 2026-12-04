module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-!
# The circle `ℝ/ℤ`

Shared conventions for points of `ℝ/ℤ`, which is Mathlib's `UnitAddCircle`.

* `frac ξ` is the fractional part `{ξ} ∈ [0,1)` (write-up notation `\fp{ξ}`).
* The distance `‖ξ‖` to the nearest integer is Mathlib's norm on `UnitAddCircle`
  (`UnitAddCircle.norm_eq : ‖(x : UnitAddCircle)‖ = |x - round x|`).

Write-up reference: Section "Organization and notation" of `introduction.tex`.
-/

namespace DembowskiOstrom

/-- The fractional part `{ξ} ∈ [0,1)` of a point `ξ` of `ℝ/ℤ`. -/
noncomputable def frac (ξ : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 ξ : ℝ)

theorem frac_coe (t : ℝ) : frac (t : UnitAddCircle) = Int.fract t := by
  simp [frac]

end DembowskiOstrom
