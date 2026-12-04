module

public import DembowskiOstrom.Basic.Configurations
public import DembowskiOstrom.Circulants.Proof
public import DembowskiOstrom.Circulants.Converse

@[expose] public section

/-!
# The circulant theorem

Write-up: `overview.tex` `thm:circulant` (statement); `circulants.tex` (proof).

Notation: for `c : ZMod t → ℤ`, `circulant c` is `Γ = ∑_a c_a S^a` acting on `ℝ^{ℤ/tℤ}`
by `(Γ x)_g = ∑_a c_a x_{g+a}`; `IsGeneric c x` means no coordinate of `x` or
`Γ x` is an integer (`def:generic`).
-/

namespace DembowskiOstrom

/-- **Circulant theorem** (write-up: `thm:circulant`).  Let
`Γ = ∑_{a ∈ ℤ/tℤ} c_a S^a` be an integral circulant with `∑ c_a = 2` such that
`∑_g {x_g} + ∑_g {-(Γx)_g} ≥ t/2` for every `Γ`-generic `x ∈ ℝ^{ℤ/tℤ}`.  If `t` is
odd or `Γ` is invertible, then `Γ = S^a + S^b` for some `a, b`. -/
theorem circulant_theorem (t : ℕ) [NeZero t] (c : ZMod t → ℤ) (hsum : ∑ a, c a = 2)
    (hineq : ∀ x : ZMod t → ℝ, IsGeneric c x →
      (t : ℝ) / 2 ≤ ∑ g, Int.fract (x g) + ∑ g, Int.fract (-(circulant c x g)))
    (hinv : Odd t ∨ Function.Injective (circulant c : (ZMod t → ℝ) → (ZMod t → ℝ))) :
    ∃ a b : ZMod t, ∀ x : ZMod t → ℝ, circulant c x = shift a x + shift b x := by
  -- Write-up: proof of `thm:circulant` in Section "Proof of Theorem `thm:circulant` and
  -- its converse", circulants.tex.
  have htest : ∀ x : ZMod t → ℝ, IsGeneric c x →
      1 / 2 ≤ realHeight x + realHeight (-(circulant c x)) :=
    fun x hx => (half_le_realHeight_add_iff c x).2 (hineq x hx)
  let S₀ : CirculantSetting t := ⟨c, hsum, htest⟩
  have hinj : Function.Injective (circulant c : (ZMod t → ℝ) → (ZMod t → ℝ)) :=
    hinv.elim S₀.injective_of_odd id
  obtain ⟨α, hl, hr⟩ := circulant_exists_inverse c hinj
  let S : InvertibleCirculantSetting t :=
    { c := c, sum_eq_two := hsum, test := htest, alpha := α,
      alpha_left_inv := hl, alpha_right_inv := hr }
  exact S.exists_shift_add_shift

end DembowskiOstrom
