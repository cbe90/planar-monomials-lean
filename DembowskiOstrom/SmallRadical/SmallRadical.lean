module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import DembowskiOstrom.Basic.CyclicPoly
public import DembowskiOstrom.Basic.Arith
public import DembowskiOstrom.SmallRadical.Descent

@[expose] public section

/-!
# Minimal counterexamples have large radical

Write-up: `overview.tex` `prop:smallradical` (statement); `localization.tex` and
`smallradical.tex` (proof).

The write-up allows a real `C ≥ 1`; natural `C` suffices (see `IsSparseRelation`).

The proof is the final contradiction: the constant `p₄` is chosen so that `p ≥ p₇`,
`p ≥ 2^50` and `ln p ≥ 16 c₂` (`eq:pfour`); if `ln rad(n) ≤ β K(p, n)`, then
`SmallRadHyp.isDOExponent` (Steps 1–9, `SmallRadical/Descent`) shows that `d` is a DO exponent,
contradicting the counterexample property.
-/

namespace DembowskiOstrom

/-- **Small radical** (write-up: `prop:smallradical`).  For all `β ≥ 1`
and `C ≥ 1` there is `p₄(β, C)` such that: if `p ≥ p₄` is prime, `(n, d)` is a minimal
counterexample at `p` all of whose prime factors exceed `p`, and there is a
`C`-sparse relation for `d`, then `ln rad(n) > β K(p, n)`. -/
theorem log_radical_gt_of_isMinimalCounterexample (β : ℝ) (hβ : 1 ≤ β) (C : ℕ)
    (hC : 1 ≤ C) :
    ∃ p₄ : ℕ, ∀ p : ℕ, p₄ ≤ p → p.Prime → ∀ n : ℕ, ∀ d : ZMod (p ^ n - 1),
      IsMinimalCounterexample p n d → (∀ ℓ ∈ n.primeFactors, p < ℓ) →
      (∃ A B : CyclicPoly n, IsSparseRelation p n C d A B) →
      β * sparsityParam p n < Real.log (radical n) := by
  obtain ⟨p₇, h₇⟩ := exists_isTwistedThreshold
  refine ⟨max (max p₇ (2 ^ 50)) ⌈Real.exp (16 * SmallRadical.srC2 β C)⌉₊, ?_⟩
  intro p hp hprime n d hmin hgt ⟨A, B, hAB⟩
  by_contra hle
  rw [not_lt] at hle
  have hp₇ : p₇ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hp
  have hp50 : 2 ^ 50 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hp
  have hpexp : ⌈Real.exp (16 * SmallRadical.srC2 β C)⌉₊ ≤ p := le_trans (le_max_right _ _) hp
  have hlog : 16 * SmallRadical.srC2 β C ≤ Real.log p := by
    have h1 : Real.exp (16 * SmallRadical.srC2 β C) ≤ p := Nat.ceil_le.1 hpexp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    rw [← Real.exp_le_exp, Real.exp_log hp0]
    exact h1
  have hH : SmallRadical.SmallRadHyp β C p n d A B :=
    ⟨hβ, hC, hprime, hp50, hlog, hmin, hgt, hAB, hle⟩
  exact hmin.1.2.2 (hH.isDOExponent h₇ hp₇)

end DembowskiOstrom
