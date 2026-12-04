module

public import DembowskiOstrom.Lifting.GeneralForm
public import DembowskiOstrom.Criterion.Tripling

@[expose] public section

/-!
# The constants `p(r)`, `ε(r)` of the general lifting theorem

Write-up: `criterion.tex`, `lem:tripling` ("Let `p(3)` and `ε(3)` be the constants of
`thm:general` for `r = 3`"); also smallradical.tex, `prop:twisted`.
-/

namespace DembowskiOstrom

/-- The constants `p(r) ≥ 5`, `ε(r) > 0` of `thm:general` (derived from
`lifting_general`). -/
theorem exists_hasOddLiftingConstants (r : ℕ) (hr : 1 ≤ r) :
    ∃ (pr : ℕ) (ε : ℝ), 5 ≤ pr ∧ 0 < ε ∧ HasOddLiftingConstants r pr ε := by
  obtain ⟨pr, M, ε, h5, -, hε, H⟩ := lifting_general r hr
  refine ⟨pr, ε, h5, hε, ?_⟩
  intro p G _ _ σ U hp hU hodd
  exact (H p G σ U hp hU).2 (Or.inr (Or.inl hodd))

end DembowskiOstrom
