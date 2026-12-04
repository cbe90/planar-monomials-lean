module

public import DembowskiOstrom.Basic.CyclicPoly
public import DembowskiOstrom.Sparse.Deduction

@[expose] public section

/-!
# Existence of sparse relations

Write-up: `overview.tex` `thm:sparse` (statement); `fourier.tex` and `sparse.tex`
(proof; the theorem is deduced from `prop:smallE` and `lem:fewterms`).

The theorem is derived from `exists_smallE` (`Sparse/SmallE.lean`) and
`exists_isSparseRelation_of_energy_lt` (`Sparse/Deduction.lean`).
-/

namespace DembowskiOstrom

/-- **Sparse relations** (write-up: `thm:sparse`).  There are absolute
constants `C₁ ≥ 1` and `p₁` such that for every prime `p ≥ p₁`, every `n > p` and
every `d ∈ ℤ/N_nℤ` satisfying (A3) there is a `C₁`-sparse relation for `d`. -/
theorem exists_sparseRelation :
    ∃ C₁ p₁ : ℕ, 1 ≤ C₁ ∧ ∀ p : ℕ, p₁ ≤ p → p.Prime → ∀ n : ℕ, p < n →
      ∀ d : ZMod (p ^ n - 1), SatisfiesA3 p n d →
        ∃ A B : CyclicPoly n, IsSparseRelation p n C₁ d A B := by
  -- Deduction from `prop:smallE` and `lem:fewterms` (write-up: `sparse.tex`, proof of
  -- `thm:sparse`): `C₁ = ⌈4 C_*⌉`, `p₁ = p_*`.
  obtain ⟨C, p₀, hC, hp₀, h⟩ := exists_smallE
  refine ⟨⌈4 * C⌉₊, p₀, Nat.lt_ceil.mpr (by push_cast; linarith), ?_⟩
  intro p hp hpp n hn d hd
  have : NeZero n := ⟨by omega⟩
  obtain ⟨A, hA, hE⟩ := h p hp hpp n hn d hd
  obtain ⟨B, hB⟩ := exists_isSparseRelation_of_energy_lt hpp (hp₀.trans hp) hn hC
    (Nat.le_ceil _) hA hE
  exact ⟨A, B, hB⟩

end DembowskiOstrom
