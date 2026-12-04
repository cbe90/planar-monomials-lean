module

public import DembowskiOstrom.Basic.Exponents
public import DembowskiOstrom.PrimeFactors.FinalProof

@[expose] public section

/-!
# The prime factors of the degree of a minimal counterexample

Write-up: `overview.tex` `prop:primefactors` (statement); `primefactors.tex`
(proof).

The proof below is the final deduction of the write-up ("As `eq:finalineq` holds for
arbitrarily large primes `p`, this is a contradiction"): it combines
`le_finalBound_of_isMinimalCounterexample` (`PrimeFactors/FinalProof.lean`) with
`exists_finalBound_lt` (`PrimeFactors/FinalAsymptotics.lean`).
-/

namespace DembowskiOstrom

/-- **Prime factors of a minimal counterexample** (write-up:
`prop:primefactors`).  There is `p₃` such that for every prime `p ≥ p₃` and every
minimal counterexample `(n, d)` at `p`, every prime factor of `n` exceeds `p`. -/
theorem lt_of_mem_primeFactors_of_isMinimalCounterexample :
    ∃ p₃ : ℕ, ∀ p : ℕ, p₃ ≤ p → p.Prime → ∀ n : ℕ, ∀ d : ZMod (p ^ n - 1),
      IsMinimalCounterexample p n d → ∀ ℓ ∈ n.primeFactors, p < ℓ := by
  obtain ⟨P₀, hP₀⟩ := le_finalBound_of_isMinimalCounterexample
  obtain ⟨P₁, hP₁⟩ := exists_finalBound_lt
  refine ⟨max P₀ P₁, fun p hp hprime n d hd ℓ hℓ => ?_⟩
  by_contra hle
  have h₀ := hP₀ p (le_of_max_le_left hp) hprime n d hd ℓ hℓ (not_lt.mp hle)
  have h₁ := hP₁ p (le_of_max_le_right hp)
  linarith

end DembowskiOstrom
