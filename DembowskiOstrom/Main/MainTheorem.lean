module

public import DembowskiOstrom.Main.NoCounterexample
public import DembowskiOstrom.Planarity.Reduction
public import DembowskiOstrom.Planarity.CoulterMatthews

@[expose] public section

/-!
# The main theorem

Write-up: `introduction.tex` (Main Theorem); `overview.tex`, Section "Proof of the
main theorem" (`proof of the main theorem`, after `eq:goal`).

`Solution.lean` derives `DembowskiOstrom.planar_monomial_exponent_of_large_characteristic`
from `planar_monomial_classification`; `IsPlanarFn` is definitionally the
`IsPlanar` of `Challenge.lean`.
-/

namespace DembowskiOstrom

/-- **Main theorem** (write-up: Main Theorem).  Same statement as
`planar_monomial_exponent_of_large_characteristic` in `Challenge.lean`, with
`IsPlanarFn` for `IsPlanar`.  Proof: `isAdmissible_of_isPlanarFn` and
`noCounterexampleAt_of_large` give `d ≡ p^i + p^j` for some `i ≤ j < n`;
`isPlanarFn_pow_iff_of_modEq` gives both directions of the equivalence.  Take
`k = max k₀ 5` (the planarity results assume `5 ≤ p`). -/
theorem planar_monomial_classification :
    ∃ k : ℕ, ∀ p ≥ k, ∀ [Fact p.Prime], ∀ n > 0, ∀ d > 0,
      IsPlanarFn (fun x : GaloisField p n ↦ x ^ d) ↔
        ∃ i j : ℕ, i ≤ j ∧ j < n ∧
          d ≡ p ^ i + p ^ j [MOD p ^ n - 1] ∧
          Odd (n / Nat.gcd (j - i) n) := by
  obtain ⟨k₀, hk₀⟩ := noCounterexampleAt_of_large
  refine ⟨max k₀ 5, ?_⟩
  intro p hp _ n hn d hd
  have hp5 : 5 ≤ p := le_of_max_le_right hp
  have hpk : k₀ ≤ p := le_of_max_le_left hp
  constructor
  · intro hplanar
    have hadm := isAdmissible_of_isPlanarFn hp5 hn hd hplanar
    obtain ⟨i, j, hij, hjn, heq⟩ := hk₀ p hpk Fact.out n hn _ hadm
    have hmod : d ≡ p ^ i + p ^ j [MOD p ^ n - 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      exact heq
    exact ⟨i, j, hij, hjn, hmod,
      (isPlanarFn_pow_iff_of_modEq p hp5 n d i j hn hd hij hmod).mp hplanar⟩
  · rintro ⟨i, j, hij, -, hmod, hodd⟩
    exact (isPlanarFn_pow_iff_of_modEq p hp5 n d i j hn hd hij hmod).mpr hodd

end DembowskiOstrom
