module

public import DembowskiOstrom.Planarity.PrimeField
public import DembowskiOstrom.Planarity.GcdCondition
public import DembowskiOstrom.Planarity.DegreeBound

@[expose] public section

/-!
# Exponents of planar monomials are admissible

Write-up: `overview.tex`, `prop:reduction`.  This is the only place where planarity
enters the classification; the three conditions are proved in
`Planarity/PrimeField.lean` (A1), `Planarity/GcdCondition.lean` (A2) and
`Planarity/DegreeBound.lean` (A3).
-/

namespace DembowskiOstrom

/-- **Exponents of planar monomials are admissible**
(write-up: `prop:reduction`). -/
theorem isAdmissible_of_isPlanarFn {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) (h : IsPlanarFn (fun x : GaloisField p n ↦ x ^ d)) :
    IsAdmissible p n (d : ZMod (p ^ n - 1)) :=
  ⟨satisfiesA1_of_isPlanarFn hp hn hd h, satisfiesA2_of_isPlanarFn hp hn hd h,
    satisfiesA3_of_isPlanarFn hp hn hd h⟩

end DembowskiOstrom
