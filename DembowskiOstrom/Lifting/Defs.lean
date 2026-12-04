module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import DembowskiOstrom.Basic.Configurations

@[expose] public section

/-!
# Lifting data

Write-up: `lifting.tex`, Section "The general form of the lifting theorem",
`def:datum`.

The pairs `(x, y)` of families live in `(G → ℝ/ℤ) × (G → ℝ/ℤ)`; the subgroup of
order `r` of the cyclic group `G` (with `r ∣ |G|`) is `{b | r • b = 0}`.
-/

namespace DembowskiOstrom

/-- Pairs of families on `G`. -/
abbrev FamilyPair (G : Type*) := (G → UnitAddCircle) × (G → UnitAddCircle)

/-- `{(x, Γ x) : x ∈ H_{G,σ}}`, the graph of the circulant with coefficients `c` on
the configurations. -/
def circulantGraph {G : Type*} [AddCommGroup G] [Fintype G] (p : ℕ) (σ : G)
    (c : G → ℤ) : Set (FamilyPair G) :=
  {xy | xy.1 ∈ configurations p σ ∧ xy.2 = circulant c xy.1}

/-- `{(x, S^i x + S^j x) : x ∈ H_{G,σ}}`, the graph of a sum of two shifts. -/
def twoShiftGraph {G : Type*} [AddCommGroup G] (p : ℕ) (σ : G) (i j : G) :
    Set (FamilyPair G) :=
  {xy | xy.1 ∈ configurations p σ ∧ xy.2 = shift i xy.1 + shift j xy.1}

/-- `(p, G, σ, U)` is a lifting datum of index `r` and defect `ε`
(write-up: `def:datum`). -/
structure IsLiftingDatum (r : ℕ) (ε : ℝ) (p : ℕ) {G : Type*} [AddCommGroup G]
    [Fintype G] (σ : G) (U : AddSubgroup (FamilyPair G)) : Prop where
  prime : p.Prime
  odd : Odd p
  cyclic : IsAddCyclic G
  dvd_card : r ∣ Fintype.card G
  le_prod : U ≤ (configurations p σ).prod (configurations p σ)
  /-- (L1) `U` is invariant under the diagonal shifts. -/
  shift_mem : ∀ x y, (x, y) ∈ U → ∀ a : G, (shift a x, shift a y) ∈ U
  /-- (L2) `|U| ≥ |H_{G,σ}|`. -/
  card_le : Nat.card (configurations p σ) ≤ Nat.card U
  /-- (L3) the height inequality with defect `ε`. -/
  heightIneq : HeightIneqWithDefect ε (U : Set (FamilyPair G))
  /-- (L4) `U` contains the graph of a sum of two shifts on the configurations that
  are constant on the cosets of the subgroup of order `r`. -/
  twoShift : ∃ i₀ j₀ : G, ∀ x ∈ configurations p σ,
    (∀ g b : G, r • b = 0 → x (g + b) = x g) → (x, shift i₀ x + shift j₀ x) ∈ U

end DembowskiOstrom
