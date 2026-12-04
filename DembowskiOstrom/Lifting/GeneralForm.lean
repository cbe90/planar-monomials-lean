module

public import DembowskiOstrom.Lifting.Defs
public import DembowskiOstrom.Lifting.ProofGeneral

@[expose] public section

/-!
# The general form of the lifting theorem

Write-up: `lifting.tex`, `thm:general` (statement in Section "The general form
of the lifting theorem", proof in Section "Proof of the lifting theorem" from
`prop:graphprop`, `prop:intcirc`, `prop:transfer` and `thm:circulant`).
-/

namespace DembowskiOstrom

/-- Property (a) of `thm:general` for a coefficient family `c`: `Γ = ∑ c_a S^a` is an
integral circulant with `∑ c_a = 2`, `∑ |c_a| ≤ M`, whose graph on `H_{G,σ}` is `U`,
and which satisfies `ht(x) + ht(-Γx) ≥ 1/2` for every `Γ`-generic `x ∈ ℝ^G`. -/
def IsLiftingCirculant {G : Type*} [AddCommGroup G] [Fintype G] (M p : ℕ) (σ : G)
    (U : AddSubgroup (FamilyPair G)) (c : G → ℤ) : Prop :=
  ∑ a, c a = 2 ∧ ∑ a, (c a).natAbs ≤ M ∧
    (U : Set (FamilyPair G)) = circulantGraph p σ c ∧
    ∀ x : G → ℝ, IsGeneric c x → 1 / 2 ≤ realHeight x + realHeight (-(circulant c x))

/-- **General form of the lifting theorem** (write-up: `thm:general`).
For every `r ≥ 1` there are `p(r) ≥ 5`, `ε(r) > 0` and `M(r) ≥ 2` such that for every
lifting datum `(p, G, σ, U)` of index `r` and defect `ε(r)` with `p ≥ p(r)`:
(a) `U` is the graph of an integral circulant `Γ` with the properties of
`IsLiftingCirculant`; (b) if `r = 1`, or `|G|` is odd, or some such `Γ` is invertible,
then `U` is the graph of a sum of two shifts. -/
theorem lifting_general (r : ℕ) (hr : 1 ≤ r) :
    ∃ (pr M : ℕ) (ε : ℝ), 5 ≤ pr ∧ 2 ≤ M ∧ 0 < ε ∧
      ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (σ : G)
        (U : AddSubgroup (FamilyPair G)),
        pr ≤ p → IsLiftingDatum r ε p σ U →
          (∃ c : G → ℤ, IsLiftingCirculant M p σ U c) ∧
          ((r = 1 ∨ Odd (Fintype.card G) ∨
              ∃ c : G → ℤ, IsLiftingCirculant M p σ U c ∧
                Function.Injective (circulant c : (G → ℝ) → (G → ℝ))) →
            ∃ i j : G, (U : Set (FamilyPair G)) = twoShiftGraph p σ i j) := by
  obtain ⟨p₁, ε₁, hε₁, hGP⟩ := graph_property r hr
  obtain ⟨p₃, ε₂, M, hε₂, hM, hIC⟩ := integral_circulant r hr
  obtain ⟨p₄, ε₃, hε₃, hineq⟩ := liftingCoeff_circulant_ineq r hr
  refine ⟨max (max p₁ p₃) (max p₄ 5), M, min ε₁ (min ε₂ ε₃), by omega, hM,
    lt_min hε₁ (lt_min hε₂ hε₃), fun p G _ _ σ U hp hD => ?_⟩
  have hp₁ : p₁ ≤ p := by omega
  have hp₃ : p₃ ≤ p := by omega
  have hp₄ : p₄ ≤ p := by omega
  have hD₁ := hD.mono (min_le_left ε₁ _)
  have hD₂ := hD.mono ((min_le_right ε₁ _).trans (min_le_left ε₂ ε₃))
  have hD₃ := hD.mono ((min_le_right ε₁ _).trans (min_le_right ε₂ ε₃))
  obtain ⟨-, hsum, habs, hU⟩ := hIC p G σ U hp₃ hD₂
  have hc : IsLiftingCirculant M p σ U (liftingCoeff p σ U) :=
    ⟨hsum, habs, hU, hineq p G σ U hp₄ hD₃⟩
  refine ⟨⟨_, hc⟩, fun hcase => ?_⟩
  rcases hcase with h1 | hodd | ⟨c', hc', hinj⟩
  · obtain ⟨i₀, j₀, hL4⟩ := hD.twoShift
    exact ⟨i₀, j₀, (hGP p G σ U hp₁ hD₁).2 h1 i₀ j₀ hL4⟩
  · obtain ⟨i, j, hij⟩ := circulant_theorem_of_isAddCyclic hD.cyclic _ hc.1 hc.2.2.2
      (Or.inl hodd)
    exact ⟨i, j, hc.2.2.1.trans (circulantGraph_eq_twoShiftGraph_of_circulant_eq hij)⟩
  · obtain ⟨i, j, hij⟩ := circulant_theorem_of_isAddCyclic hD.cyclic _ hc'.1 hc'.2.2.2
      (Or.inr hinj)
    exact ⟨i, j, hc'.2.2.1.trans (circulantGraph_eq_twoShiftGraph_of_circulant_eq hij)⟩

end DembowskiOstrom
