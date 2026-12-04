module

public import DembowskiOstrom.Lifting.IntegralCirculant
public import DembowskiOstrom.Lifting.Transfer
public import DembowskiOstrom.Lifting.Transport

@[expose] public section

/-!
# Proof of the general form of the lifting theorem: the inequality for `Γ`

Write-up: `lifting.tex`, Section "Proof of the lifting theorem", proof of `thm:general`,
`eq:finalgoal`.

With this file, `lifting_general` (`GeneralForm.lean`) follows from
* `graph_property` (case `r = 1` of (b)),
* `integral_circulant` (the circulant `c = liftingCoeff p σ U` of (a)),
* `liftingCoeff_circulant_ineq` (the inequality in (a)),
* `circulant_theorem_of_isAddCyclic` and
  `circulantGraph_eq_twoShiftGraph_of_circulant_eq` (cases `|G|` odd / `Γ` invertible
  of (b)),
* `IsLiftingDatum.mono` (to combine the constants).
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-- **Sequences of lifting data satisfy `eq:finalgoal` eventually** (write-up: proof of
`thm:general`, `eq:finalgoal`).  For a sequence of lifting data of index `r` with `p_ν → ∞`
and `ε_ν → 0`, some member satisfies `ht(x) + ht(-Γ x) ≥ 1/2` for all `Γ`-generic `x`, where
`Γ` is the circulant with coefficients `liftingCoeff`.  (Transport to `ℤ/t_νℤ` along
`zmodAddCyclicAddEquiv` and `transfer`.) -/
theorem exists_liftingCoeff_circulant_ineq_of_seq (r : ℕ) (hr : 1 ≤ r)
    (D : ℕ → BundledLiftingDatum r) (hp : Tendsto (fun ν => (D ν).p) atTop atTop)
    (hε : Tendsto (fun ν => (D ν).ε) atTop (𝓝 0)) :
    ∃ ν, ∀ x : (D ν).G → ℝ, IsGeneric (liftingCoeff (D ν).p (D ν).σ (D ν).U) x →
      1 / 2 ≤ realHeight x +
        realHeight (-(circulant (liftingCoeff (D ν).p (D ν).σ (D ν).U) x)) := by
  obtain ⟨p₃, ε₂, M, hε₂, -, hIC⟩ := integral_circulant r hr
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hp.eventually_ge_atTop p₃).and (hε.eventually (gt_mem_nhds hε₂)))
  -- the shifted sequence `ν ↦ D (ν + N)`
  set E : ℕ → BundledLiftingDatum r := fun ν => D (ν + N) with hE
  have hIC' : ∀ ν, (∑ a, (liftingCoeff (E ν).p (E ν).σ (E ν).U a).natAbs ≤ M) ∧
      ((E ν).U : Set (FamilyPair (E ν).G)) =
        circulantGraph (E ν).p (E ν).σ (liftingCoeff (E ν).p (E ν).σ (E ν).U) := by
    intro ν
    have h := hN (ν + N) (Nat.le_add_left N ν)
    obtain ⟨-, -, hM, hU⟩ := hIC (E ν).p (E ν).G (E ν).σ (E ν).U h.1
      ((E ν).isLiftingDatum.mono h.2.le)
    exact ⟨hM, hU⟩
  -- transport to `ℤ/t_νℤ`
  set t : ℕ → ℕ := fun ν => Nat.card (E ν).G with ht
  have hne : ∀ ν, NeZero (t ν) := fun ν => ⟨Nat.card_pos.ne'⟩
  set φ : ∀ ν, ZMod (t ν) ≃+ (E ν).G := fun ν =>
    zmodAddCyclicAddEquiv (E ν).isLiftingDatum.cyclic with hφ
  set c : ∀ ν, ZMod (t ν) → ℤ := fun ν =>
    liftingCoeff (E ν).p (E ν).σ (E ν).U ∘ φ ν with hc
  have hmain := transfer M (fun ν => (E ν).p) t (fun ν => (φ ν).symm (E ν).σ)
    (fun ν => (E ν).ε) c (fun ν => (E ν).isLiftingDatum.prime)
    (fun ν => (E ν).isLiftingDatum.odd)
    (fun ν => by
      refine le_of_eq_of_le ?_ (hIC' ν).1
      exact (φ ν).toEquiv.sum_comp
        (fun a => (liftingCoeff (E ν).p (E ν).σ (E ν).U a).natAbs))
    (fun ν => by
      have h := (E ν).isLiftingDatum.heightIneq
      rw [(hIC' ν).2] at h
      exact heightIneqWithDefect_circulantGraph_comp_addEquiv (φ ν) h)
    ((tendsto_add_atTop_iff_nat N).2 hp) ((tendsto_add_atTop_iff_nat N).2 hε)
  obtain ⟨ν, hν⟩ := hmain.exists
  exact ⟨ν + N, circulant_ineq_of_comp_addEquiv (φ ν) hν⟩

/-- **The circulant satisfies the hypothesis of `thm:circulant`** (write-up: proof of
`thm:general`, `eq:finalgoal`).  For every `r ≥ 1` there are `p₄(r)` and `ε₃(r) > 0` such
that for every lifting datum of index `r` and defect `ε₃(r)` with `p ≥ p₄(r)`, the
circulant `Γ = ∑_a c_a S^a`, `c = liftingCoeff p σ U`, satisfies `ht(x) + ht(-Γ x) ≥ 1/2`
for every `Γ`-generic `x ∈ ℝ^G`.  (By contradiction: a sequence of counterexamples
(`exists_bounds_of_forall_seq`), `integral_circulant`, transport to `ℤ/t_νℤ` along
`zmodAddCyclicAddEquiv` (`heightIneqWithDefect_circulantGraph_comp_addEquiv`,
`circulant_ineq_of_comp_addEquiv`) and `transfer`.) -/
theorem liftingCoeff_circulant_ineq (r : ℕ) (hr : 1 ≤ r) :
    ∃ (p₄ : ℕ) (ε₃ : ℝ), 0 < ε₃ ∧
      ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (σ : G)
        (U : AddSubgroup (FamilyPair G)), p₄ ≤ p → IsLiftingDatum r ε₃ p σ U →
          ∀ x : G → ℝ, IsGeneric (liftingCoeff p σ U) x →
            1 / 2 ≤ realHeight x + realHeight (-(circulant (liftingCoeff p σ U) x)) := by
  obtain ⟨p₀, ε₀, hε₀, H⟩ := exists_bounds_of_forall_seq r
    (fun D => ∀ x : D.G → ℝ, IsGeneric (liftingCoeff D.p D.σ D.U) x →
      1 / 2 ≤ realHeight x + realHeight (-(circulant (liftingCoeff D.p D.σ D.U) x)))
    (exists_liftingCoeff_circulant_ineq_of_seq r hr)
  refine ⟨p₀, ε₀, hε₀, fun p G _ _ σ U hp hD => ?_⟩
  exact H ⟨G, p, σ, U, ε₀, hD⟩ hp le_rfl

end DembowskiOstrom
