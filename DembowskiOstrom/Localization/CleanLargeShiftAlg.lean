module

public import DembowskiOstrom.Localization.CleanCommon

@[expose] public section

/-!
# The clean clusters, large shift: the identity and the relation

Write-up: `localization.tex`, Section "The clean clusters" (`sec:clean`), proof of
`prop:clean`(b), first half: "An identity" (`eq:tworelations`), the width and collected
form of `Δ̃`, and the relation `(ξ, η' + G + X^{\tilde t} G)`.

Notation of the proof (heads `s`, `s'`): `\tilde b = D.tildeB s`, `\tilde c = D.tildeC s`,
`\tilde b' = D.tildeB s'`, `\tilde c' = D.tildeC s'`,
`Δ̃ = \tilde b \tilde c' - \tilde b' \tilde c` (`deltaB`), `B^𝔠` (`away`), `Γ` (`gammaB`),
`Ψ` (`psiB`), `ξ = Z A Γ` (`xiB`), `η' = Z Ψ` (`etaB`), `𝓔 = 𝓔₀ ∪ (𝓔₀ + t)` (`EB`).
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

namespace ClusterData

/-- `B^𝔠`: the terms `B_j X^j` of `B` with `j̄ ∉ 𝔠` and `j̄ - t ∉ 𝔠` (write-up: proof of
`prop:clean`(b), "An identity"). -/
noncomputable def away (D : ClusterData p n n₀ R) (s : ZMod n₀) : CyclicPoly n :=
  restrictAway n₀ D.t (D.cluster s) D.B

/-- `Δ̃ = \tilde b \tilde c' - \tilde b' \tilde c` (write-up: proof of `prop:clean`(b)). -/
noncomputable def deltaB (D : ClusterData p n n₀ R) (s s' : ZMod n₀) : CyclicPoly n :=
  D.tildeB s * D.tildeC s' - D.tildeB s' * D.tildeC s

/-- `Γ = X^{-\tilde s}(\tilde c' - \tilde b') + X^{-\tilde s'}(\tilde b - \tilde c)`
(write-up: proof of `prop:clean`(b)). -/
noncomputable def gammaB (D : ClusterData p n n₀ R) (s s' : ZMod n₀) : CyclicPoly n :=
  xPow (-liftRes n s) * (D.tildeC s' - D.tildeB s') +
    xPow (-liftRes n s') * (D.tildeB s - D.tildeC s)

/-- `Ψ = (\tilde c' - \tilde b') X^{-\tilde s} B^𝔠 + (\tilde b - \tilde c) X^{-\tilde s'} B^{𝔠'}`
(write-up: proof of `prop:clean`(b)). -/
noncomputable def psiB (D : ClusterData p n n₀ R) (s s' : ZMod n₀) : CyclicPoly n :=
  (D.tildeC s' - D.tildeB s') * (xPow (-liftRes n s) * D.away s) +
    (D.tildeB s - D.tildeC s) * (xPow (-liftRes n s') * D.away s')

/-- `ξ = Z A Γ` (write-up: proof of `prop:clean`(b)). -/
noncomputable def xiB (D : ClusterData p n n₀ R) (s s' : ZMod n₀) (Z : CyclicPoly n) :
    CyclicPoly n :=
  Z * D.A * D.gammaB s s'

/-- `η' = Z Ψ` (write-up: proof of `prop:clean`(b)). -/
noncomputable def etaB (D : ClusterData p n n₀ R) (s s' : ZMod n₀) (Z : CyclicPoly n) :
    CyclicPoly n :=
  Z * D.psiB s s'

/-- `𝓔 = 𝓔₀ ∪ (𝓔₀ + t)` (write-up: proof of `prop:clean`(b)). -/
def EB (D : ClusterData p n n₀ R) : Finset (ZMod n₀) :=
  D.E0 ∪ D.E0.image (· + D.t)

variable {D : ClusterData p n n₀ R}

/-- The coefficients of `restrictAway`. -/
theorem coeff_restrictAway (t : ZMod n₀) (K : Finset (ZMod n₀)) (E : CyclicPoly n) (j : ZMod n) :
    (restrictAway n₀ t K E).coeff j =
      if residue n₀ j ∉ K ∧ residue n₀ j - t ∉ K then E.coeff j else 0 := by
  unfold restrictAway
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

/-- The width of a difference. -/
theorem hasWidthLE_sub {k : ℕ} {E E' : CyclicPoly n} (hE : HasWidthLE n₀ k E)
    (hE' : HasWidthLE n₀ k E') : HasWidthLE n₀ k (E - E') := by
  intro j hj
  rw [mem_supp_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hj
  by_cases h : E.coeff j = 0
  · rw [h, zero_sub, neg_ne_zero] at hj
    exact hE' j (mem_supp_iff.mpr hj)
  · exact hE j (mem_supp_iff.mpr h)

/-- **Splitting `B` at a cluster** (write-up: step in proof of `prop:clean`(b), "An
identity"): if `|t| > v`, then `B = B_𝔠 + X^{\tilde t} B'_𝔠 + B^𝔠`. -/
theorem IsValid.B_eq_partB_add_away (hD : D.IsValid) (ht : D.v < cabs D.t) {s : ZMod n₀}
    (_hs : s ∈ D.heads) : D.B = D.partB s + xPow D.tt * D.partB' s + D.away s := by
  have hS' := hD.loc.toSubringSetup
  have := hS'.neZero
  have hdvd := hS'.dvd
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ ?_)
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [partB, partB', away, coeff_restrictRes, coeff_xPow_mul, coeff_restrictRes,
    coeff_restrictAway, B', coeff_xPow_mul, sub_neg_eq_add, sub_add_cancel,
    residue_sub hdvd, hD.loc.residue_tt]
  -- no exponent has both `j̄ ∈ 𝔠` and `j̄ - t ∈ 𝔠`
  have hnot : ¬ (residue n₀ j ∈ D.cluster s ∧ residue n₀ j - D.t ∈ D.cluster s) := by
    rintro ⟨h1, h2⟩
    obtain ⟨k₁, hk₁, e₁⟩ := hD.exists_of_mem_cluster h1
    obtain ⟨k₂, hk₂, e₂⟩ := hD.exists_of_mem_cluster h2
    have : D.t = (((k₁ : ℤ) - k₂ : ℤ) : ZMod n₀) := by
      push_cast
      linear_combination e₁ - e₂
    have hc := cabs_intCast_le (m := n₀) ((k₁ : ℤ) - k₂)
    rw [← this] at hc
    omega
  by_cases h1 : residue n₀ j ∈ D.cluster s
  · have h2 : residue n₀ j - D.t ∉ D.cluster s := fun h2 ↦ hnot ⟨h1, h2⟩
    simp [h1, h2]
  · by_cases h2 : residue n₀ j - D.t ∈ D.cluster s
    · simp [h1, h2]
    · simp [h1, h2]

/-- **Two relations** (write-up: `eq:tworelations`): if `|t| > v`, then
`B Γ = (1 + X^{\tilde t}) Δ̃ + Ψ`. -/
theorem IsValid.B_mul_gammaB (hD : D.IsValid) (ht : D.v < cabs D.t) {s s' : ZMod n₀}
    (hs : s ∈ D.heads) (hs' : s' ∈ D.heads) :
    D.B * D.gammaB s s' = (1 + xPow D.tt) * D.deltaB s s' + D.psiB s s' := by
  have h1 : xPow (-liftRes n s) * D.B =
      D.tildeB s + xPow D.tt * D.tildeC s + xPow (-liftRes n s) * D.away s := by
    conv_lhs => rw [hD.B_eq_partB_add_away ht hs]
    unfold tildeB tildeC
    ring
  have h2 : xPow (-liftRes n s') * D.B =
      D.tildeB s' + xPow D.tt * D.tildeC s' + xPow (-liftRes n s') * D.away s' := by
    conv_lhs => rw [hD.B_eq_partB_add_away ht hs']
    unfold tildeB tildeC
    ring
  unfold gammaB deltaB psiB
  calc D.B * (xPow (-liftRes n s) * (D.tildeC s' - D.tildeB s') +
        xPow (-liftRes n s') * (D.tildeB s - D.tildeC s))
      = (xPow (-liftRes n s) * D.B) * (D.tildeC s' - D.tildeB s') +
          (xPow (-liftRes n s') * D.B) * (D.tildeB s - D.tildeC s) := by ring
    _ = _ := by
        rw [h1, h2]
        ring

/-- **Width and collected form of `Δ̃`** (write-up: step in proof of `prop:clean`(b)):
`Δ̃` has width at most `2v`, and `Δ̃° = b_𝔠 c_𝔠' - b_𝔠' c_𝔠`. -/
theorem IsValid.deltaB_width_collected (hD : D.IsValid) {s s' : ZMod n₀} (hs : s ∈ D.heads)
    (hs' : s' ∈ D.heads) :
    HasWidthLE n₀ (2 * D.v) (D.deltaB s s') ∧
      collected n₀ R p (D.deltaB s s') =
        D.coeffB s * D.coeffC s' - D.coeffB s' * D.coeffC s := by
  have hS' := hD.loc.toSubringSetup
  have hvn : D.v + D.v < n₀ := by
    have := hD.v_le_V1
    have := hD.n₀_ge
    have := hS'.n₀_pos
    omega
  have hb := hD.hasWidthLE_tildeB hs
  have hc := hD.hasWidthLE_tildeC hs
  have hb' := hD.hasWidthLE_tildeB hs'
  have hc' := hD.hasWidthLE_tildeC hs'
  refine ⟨?_, ?_⟩
  · rw [two_mul]
    exact hasWidthLE_sub (hasWidthLE_mul hS' hb hc' hvn) (hasWidthLE_mul hS' hb' hc hvn)
  · unfold deltaB coeffB coeffC
    rw [show collected n₀ R p (D.tildeB s * D.tildeC s' - D.tildeB s' * D.tildeC s) =
        collected n₀ R p (D.tildeB s * D.tildeC s') - collected n₀ R p (D.tildeB s' * D.tildeC s)
        from map_sub (collectedHom n₀ R p n) _ _,
      collected_mul hS' hb hc' hvn, collected_mul hS' hb' hc hvn]

/-- **The relation of part (b)** (write-up: step in proof of `prop:clean`(b)): if
`(Z Δ̃)(p) = G(p)`, then `(ξ, η' + G + X^{\tilde t} G)` is a relation for `d`. -/
theorem IsValid.isRelation_xiB (hD : D.IsValid) (ht : D.v < cabs D.t) {s s' : ZMod n₀}
    (hs : s ∈ D.heads) (hs' : s' ∈ D.heads) {Z : CyclicPoly n} {G : CyclicPoly R}
    (hZG : evalAtP p n (Z * D.deltaB s s') = evalAtP p n (incl n n₀ G)) :
    IsRelation p n D.d (D.xiB s s' Z)
      (D.etaB s s' Z + incl n n₀ G + xPow D.tt * incl n n₀ G) := by
  have hp : 0 < p := by have := hD.loc.five_le_p; omega
  have hn := hD.loc.toSubringSetup.n_pos
  have hrel := hD.rel
  have hBG := congrArg (evalAtP p n) (hD.B_mul_gammaB ht hs hs')
  unfold IsRelation at hrel ⊢
  unfold xiB etaB
  simp only [evalAtP_mul hp hn, evalAtP_add, evalAtP_one] at hBG hZG ⊢
  linear_combination (evalAtP p n Z * evalAtP p n (D.gammaB s s')) * hrel +
    evalAtP p n Z * hBG + (1 + evalAtP p n (xPow D.tt)) * hZG

end ClusterData

end DembowskiOstrom.Localization
