module

public import DembowskiOstrom.Circulants.HalfIntegral

@[expose] public section

/-!
# The support of the inverse is a coset

Write-up: `circulants.tex`, Section "Half-integrality and the support of the inverse",
label `lem:coset`: `V = supp Γ⁻¹` is a coset of a subgroup with `s` elements.

`S.stabFinset` is `H = {g : g + V = V}` (as a `Finset`).  The proof of `lem:coset` is
split into:
1. `exists_orderings_stabFinset`: the orderings `π₀` and `π_q` (`q ∈ V`) and the two
   cases `g ∈ H`, `g ∉ H`;
2. `exists_sum_sign_stabFinset_eq`: `∑_{g ∈ H} sgn(α_{q-g})` does not depend on `q ∈ V`
   (uses `lem:halfintegral`(b));
3. `card_stabFinset`: `|H| = s` (uses `lem:inversemultiset`(b));
4. `exists_addSubgroup_coset`: the statement of `lem:coset`.
-/

namespace DembowskiOstrom

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- The stabiliser `H = {g : g + V = V}` of `V` under translation (write-up: proof of
`lem:coset`, circulants.tex). -/
noncomputable def stabFinset : Finset (ZMod t) :=
  Finset.univ.filter fun g => S.invSupport.image (g + ·) = S.invSupport

/-- Membership in `H`: `g ∈ H ↔ (g + x ∈ V ↔ x ∈ V)` for all `x`. -/
theorem mem_stabFinset_iff {g : ZMod t} :
    g ∈ S.stabFinset ↔ ∀ x, g + x ∈ S.invSupport ↔ x ∈ S.invSupport := by
  simp only [stabFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h x
    constructor
    · intro hx
      rw [← h, Finset.mem_image] at hx
      obtain ⟨k, hk, hkx⟩ := hx
      rwa [← add_left_cancel hkx]
    · intro hx
      rw [← h]
      exact Finset.mem_image_of_mem _ hx
  · intro h
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact (h k).mpr hk
    · intro hy
      refine ⟨y - g, (h _).mp ?_, by abel⟩
      rwa [show g + (y - g) = y by abel]

/-- **An ordering giving the `s` smallest values to `V`** (write-up: proof of
`lem:coset`, circulants.tex): there is `π₀` with `π₀(h) < s ↔ h ∈ V`. -/
theorem exists_ordering_lt_iff_mem (V : Finset (ZMod t)) :
    ∃ π₀ : ZMod t ≃ Fin t, ∀ h, (π₀ h : ℕ) < V.card ↔ h ∈ V := by
  classical
  have hc1 : Fintype.card {a // a ∈ V} = V.card := Fintype.card_coe V
  have hc2 : Fintype.card {a // a ∉ V} = t - V.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, ZMod.card]
  have hle : V.card ≤ t := by simpa [ZMod.card] using V.card_le_univ
  let e₁ : {a // a ∈ V} ≃ Fin V.card := Fintype.equivFinOfCardEq hc1
  let e₂ : {a // a ∉ V} ≃ Fin (t - V.card) := Fintype.equivFinOfCardEq hc2
  let π₀ : ZMod t ≃ Fin t := (Equiv.sumCompl (· ∈ V)).symm.trans
    ((Equiv.sumCongr e₁ e₂).trans (finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hle))))
  refine ⟨π₀, fun h ↦ ?_⟩
  by_cases hh : h ∈ V
  · simp only [π₀, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hh,
      Equiv.sumCongr_apply]
    simp [hh]
  · simp only [π₀, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hh,
      Equiv.sumCongr_apply]
    simp [hh]

/-- **The orderings `π₀`, `π_q`** (write-up: proof of `lem:coset`, first paragraph and
the two cases, circulants.tex).  There is an ordering `π₀` (giving the `s` smallest
values to `V`) such that for every `q ∈ V` some ordering `π_q` (swap of the values of
`π₀` at `q` and at the element of `V` with the largest value) satisfies
`τ_{π_q}(g) = q` for `g ∈ H` and `σ_{π_q}(g) = σ_{π₀}(g)` for `g ∉ H`. -/
theorem exists_orderings_stabFinset :
    ∃ π₀ : ZMod t ≃ Fin t, ∀ q ∈ S.invSupport, ∃ π : ZMod t ≃ Fin t,
      (∀ g ∈ S.stabFinset, S.leadingIndex π g = q) ∧
        ∀ g ∉ S.stabFinset, S.leadingSign π g = S.leadingSign π₀ g := by
  classical
  obtain ⟨π₀, hπ₀⟩ := exists_ordering_lt_iff_mem S.invSupport
  set V := S.invSupport
  have hVpos : 0 < V.card := Finset.card_pos.mpr S.invSupport_nonempty
  set qs : ZMod t := π₀.symm ⟨V.card - 1, by
    have := V.card_le_univ
    rw [ZMod.card] at this
    omega⟩ with hqs
  have hqsval : (π₀ qs : ℕ) = V.card - 1 := by rw [hqs, Equiv.apply_symm_apply]
  have hqsV : qs ∈ V := (hπ₀ qs).mp (by omega)
  refine ⟨π₀, fun q hq ↦ ⟨(Equiv.swap q qs).trans π₀, ?_, ?_⟩⟩
  · -- `g ∈ H`: the leading index is `q`
    intro g hg
    have hgV := (S.mem_stabFinset_iff).mp hg
    rw [S.leadingIndex_eq_iff]
    refine ⟨(hgV _).mp (by rwa [show g + (q - g) = q by abel]), fun k hk ↦ ?_⟩
    simp only [Equiv.trans_apply, Equiv.swap_apply_left]
    rw [Fin.le_def, hqsval]
    have hmem : Equiv.swap q qs (g + k) ∈ V := by
      have hgk : g + k ∈ V := (hgV k).mpr hk
      rcases eq_or_ne (g + k) q with h1 | h1
      · rw [h1, Equiv.swap_apply_left]
        exact hqsV
      · rcases eq_or_ne (g + k) qs with h2 | h2
        · rw [h2, Equiv.swap_apply_right]
          exact hq
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          exact hgk
    have := (hπ₀ _).mpr hmem
    omega
  · -- `g ∉ H`: the leading index does not change
    intro g hg
    have hnot : ∃ k ∈ V, g + k ∉ V := by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      apply hg
      have hsub : V.image (g + ·) ⊆ V := by
        intro y hy
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
        exact hall k hk
      have hcard : V.card ≤ (V.image (g + ·)).card := by
        rw [Finset.card_image_of_injective _ (add_right_injective g)]
      simp only [stabFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.eq_of_subset_of_card_le hsub hcard
    obtain ⟨k₁, hk₁, hk₁V⟩ := hnot
    set τ := S.leadingIndex π₀ g with hτ
    have hτV : τ ∉ V := by
      intro hτV
      have h1 : π₀ (g + k₁) ≤ π₀ τ := S.le_leadingIndex π₀ g k₁ hk₁
      have h2 := (hπ₀ τ).mpr hτV
      have h3 : ¬ (π₀ (g + k₁) : ℕ) < V.card := fun h ↦ hk₁V ((hπ₀ _).mp h)
      rw [Fin.le_def] at h1
      omega
    have hτq : τ ≠ q := fun h ↦ hτV (h ▸ hq)
    have hτqs : τ ≠ qs := fun h ↦ hτV (h ▸ hqsV)
    have heq : S.leadingIndex ((Equiv.swap q qs).trans π₀) g = τ := by
      rw [S.leadingIndex_eq_iff]
      refine ⟨S.leadingIndex_sub_mem π₀ g, fun k hk ↦ ?_⟩
      simp only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hτq hτqs]
      by_cases hgk : g + k ∈ V
      · have hmem : Equiv.swap q qs (g + k) ∈ V := by
          rcases eq_or_ne (g + k) q with h1 | h1
          · rw [h1, Equiv.swap_apply_left]
            exact hqsV
          · rcases eq_or_ne (g + k) qs with h2 | h2
            · rw [h2, Equiv.swap_apply_right]
              exact hq
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
              exact hgk
        have h1 := (hπ₀ _).mpr hmem
        have h2 : ¬ (π₀ τ : ℕ) < V.card := fun h ↦ hτV ((hπ₀ _).mp h)
        rw [Fin.le_def]
        omega
      · have h1 : g + k ≠ q := fun h ↦ hgk (h ▸ hq)
        have h2 : g + k ≠ qs := fun h ↦ hgk (h ▸ hqsV)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        exact S.le_leadingIndex π₀ g k hk
    unfold leadingSign
    rw [heq]

/-- **A constant sign sum** (write-up: proof of `lem:coset`, display
`∑_{g ∈ H} sgn(α_{q-g}) = 1 - ∑_{g ∈ (j-V)∖H} σ_{π₀}(g)`, circulants.tex): the integer
`∑_{g ∈ H} sgn(α_{q-g})` is the same for all `q ∈ V`. -/
theorem exists_sum_sign_stabFinset_eq :
    ∃ m : ℤ, ∀ q ∈ S.invSupport,
      ∑ g ∈ S.stabFinset, (SignType.sign (S.alpha (q - g)) : ℤ) = m := by
  classical
  obtain ⟨π₀, hπ⟩ := S.exists_orderings_stabFinset
  obtain ⟨j, hj⟩ := S.invSupport_nonempty
  set W := S.invSupport.image fun k ↦ j - k with hW
  have hHW : S.stabFinset ⊆ W := by
    intro g hg
    have hgV := (S.mem_stabFinset_iff).mp hg
    rw [hW, Finset.mem_image]
    exact ⟨j - g, (hgV _).mp (by rwa [show g + (j - g) = j by abel]), sub_sub_cancel j g⟩
  have hinj : ∀ a ∈ S.invSupport, ∀ b ∈ S.invSupport, j - a = j - b → a = b :=
    fun a _ b _ h ↦ sub_right_inj.mp h
  refine ⟨1 - ∑ g ∈ W \ S.stabFinset, S.leadingSign π₀ g, fun q hq ↦ ?_⟩
  obtain ⟨π, hπH, hπnot⟩ := hπ q hq
  have h1 := S.sum_leadingSign_eq_one π j
  rw [← Finset.sum_image (f := fun g ↦ S.leadingSign π g) hinj, ← hW,
    ← Finset.sum_sdiff hHW] at h1
  have hH : ∑ g ∈ S.stabFinset, S.leadingSign π g =
      ∑ g ∈ S.stabFinset, (SignType.sign (S.alpha (q - g)) : ℤ) :=
    Finset.sum_congr rfl fun g hg ↦ by unfold leadingSign; rw [hπH g hg]
  have hnot : ∑ g ∈ W \ S.stabFinset, S.leadingSign π g =
      ∑ g ∈ W \ S.stabFinset, S.leadingSign π₀ g :=
    Finset.sum_congr rfl fun g hg ↦ hπnot g (Finset.mem_sdiff.mp hg).2
  rw [hnot, hH] at h1
  linarith

/-- **`|H| = s`** (write-up: proof of `lem:coset`, last paragraph, circulants.tex). -/
theorem card_stabFinset : S.stabFinset.card = S.invSupportCard := by
  classical
  obtain ⟨m, hm⟩ := S.exists_sum_sign_stabFinset_eq
  obtain ⟨j, hj⟩ := S.invSupport_nonempty
  -- `|H| ≤ s`
  have hle : S.stabFinset.card ≤ S.invSupportCard := by
    have hsub : S.stabFinset ⊆ S.invSupport.image fun k ↦ j - k := by
      intro g hg
      have hgV := (S.mem_stabFinset_iff).mp hg
      rw [Finset.mem_image]
      exact ⟨j - g, (hgV _).mp (by rwa [show g + (j - g) = j by abel]), sub_sub_cancel j g⟩
    calc S.stabFinset.card ≤ (S.invSupport.image fun k ↦ j - k).card := Finset.card_le_card hsub
      _ ≤ S.invSupport.card := Finset.card_image_le
  -- `s m = |H|`
  have hrow : ∀ g ∈ S.stabFinset,
      ∑ q ∈ S.invSupport, (SignType.sign (S.alpha (q - g)) : ℤ) = 1 := by
    intro g hg
    have hgV := (S.mem_stabFinset_iff).mp hg
    rw [← S.sum_sign_alpha]
    refine Finset.sum_nbij' (fun q ↦ q - g) (fun k ↦ g + k) ?_ ?_ ?_ ?_ fun q _ ↦ rfl
    · intro q hq
      exact (hgV _).mp (by rwa [show g + (q - g) = q by abel])
    · intro k hk
      exact (hgV k).mpr hk
    · intro q _
      simp
    · intro k _
      simp
  have hsm : (S.invSupportCard : ℤ) * m = S.stabFinset.card := by
    calc (S.invSupportCard : ℤ) * m = ∑ q ∈ S.invSupport, m := by
          rw [Finset.sum_const, nsmul_eq_mul]
          rfl
      _ = ∑ q ∈ S.invSupport, ∑ g ∈ S.stabFinset, (SignType.sign (S.alpha (q - g)) : ℤ) :=
          Finset.sum_congr rfl fun q hq ↦ (hm q hq).symm
      _ = ∑ g ∈ S.stabFinset, ∑ q ∈ S.invSupport, (SignType.sign (S.alpha (q - g)) : ℤ) :=
          Finset.sum_comm
      _ = ∑ g ∈ S.stabFinset, (1 : ℤ) := Finset.sum_congr rfl hrow
      _ = S.stabFinset.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h0 : (0 : ZMod t) ∈ S.stabFinset := (S.mem_stabFinset_iff).mpr fun x ↦ by rw [zero_add]
  have hHpos : (0 : ℤ) < S.stabFinset.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0⟩
  have hspos : (0 : ℤ) < S.invSupportCard := by
    exact_mod_cast Finset.card_pos.mpr S.invSupport_nonempty
  have hmpos : 0 < m := by
    by_contra hm0
    have hm0' : m ≤ 0 := not_lt.mp hm0
    nlinarith
  have hge : (S.invSupportCard : ℤ) ≤ S.stabFinset.card := by nlinarith
  have hge' : S.invSupportCard ≤ S.stabFinset.card := by exact_mod_cast hge
  omega

/-- **The support of `Γ⁻¹` is a coset** (write-up: `lem:coset`, circulants.tex).  There
is a subgroup `H` of `ℤ/tℤ` with `s` elements and `k₀` with `V = k₀ + H`. -/
theorem exists_addSubgroup_coset :
    ∃ H : AddSubgroup (ZMod t), Nat.card H = S.invSupportCard ∧
      ∃ k₀ : ZMod t, ∀ k, k ∈ S.invSupport ↔ k - k₀ ∈ H := by
  classical
  let H : AddSubgroup (ZMod t) :=
    { carrier := ↑S.stabFinset
      add_mem' := by
        intro a b ha hb
        simp only [Finset.mem_coe] at ha hb ⊢
        rw [S.mem_stabFinset_iff] at ha hb ⊢
        intro x
        rw [add_assoc, ha, hb]
      zero_mem' := by
        simp only [Finset.mem_coe]
        exact (S.mem_stabFinset_iff).mpr fun x ↦ by rw [zero_add]
      neg_mem' := by
        intro a ha
        simp only [Finset.mem_coe] at ha ⊢
        rw [S.mem_stabFinset_iff] at ha ⊢
        intro x
        rw [← ha, ← add_assoc, add_neg_cancel, zero_add] }
  have hmemH : ∀ g, g ∈ H ↔ g ∈ S.stabFinset := fun g ↦ Iff.rfl
  refine ⟨H, ?_, ?_⟩
  · rw [← S.card_stabFinset]
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight hmemH)
  · obtain ⟨k₀, hk₀⟩ := S.invSupport_nonempty
    refine ⟨k₀, fun k ↦ ?_⟩
    rw [hmemH]
    constructor
    · intro hk
      have hsub : S.stabFinset.image (· + k₀) ⊆ S.invSupport := by
        intro y hy
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        exact ((S.mem_stabFinset_iff).mp hh k₀).mpr hk₀
      have hcard : S.invSupport.card ≤ (S.stabFinset.image (· + k₀)).card := by
        rw [Finset.card_image_of_injective _ (add_left_injective k₀), S.card_stabFinset]
        rfl
      have heq := Finset.eq_of_subset_of_card_le hsub hcard
      rw [← heq] at hk
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hk
      rwa [add_sub_cancel_right]
    · intro hk
      have := ((S.mem_stabFinset_iff).mp hk k₀).mpr hk₀
      rwa [sub_add_cancel] at this

end InvertibleCirculantSetting

end DembowskiOstrom
