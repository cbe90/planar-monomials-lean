module

public import DembowskiOstrom.Localization.CleanLargeShiftAlg
public import DembowskiOstrom.Localization.BasicInequality
public import DembowskiOstrom.Localization.SignMultiplier

@[expose] public section

/-!
# The clean clusters, large shift

Write-up: `localization.tex`, Section "The clean clusters" (`sec:clean`),
`prop:clean`(b): if `|t| > 1000 v`, then `Π (b_𝔠 c_𝔠' - b_𝔠' c_𝔠) = 0` for all clean
clusters `𝔠`, `𝔠'`.  Second half of the proof: the conditions (B1)–(B5) of `prop:basic`
for the relation of `CleanLargeShiftAlg` (`IsValid.cleanB_disjoint`,
`IsValid.cleanB_bounds`, `IsValid.cleanB_sum`, `IsValid.cleanB_basicHyp`) and the
conclusion `IsValid.piElem_mul_minor_eq_zero`.  `(Z, G)` is any pair as in
`lem:signmultiplier` for `Δ̃` with `k = 2v`.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

namespace ClusterData

variable {D : ClusterData p n n₀ R}

/-! ### Auxiliary facts -/

/-- Different clusters are disjoint. -/
theorem cluster_disjoint {s s' : ZMod n₀} (hne : s ≠ s') :
    Disjoint (D.cluster s) (D.cluster s') := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  exact hne ((Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hy').2)

/-- The residues of the exponents of `X^{-\tilde σ} F` are `w - σ` with `0 ≤ w ≤ k`, if `F`
has width at most `k`. -/
theorem mem_supp0_xPow_neg_mul (hS : SubringSetup n n₀ R) {σ : ZMod n₀} {F : CyclicPoly n}
    {k : ℕ} (hF : HasWidthLE n₀ k F) {y : ZMod n₀}
    (hy : y ∈ supp0 n₀ (xPow (-liftRes n σ) * F)) :
    ∃ w : ℕ, w ≤ k ∧ y = (w : ZMod n₀) - σ := by
  have := hS.neZero
  have : NeZero n₀ := ⟨hS.n₀_pos.ne'⟩
  rw [supp0_xPow_mul hS.dvd, Finset.mem_image] at hy
  obtain ⟨y', hy', rfl⟩ := hy
  refine ⟨y'.val, val_le_of_mem_supp0 hF hy', ?_⟩
  rw [ZMod.natCast_zmod_val, residue_neg hS.dvd, residue_liftRes hS.dvd]
  ring

/-- The residues of the exponents of `B^𝔠`. -/
theorem mem_supp0_away {s y : ZMod n₀} (hy : y ∈ supp0 n₀ (D.away s)) :
    y ∈ supp0 n₀ D.B ∧ y ∉ D.cluster s ∧ y - D.t ∉ D.cluster s := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_supp_iff, away, coeff_restrictAway] at hj
  split_ifs at hj with h
  · exact ⟨Finset.mem_image_of_mem _ (mem_supp_iff.mpr hj), h.1, h.2⟩
  · exact absurd rfl hj

/-- `numTerms (E_K) + numTerms (E_{K'}) ≤ numTerms E` for disjoint `K`, `K'`. -/
theorem numTerms_restrictRes_add_le {K K' : Finset (ZMod n₀)} (hK : Disjoint K K')
    (E : CyclicPoly n) :
    numTerms (restrictRes n₀ K E) + numTerms (restrictRes n₀ K' E) ≤ numTerms E := by
  classical
  rw [numTerms_eq_card_supp, numTerms_eq_card_supp, numTerms_eq_card_supp,
    ← Finset.card_union_of_disjoint]
  · exact Finset.card_le_card (Finset.union_subset (fun j hj ↦ (mem_supp_restrictRes hj).2)
      fun j hj ↦ (mem_supp_restrictRes hj).2)
  · rw [Finset.disjoint_left]
    intro j hj hj'
    exact Finset.disjoint_left.mp hK (mem_supp_restrictRes hj).1 (mem_supp_restrictRes hj').1

/-- `‖E_K‖₁ + ‖E_{K'}‖₁ ≤ ‖E‖₁` for disjoint `K`, `K'`. -/
theorem l1Norm_restrictRes_add_le {K K' : Finset (ZMod n₀)} (hK : Disjoint K K')
    (E : CyclicPoly n) :
    l1Norm (restrictRes n₀ K E) + l1Norm (restrictRes n₀ K' E) ≤ l1Norm E := by
  rw [l1Norm_eq_sum_of_subset _ (s := supp E) fun j hj ↦ (mem_supp_restrictRes hj).2,
    l1Norm_eq_sum_of_subset _ (s := supp E) fun j hj ↦ (mem_supp_restrictRes hj).2,
    ← Finset.sum_add_distrib, l1Norm, Finsupp.sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [coeff_restrictRes, coeff_restrictRes]
  by_cases h : residue n₀ j ∈ K
  · have h' : residue n₀ j ∉ K' := Finset.disjoint_left.mp hK h
    simp [h, h']
  · split_ifs <;> simp

/-- `numTerms (X^j E) = numTerms E`. -/
theorem numTerms_xPow_mul (j : ZMod n) (E : CyclicPoly n) : numTerms (xPow j * E) = numTerms E := by
  rw [numTerms_eq_card_supp, numTerms_eq_card_supp, supp_xPow_mul,
    Finset.card_image_of_injective _ (add_right_injective j)]

/-- `numTerms (E - E') ≤ numTerms E + numTerms E'`. -/
theorem numTerms_sub_le (E E' : CyclicPoly n) : numTerms (E - E') ≤ numTerms E + numTerms E' := by
  rw [sub_eq_add_neg]
  refine (numTerms_add_le _ _).trans (le_of_eq ?_)
  congr 1
  rw [numTerms_eq_card_supp, numTerms_eq_card_supp]
  congr 1
  ext j
  simp [mem_supp_iff]

/-- The cluster parts at two different heads: norms and numbers of terms. -/
theorem parts_bounds {s s' : ZMod n₀} (hne : s ≠ s') :
    l1Norm (D.tildeB s) + l1Norm (D.tildeB s') ≤ l1Norm D.B ∧
      l1Norm (D.tildeC s) + l1Norm (D.tildeC s') ≤ l1Norm D.B ∧
      numTerms (D.tildeB s) + numTerms (D.tildeB s') ≤ numTerms D.B ∧
      numTerms (D.tildeC s) + numTerms (D.tildeC s') ≤ numTerms D.B := by
  have hK := cluster_disjoint (D := D) hne
  have hB'1 : l1Norm D.B' = l1Norm D.B := by rw [B', l1Norm_xPow_mul]
  have hB'0 : numTerms D.B' = numTerms D.B := by rw [B', numTerms_xPow_mul]
  unfold tildeB tildeC partB partB'
  simp only [l1Norm_xPow_mul, numTerms_xPow_mul]
  exact ⟨l1Norm_restrictRes_add_le hK _, hB'1 ▸ l1Norm_restrictRes_add_le hK _,
    numTerms_restrictRes_add_le hK _, hB'0 ▸ numTerms_restrictRes_add_le hK _⟩

/-- `x y' + x' y ≤ L²` if `x + x' ≤ L` and `y + y' ≤ L`. -/
theorem cross_le {x x' y y' L : ℕ} (hx : x + x' ≤ L) (hy : y + y' ≤ L) :
    x * y' + x' * y ≤ L ^ 2 :=
  calc x * y' + x' * y ≤ x * y' + x' * y + (x * y + x' * y') := Nat.le_add_right _ _
    _ = (x + x') * (y + y') := by ring
    _ ≤ L * L := Nat.mul_le_mul hx hy
    _ = L ^ 2 := (sq L).symm

/-- `‖B^𝔠‖₁ ≤ ‖B‖₁` and `numTerms B^𝔠 ≤ numTerms B`. -/
theorem away_bounds (s : ZMod n₀) :
    l1Norm (D.away s) ≤ l1Norm D.B ∧ numTerms (D.away s) ≤ numTerms D.B := by
  have hsupp : supp (D.away s) ⊆ supp D.B := fun j hj ↦ by
    rw [mem_supp_iff, away, coeff_restrictAway] at hj
    split_ifs at hj
    · exact mem_supp_iff.mpr hj
    · exact absurd rfl hj
  refine ⟨?_, ?_⟩
  · rw [l1Norm_eq_sum_of_subset _ hsupp, l1Norm, Finsupp.sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [away, coeff_restrictAway]
    split_ifs <;> simp
  · rw [numTerms_eq_card_supp, numTerms_eq_card_supp]
    exact Finset.card_le_card hsupp

/-- `η' + X^0 G + X^{\tilde t} G`. -/
theorem rowSum_two (η' : CyclicPoly n) (tt : ZMod n) (G : CyclicPoly R) :
    rowSum n n₀ η' ![(0 : ZMod n), tt] ![G, G] = η' + incl n n₀ G + xPow tt * incl n n₀ G := by
  simp only [rowSum, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, xPow_zero', one_mul]
  ring

/-- `𝓔₁ ∪ 𝓔₂ = 𝓔₀ ∪ (𝓔₀ + t)` for `j₁ = 0`, `j₂ = \tilde t`, `b₁ = b₂ = b`. -/
theorem IsValid.basicUnion_two (hD : D.IsValid) :
    basicUnion n₀ ![(0 : ZMod n), D.tt] ![1000 * D.v, 1000 * D.v] = D.EB ∧
      basicInterval n₀ ![(0 : ZMod n), D.tt] ![1000 * D.v, 1000 * D.v] 0 = D.E0 ∧
      basicInterval n₀ ![(0 : ZMod n), D.tt] ![1000 * D.v, 1000 * D.v] 1 =
        D.E0.image (· + D.t) := by
  have h0 : basicInterval n₀ ![(0 : ZMod n), D.tt] ![1000 * D.v, 1000 * D.v] 0 = D.E0 := by
    simp [basicInterval, E0, residue_zero]
  have h1 : basicInterval n₀ ![(0 : ZMod n), D.tt] ![1000 * D.v, 1000 * D.v] 1 =
      D.E0.image (· + D.t) := by
    show cycInterval (residue n₀ D.tt) (1000 * D.v) = _
    rw [hD.loc.residue_tt]
    unfold E0
    ext x
    simp only [mem_cycInterval, Finset.mem_image]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨(l : ZMod n₀), ⟨l, hl, (zero_add _).symm⟩, add_comm _ _⟩
    · rintro ⟨e, ⟨l, hl, rfl⟩, rfl⟩
      exact ⟨l, hl, by ring⟩
  refine ⟨?_, h0, h1⟩
  unfold basicUnion
  rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl, Finset.biUnion_insert,
    Finset.singleton_biUnion, h0, h1]
  rfl

/-- `|𝓔 ∪ (𝓔 - t)| ≤ 3b` with `b = 1000 v`, since `𝓔 - t ⊆ (𝓔₀ - t) ∪ 𝓔₀`. -/
theorem IsValid.card_EB_union_le (_hD : D.IsValid) :
    (D.EB ∪ D.EB.image (· - D.t)).card ≤ 3 * (1000 * D.v) := by
  have hsub : D.EB ∪ D.EB.image (· - D.t) ⊆
      D.E0 ∪ D.E0.image (· + D.t) ∪ D.E0.image (· - D.t) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_left _ hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp he with he | he
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simpa using he'
  refine (Finset.card_le_card hsub).trans ?_
  have h0 : D.E0.card ≤ 1000 * D.v := Finset.card_image_le.trans (Finset.card_range _).le
  have h1 := Finset.card_union_le (D.E0 ∪ D.E0.image (· + D.t)) (D.E0.image (· - D.t))
  have h2 := Finset.card_union_le D.E0 (D.E0.image (· + D.t))
  have h3 := Finset.card_image_le (s := D.E0) (f := (· + D.t))
  have h4 := Finset.card_image_le (s := D.E0) (f := (· - D.t))
  omega

/-- **Conditions (B1) and (B2) in part (b)** (write-up: step in proof of `prop:clean`(b)):
for different clean clusters with heads `s`, `s'`, `|t| > 1000 v` and `Z` of width at most
`6v`: `𝓔₀` and `𝓔₀ + t` are disjoint, `I` is disjoint from `𝓔 ∪ (𝓔 - t)`, and `I'` is
disjoint from `𝓔`. -/
theorem IsValid.cleanB_disjoint (hD : D.IsValid) (ht : 1000 * D.v < cabs D.t)
    {s s' : ZMod n₀} (hs : s ∈ D.heads) (hs' : s' ∈ D.heads) (hcl : D.IsClean s)
    (hcl' : D.IsClean s') (hne : s ≠ s') {Z : CyclicPoly n}
    (hZ : HasWidthLE n₀ (6 * D.v) Z) :
    Disjoint D.E0 (D.E0.image (· + D.t)) ∧
      Disjoint (thicken (supp0 n₀ (D.xiB s s' Z)) D.theta) (D.EB ∪ D.EB.image (· - D.t)) ∧
      Disjoint (thicken (supp0 n₀ (D.etaB s s' Z)) D.theta) D.EB := by
  have hS' := hD.loc.toSubringSetup
  have := hS'.neZero
  have : NeZero n₀ := ⟨hS'.n₀_pos.ne'⟩
  have hdvd := hS'.dvd
  obtain ⟨h1, h2, hb⟩ := hD.sizes
  have hθv : 4 * D.theta ≤ D.v := by omega
  -- avoidance in the shifted form
  have hshift : ∀ (ρ c : ZMod n₀) (δ : ℕ), 1000 * D.v < cabs (ρ + c) → δ ≤ 7 * D.v →
      ∀ x ∈ cycInterval (ρ + (δ : ZMod n₀)) D.theta, x + c ∉ D.E0 := by
    intro ρ c δ hρ hδ x hx hxE
    have hdis := disjoint_cycInterval_of_far hθv hb hρ hδ
    obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hx
    refine Finset.disjoint_left.mp hdis (mem_cycInterval.mpr ⟨l, hl, by ring⟩) hxE
  have hmemE0t : ∀ x, x ∈ D.E0.image (· + D.t) → x + -D.t ∈ D.E0 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rwa [add_neg_cancel_right]
  have hmemE0mt : ∀ x, x ∈ D.E0.image (· - D.t) → x + D.t ∈ D.E0 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    rwa [sub_add_cancel]
  -- marks and tags
  have hmarksT : ∀ y ∈ D.tags, y ∈ D.marks := fun y hy ↦
    Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  have hfarT : ∀ σ ∈ ({s, s'} : Finset (ZMod n₀)), ∀ y ∈ D.tags, 1000 * D.v < cabs (y - σ) := by
    intro σ hσ y hy
    rcases Finset.mem_insert.mp hσ with rfl | hσ
    · exact hD.far_of_not_mem_cluster hs (hmarksT y hy) (Finset.disjoint_right.mp hcl hy)
    · rw [Finset.mem_singleton] at hσ
      subst hσ
      exact hD.far_of_not_mem_cluster hs' (hmarksT y hy) (Finset.disjoint_right.mp hcl' hy)
  have htag : ∀ i ∈ supp0 n₀ D.A, i ∈ D.tags ∧ i + D.t ∈ D.tags ∧ i - D.t ∈ D.tags := by
    intro i hi
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hi),
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)⟩
  -- the elements of `supp₀ Γ`
  have hΓ : ∀ y ∈ supp0 n₀ (D.gammaB s s'), ∃ σ ∈ ({s, s'} : Finset (ZMod n₀)), ∃ w : ℕ,
      w ≤ D.v ∧ y = (w : ZMod n₀) - σ := by
    intro y hy
    rcases Finset.mem_union.mp (supp0_add_subset _ _ hy) with hy | hy
    · obtain ⟨w, hw, rfl⟩ := mem_supp0_xPow_neg_mul hS'
        (hasWidthLE_sub (hD.hasWidthLE_tildeC hs') (hD.hasWidthLE_tildeB hs')) hy
      exact ⟨s, by simp, w, hw, rfl⟩
    · obtain ⟨w, hw, rfl⟩ := mem_supp0_xPow_neg_mul hS'
        (hasWidthLE_sub (hD.hasWidthLE_tildeB hs) (hD.hasWidthLE_tildeC hs)) hy
      exact ⟨s', by simp, w, hw, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · -- (B1)
    rw [Finset.disjoint_left]
    intro x hx hxt
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxt
    obtain ⟨l, hl, hle⟩ := mem_cycInterval.mp hx
    obtain ⟨l', hl', hle'⟩ := mem_cycInterval.mp he
    have : D.t = (((l : ℤ) - l' : ℤ) : ZMod n₀) := by
      push_cast
      linear_combination hle - hle'
    have hc := cabs_intCast_le (m := n₀) ((l : ℤ) - l')
    rw [← this] at hc
    omega
  · -- (B2) for `I`
    rw [thicken, Finset.disjoint_biUnion_left]
    intro y hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := exists_add_of_mem_supp0_mul hdvd hy
    obtain ⟨z, hz, i, hi, rfl⟩ := exists_add_of_mem_supp0_mul hdvd hy₁
    obtain ⟨σ, hσ, w, hw, rfl⟩ := hΓ y₂ hy₂
    have hδ := val_le_of_mem_supp0 hZ hz
    have hy' : z + i + ((w : ZMod n₀) - σ) = (i - σ) + ((z.val + w : ℕ) : ZMod n₀) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [hy']
    obtain ⟨ti, tip, tim⟩ := htag i hi
    rw [Finset.disjoint_left]
    intro x hx hxE
    rcases Finset.mem_union.mp hxE with hxE | hxE
    · rcases Finset.mem_union.mp hxE with hxE | hxE
      · exact hshift (i - σ) 0 _ (by rw [add_zero]; exact hfarT σ hσ i ti) (by omega) x hx
          (by rwa [add_zero])
      · exact hshift (i - σ) (-D.t) _ (by
          rw [show i - σ + -D.t = (i - D.t) - σ by ring]; exact hfarT σ hσ _ tim) (by omega) x hx
          (hmemE0t x hxE)
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hxE
      rcases Finset.mem_union.mp he with he | he
      · exact hshift (i - σ) D.t _ (by
          rw [show i - σ + D.t = (i + D.t) - σ by ring]; exact hfarT σ hσ _ tip) (by omega) _ hx
          (by rwa [sub_add_cancel])
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        exact hshift (i - σ) 0 _ (by rw [add_zero]; exact hfarT σ hσ i ti) (by omega) _ hx
          (by rwa [add_sub_cancel_right, add_zero])
  · -- (B2) for `I'`
    rw [thicken, Finset.disjoint_biUnion_left]
    intro y hy
    obtain ⟨z, hz, y₂, hy₂, rfl⟩ := exists_add_of_mem_supp0_mul hdvd hy
    have hδ := val_le_of_mem_supp0 hZ hz
    -- the two parts of `Ψ`
    have hpart : ∀ σ ∈ ({s, s'} : Finset (ZMod n₀)), ∀ (F : CyclicPoly n),
        HasWidthLE n₀ D.v F → y₂ ∈ supp0 n₀ (F * (xPow (-liftRes n σ) * D.away σ)) →
        Disjoint (cycInterval (z + y₂) D.theta) D.EB := by
      intro σ hσ F hF hmem
      obtain ⟨w', hw', u, hu, rfl⟩ := exists_add_of_mem_supp0_mul hdvd hmem
      have hw := val_le_of_mem_supp0 hF hw'
      rw [supp0_xPow_mul hdvd, Finset.mem_image] at hu
      obtain ⟨i', hi', rfl⟩ := hu
      obtain ⟨hiB, hic, hict⟩ := mem_supp0_away hi'
      have hσmem : σ ∈ D.heads := by
        rcases Finset.mem_insert.mp hσ with rfl | hσ
        · exact hs
        · rw [Finset.mem_singleton] at hσ
          subst hσ
          exact hs'
      have hm1 : i' ∈ D.marks := Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ hiB))
      have hm2 : i' - D.t ∈ D.marks := by
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
        rw [hD.supp0_B']
        exact Finset.mem_image_of_mem _ hiB
      have hf1 := hD.far_of_not_mem_cluster hσmem hm1 hic
      have hf2 := hD.far_of_not_mem_cluster hσmem hm2 hict
      have hy' : z + (w' + (i' + residue n₀ (-liftRes n σ))) =
          (i' - σ) + ((z.val + w'.val : ℕ) : ZMod n₀) := by
        rw [residue_neg hdvd, residue_liftRes hdvd]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        ring
      rw [hy', Finset.disjoint_left]
      intro x hx hxE
      rcases Finset.mem_union.mp hxE with hxE | hxE
      · exact hshift (i' - σ) 0 _ (by rw [add_zero]; exact hf1) (by omega) x hx
          (by rwa [add_zero])
      · exact hshift (i' - σ) (-D.t) _ (by
          rw [show i' - σ + -D.t = (i' - D.t) - σ by ring]; exact hf2) (by omega) x hx
          (hmemE0t x hxE)
    rcases Finset.mem_union.mp (supp0_add_subset _ _ hy₂) with hy₂ | hy₂
    · exact hpart s (by simp) _ (hasWidthLE_sub (hD.hasWidthLE_tildeC hs')
        (hD.hasWidthLE_tildeB hs')) hy₂
    · exact hpart s' (by simp) _ (hasWidthLE_sub (hD.hasWidthLE_tildeB hs)
        (hD.hasWidthLE_tildeC hs)) hy₂

/-- **Conditions (B3), (B4) in part (b)** (write-up: step in proof of `prop:clean`(b)):
for `(Z, G)` as in `lem:signmultiplier` for `Δ̃` with `k = 2v`: `m ≤ 2 M₀⁸`, the
coefficients `c` of `ξ` and `η'` satisfy `m |c| < p^{θ-1}`, the coefficients of `G` are at
most `p^{λ - 1}` in absolute value with `λ = 8v + θ`, and `1 ≤ λ ≤ b = 1000 v`. -/
theorem IsValid.cleanB_bounds (hD : D.IsValid) {s s' : ZMod n₀} (_hs : s ∈ D.heads)
    (_hs' : s' ∈ D.heads) (hne : s ≠ s') {Z : CyclicPoly n} {G : CyclicPoly R}
    (hZG : IsSignMultiplier p n₀ R (2 * D.v) (D.deltaB s s') Z G) :
    (supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card ≤ 2 * D.M0 ^ 8 ∧
      (∀ i, ((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card) *
        ((D.xiB s s' Z).coeff i).natAbs < p ^ (D.theta - 1)) ∧
      (∀ i, ((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card) *
        ((D.etaB s s' Z).coeff i).natAbs < p ^ (D.theta - 1)) ∧
      (∀ q, (G.coeff q).natAbs ≤ p ^ (8 * D.v + D.theta - 1)) ∧
      1 ≤ 8 * D.v + D.theta ∧ 8 * D.v + D.theta ≤ 1000 * D.v := by
  have hS' := hD.loc.toSubringSetup
  have hp : 2 ≤ p := by have := hD.loc.five_le_p; omega
  obtain ⟨hθ1, hθ2, -⟩ := hD.sizes
  obtain ⟨hM0, hM1⟩ := hD.one_le_M0_M1
  obtain ⟨hA1, hB1, hA0, hB0⟩ := le_M0_M1 (D := D)
  obtain ⟨hθp, hθlt⟩ := hD.theta_bound
  have hθ2' : 2 ≤ D.theta := two_le_locTheta p R D.M0 D.M1
  obtain ⟨hLb, hLc, hNb, hNc⟩ := parts_bounds (D := D) hne
  obtain ⟨hLaway, hNaway⟩ := away_bounds (D := D) s
  obtain ⟨hLaway', hNaway'⟩ := away_bounds (D := D) s'
  set NB := numTerms D.B
  set LB := l1Norm D.B
  -- numbers of terms
  have hNΔ : numTerms (D.deltaB s s') ≤ NB ^ 2 := by
    unfold deltaB
    refine (numTerms_sub_le _ _).trans ?_
    exact (Nat.add_le_add (numTerms_mul_le _ _) (numTerms_mul_le _ _)).trans
      (cross_le hNb (by omega))
  have hNZ : (supp0 n₀ Z).card ≤ NB ^ 6 := by
    refine hZG.card_supp0_Z.trans ?_
    calc (supp0 n₀ (D.deltaB s s')).card ^ 3 ≤ (NB ^ 2) ^ 3 :=
          Nat.pow_le_pow_left ((card_supp0_le_numTerms _).trans hNΔ) 3
      _ = NB ^ 6 := by ring
  have hNΓ : numTerms (D.gammaB s s') ≤ 2 * NB := by
    unfold gammaB
    refine (numTerms_add_le _ _).trans ?_
    rw [numTerms_xPow_mul, numTerms_xPow_mul]
    have h1 := numTerms_sub_le (D.tildeC s') (D.tildeB s')
    have h2 := numTerms_sub_le (D.tildeB s) (D.tildeC s)
    omega
  have hNΨ : numTerms (D.psiB s s') ≤ 2 * NB ^ 2 := by
    unfold psiB
    refine (numTerms_add_le _ _).trans ?_
    have h1 := numTerms_mul_le (D.tildeC s' - D.tildeB s') (xPow (-liftRes n s) * D.away s)
    have h2 := numTerms_mul_le (D.tildeB s - D.tildeC s) (xPow (-liftRes n s') * D.away s')
    rw [numTerms_xPow_mul] at h1 h2
    have h5 : numTerms (D.tildeC s' - D.tildeB s') * numTerms (D.away s) ≤
        (numTerms (D.tildeC s') + numTerms (D.tildeB s')) * NB :=
      Nat.mul_le_mul (numTerms_sub_le _ _) hNaway
    have h6 : numTerms (D.tildeB s - D.tildeC s) * numTerms (D.away s') ≤
        (numTerms (D.tildeB s) + numTerms (D.tildeC s)) * NB :=
      Nat.mul_le_mul (numTerms_sub_le _ _) hNaway'
    calc _ ≤ _ := Nat.add_le_add h1 h2
      _ ≤ _ := Nat.add_le_add h5 h6
      _ = (numTerms (D.tildeC s') + numTerms (D.tildeB s') + numTerms (D.tildeB s) +
          numTerms (D.tildeC s)) * NB := by ring
      _ ≤ (2 * NB) * NB := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * NB ^ 2 := by ring
  have hmξ : (supp0 n₀ (D.xiB s s' Z)).card ≤ NB ^ 6 * numTerms D.A * (2 * NB) := by
    unfold xiB
    refine (card_supp0_mul_le hS' _ _).trans ?_
    exact Nat.mul_le_mul ((card_supp0_mul_le hS' _ _).trans
      (Nat.mul_le_mul hNZ (card_supp0_le_numTerms _))) ((card_supp0_le_numTerms _).trans hNΓ)
  have hmη : (supp0 n₀ (D.etaB s s' Z)).card ≤ NB ^ 6 * (2 * NB ^ 2) := by
    unfold etaB
    exact (card_supp0_mul_le hS' _ _).trans (Nat.mul_le_mul hNZ
      ((card_supp0_le_numTerms _).trans hNΨ))
  have hm : (supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card ≤ 2 * D.M0 ^ 8 := by
    have hNB7 : NB ^ 7 ≤ D.M0 ^ 7 := Nat.pow_le_pow_left hB0 7
    have hsum : numTerms D.A + NB ≤ D.M0 := by unfold M0 locM0; omega
    calc (supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card
        ≤ NB ^ 6 * numTerms D.A * (2 * NB) + NB ^ 6 * (2 * NB ^ 2) := Nat.add_le_add hmξ hmη
      _ = 2 * NB ^ 7 * (numTerms D.A + NB) := by ring
      _ ≤ 2 * D.M0 ^ 7 * D.M0 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hNB7) hsum
      _ = 2 * D.M0 ^ 8 := by ring
  -- norms
  have hLΔ : l1Norm (D.deltaB s s') ≤ LB ^ 2 := by
    unfold deltaB
    refine (l1Norm_sub_le _ _).trans ?_
    exact (Nat.add_le_add (l1Norm_mul_le _ _) (l1Norm_mul_le _ _)).trans
      (cross_le hLb (by omega))
  have hLZ : l1Norm Z ≤ 8 * R ^ 4 * LB ^ 6 := by
    refine hZG.l1Norm_Z_le.trans ?_
    calc 8 * R ^ 4 * l1Norm (D.deltaB s s') ^ 3 ≤ 8 * R ^ 4 * (LB ^ 2) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLΔ 3)
      _ = 8 * R ^ 4 * LB ^ 6 := by ring
  have hLΓ : l1Norm (D.gammaB s s') ≤ 2 * LB := by
    unfold gammaB
    refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_xPow_mul, l1Norm_xPow_mul]
    have h1 := l1Norm_sub_le (D.tildeC s') (D.tildeB s')
    have h2 := l1Norm_sub_le (D.tildeB s) (D.tildeC s)
    omega
  have hLΨ : l1Norm (D.psiB s s') ≤ 2 * LB ^ 2 := by
    unfold psiB
    refine (l1Norm_add_le _ _).trans ?_
    have h1 := l1Norm_mul_le (D.tildeC s' - D.tildeB s') (xPow (-liftRes n s) * D.away s)
    have h2 := l1Norm_mul_le (D.tildeB s - D.tildeC s) (xPow (-liftRes n s') * D.away s')
    rw [l1Norm_xPow_mul] at h1 h2
    have h5 : l1Norm (D.tildeC s' - D.tildeB s') * l1Norm (D.away s) ≤
        (l1Norm (D.tildeC s') + l1Norm (D.tildeB s')) * LB :=
      Nat.mul_le_mul (l1Norm_sub_le _ _) hLaway
    have h6 : l1Norm (D.tildeB s - D.tildeC s) * l1Norm (D.away s') ≤
        (l1Norm (D.tildeB s) + l1Norm (D.tildeC s)) * LB :=
      Nat.mul_le_mul (l1Norm_sub_le _ _) hLaway'
    calc _ ≤ _ := Nat.add_le_add h1 h2
      _ ≤ _ := Nat.add_le_add h5 h6
      _ = (l1Norm (D.tildeC s') + l1Norm (D.tildeB s') + l1Norm (D.tildeB s) +
          l1Norm (D.tildeC s)) * LB := by ring
      _ ≤ (2 * LB) * LB := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * LB ^ 2 := by ring
  have hLB8 : LB ^ 8 ≤ D.M1 ^ 8 := Nat.pow_le_pow_left hB1 8
  have hLB7 : LB ^ 7 ≤ D.M1 ^ 7 := Nat.pow_le_pow_left hB1 7
  have hξ1 : l1Norm (D.xiB s s' Z) ≤ 16 * R ^ 4 * D.M1 ^ 8 := by
    unfold xiB
    calc l1Norm (Z * D.A * D.gammaB s s') ≤ l1Norm Z * l1Norm D.A * l1Norm (D.gammaB s s') :=
          (l1Norm_mul_le _ _).trans (Nat.mul_le_mul_right _ (l1Norm_mul_le _ _))
      _ ≤ (8 * R ^ 4 * LB ^ 6) * D.M1 * (2 * LB) :=
          Nat.mul_le_mul (Nat.mul_le_mul hLZ hA1) hLΓ
      _ = 16 * R ^ 4 * (D.M1 * LB ^ 7) := by ring
      _ ≤ 16 * R ^ 4 * (D.M1 * D.M1 ^ 7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hLB7)
      _ = 16 * R ^ 4 * D.M1 ^ 8 := by ring
  have hη1 : l1Norm (D.etaB s s' Z) ≤ 16 * R ^ 4 * D.M1 ^ 8 := by
    unfold etaB
    calc l1Norm (Z * D.psiB s s') ≤ l1Norm Z * l1Norm (D.psiB s s') := l1Norm_mul_le _ _
      _ ≤ (8 * R ^ 4 * LB ^ 6) * (2 * LB ^ 2) := Nat.mul_le_mul hLZ hLΨ
      _ = 16 * R ^ 4 * LB ^ 8 := by ring
      _ ≤ 16 * R ^ 4 * D.M1 ^ 8 := Nat.mul_le_mul_left _ hLB8
  have hkey : 2 * D.M0 ^ 8 * (16 * R ^ 4 * D.M1 ^ 8) = 32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 := by
    ring
  have hcoef : ∀ (E : CyclicPoly n), l1Norm E ≤ 16 * R ^ 4 * D.M1 ^ 8 → ∀ i,
      ((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card) * (E.coeff i).natAbs <
        p ^ (D.theta - 1) := by
    intro E hE i
    calc ((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card) * (E.coeff i).natAbs
        ≤ 2 * D.M0 ^ 8 * (16 * R ^ 4 * D.M1 ^ 8) :=
          Nat.mul_le_mul hm ((natAbs_coeff_le_l1Norm E i).trans hE)
      _ = 32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 := hkey
      _ ≤ p ^ (D.theta - 2) := hθp
      _ < p ^ (D.theta - 1) := hθlt
  refine ⟨hm, hcoef _ hξ1, hcoef _ hη1, fun q ↦ ?_, by omega, by omega⟩
  have hG1 := hZG.l1Norm_G_le
  have h8 : 1 ≤ D.M0 ^ 8 := Nat.one_le_pow _ _ hM0
  calc (G.coeff q).natAbs ≤ l1Norm G := natAbs_coeff_le_l1Norm G q
    _ ≤ 8 * R ^ 4 * p ^ (4 * (2 * D.v)) * l1Norm (D.deltaB s s') ^ 4 := hG1
    _ ≤ 8 * R ^ 4 * p ^ (4 * (2 * D.v)) * (LB ^ 2) ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hLΔ 4)
    _ = p ^ (8 * D.v) * (8 * R ^ 4 * 1 * LB ^ 8) := by ring
    _ ≤ p ^ (8 * D.v) * (32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (by norm_num)) h8) hLB8)
    _ ≤ p ^ (8 * D.v) * p ^ (D.theta - 2) := Nat.mul_le_mul_left _ hθp
    _ = p ^ (8 * D.v + D.theta - 2) := by
        rw [← pow_add]
        congr 1
        omega
    _ ≤ p ^ (8 * D.v + D.theta - 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Condition (B5) in part (b)** (write-up: step in proof of `prop:clean`(b)):
`∑_s a_s > 3 (p-1)(|I| + |I'|)` for the family belonging to `𝓔`. -/
theorem IsValid.cleanB_sum [NeZero n₀] (hD : D.IsValid) {s s' : ZMod n₀} (hs : s ∈ D.heads)
    (hs' : s' ∈ D.heads) (hne : s ≠ s') {Z : CyclicPoly n} {G : CyclicPoly R}
    (hZG : IsSignMultiplier p n₀ R (2 * D.v) (D.deltaB s s') Z G) :
    3 * ((p : ℤ) - 1) * (((thicken (supp0 n₀ (D.xiB s s' Z)) D.theta).card : ℤ) +
        (thicken (supp0 n₀ (D.etaB s s' Z)) D.theta).card) <
      ∑ y, plainFamily p D.t D.EB y := by
  obtain ⟨hm, -, -, -, -, -⟩ := hD.cleanB_bounds hs hs' hne hZG
  obtain ⟨hθ1, hθ2, hb⟩ := hD.sizes
  obtain ⟨hM0, -⟩ := hD.one_le_M0_M1
  have hθ2' : 2 ≤ D.theta := two_le_locTheta p R D.M0 D.M1
  have hp5 := hD.loc.five_le_p
  have hodd : Odd p := hD.loc.prime.odd_of_ne_two (by omega)
  have hprice := sum_plainFamily (p := p) hodd D.t D.EB
  have hU := hD.card_EB_union_le
  have hIcard : (thicken (supp0 n₀ (D.xiB s s' Z)) D.theta).card +
      (thicken (supp0 n₀ (D.etaB s s' Z)) D.theta).card ≤ 2 * (D.M0 ^ 8 * D.theta) := by
    have h1 := card_thicken_le (supp0 n₀ (D.xiB s s' Z)) D.theta
    have h2 := card_thicken_le (supp0 n₀ (D.etaB s s' Z)) D.theta
    calc _ ≤ (supp0 n₀ (D.xiB s s' Z)).card * D.theta +
          (supp0 n₀ (D.etaB s s' Z)).card * D.theta := Nat.add_le_add h1 h2
      _ = ((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card) * D.theta := by
          ring
      _ ≤ (2 * D.M0 ^ 8) * D.theta := Nat.mul_le_mul_right _ hm
      _ = 2 * (D.M0 ^ 8 * D.theta) := by ring
  have hv1 : 1 ≤ D.v := by
    have : 1 ≤ D.M0 ^ 8 * D.theta := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    omega
  have hIz : ((thicken (supp0 n₀ (D.xiB s s' Z)) D.theta).card : ℤ) +
      (thicken (supp0 n₀ (D.etaB s s' Z)) D.theta).card ≤ (2 * (D.M0 ^ 8 * D.theta) : ℕ) := by
    exact_mod_cast hIcard
  have hUz : ((D.EB ∪ D.EB.image (· - D.t)).card : ℤ) ≤ (3 * (1000 * D.v) : ℕ) := by
    exact_mod_cast hU
  have hn₀z : (4 * (1000 * D.v) : ℕ) ≤ (n₀ : ℤ) := by exact_mod_cast hb
  have hvz : (4 * (D.M0 ^ 8 * D.theta) : ℕ) ≤ (D.v : ℤ) := by exact_mod_cast hθ2
  have hv1z : (1 : ℤ) ≤ D.v := by exact_mod_cast hv1
  have hp1 : (4 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    linarith
  push_cast at hIz hUz hn₀z hvz
  have hp0 : (0 : ℤ) ≤ (p : ℤ) - 1 := by linarith
  have ha := mul_le_mul_of_nonneg_left (show (1000 : ℤ) * D.v ≤ (n₀ : ℤ) -
    ((D.EB ∪ D.EB.image (· - D.t)).card : ℤ) by linarith) hp0
  have hb' := mul_le_mul_of_nonneg_left hIz hp0
  have hc := mul_le_mul_of_nonneg_left hvz hp0
  have hd : (0 : ℤ) < ((p : ℤ) - 1) * D.v := mul_pos (by linarith) (by linarith)
  linarith

/-- **The hypotheses of `prop:basic` in part (b)** (write-up: step in proof of
`prop:clean`(b)): `prop:basic` applies with `r = 2`, `j₁ = 0`, `j₂ = \tilde t`,
`G₁ = G₂ = G`, `b₁ = b₂ = 1000 v`, `λ₁ = λ₂ = 8v + θ`, and the family belonging to `𝓔`. -/
theorem IsValid.cleanB_basicHyp [NeZero n₀] (hD : D.IsValid) (ht : 1000 * D.v < cabs D.t)
    {s s' : ZMod n₀} (hs : s ∈ D.heads) (hs' : s' ∈ D.heads) (hcl : D.IsClean s)
    (hcl' : D.IsClean s') (hne : s ≠ s') {Z : CyclicPoly n} {G : CyclicPoly R}
    (hZG : IsSignMultiplier p n₀ R (2 * D.v) (D.deltaB s s') Z G) :
    BasicHyp p n n₀ R D.d D.t (plainFamily p D.t D.EB) (D.xiB s s' Z) (D.etaB s s' Z)
      ![(0 : ZMod n), D.tt] ![G, G] ![1000 * D.v, 1000 * D.v]
      ![8 * D.v + D.theta, 8 * D.v + D.theta] D.theta := by
  obtain ⟨-, hξ, hη, hG, hl1, hlb⟩ := hD.cleanB_bounds hs hs' hne hZG
  have hZ6 : HasWidthLE n₀ (6 * D.v) Z := fun j hj ↦ (hZG.width_Z j hj).trans (by omega)
  obtain ⟨hdE, hdI, hdI'⟩ := hD.cleanB_disjoint ht hs hs' hcl hcl' hne hZ6
  have hp5 := hD.loc.five_le_p
  have hodd : Odd p := hD.loc.prime.odd_of_ne_two (by omega)
  obtain ⟨hEU, h0, h1⟩ := hD.basicUnion_two
  have hvt : D.v < cabs D.t := by omega
  refine
    { a_nonneg := plainFamily_nonneg D.t D.EB
      a_add_le := plainFamily_add_le hodd D.t D.EB
      rel := ?_
      one_le_lam := Fin.forall_fin_two.mpr ⟨hl1, hl1⟩
      lam_le_b := Fin.forall_fin_two.mpr ⟨hlb, hlb⟩
      one_le_theta := by have := two_le_locTheta p R D.M0 D.M1; exact le_trans (by norm_num) this
      disjoint_E := ?_
      a_eq_zero := fun y hy ↦ by
        rw [hEU] at hy
        exact plainFamily_eq_zero D.t D.EB hy
      disjoint_I := by rw [hEU]; exact hdI
      disjoint_I' := by rw [hEU]; exact hdI'
      coeff_ξ := hξ
      coeff_η' := hη
      coeff_G := Fin.forall_fin_two.mpr ⟨hG, hG⟩
      sum_a := hD.cleanB_sum hs hs' hne hZG }
  · rw [rowSum_two]
    exact hD.isRelation_xiB hvt hs hs' hZG.evalAtP_eq
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩ <;> intro hne'
    · exact absurd rfl hne'
    · rw [h0, h1]
      exact hdE
    · rw [h0, h1]
      exact hdE.symm
    · exact absurd rfl hne'

/-- **Clean clusters for a large shift** (write-up: `prop:clean`(b)).  If `|t| > 1000 v`,
then `Π (b_𝔠 c_𝔠' - b_𝔠' c_𝔠) = 0` for all clean clusters `𝔠`, `𝔠'`. -/
theorem IsValid.piElem_mul_minor_eq_zero (hD : D.IsValid) (ht : 1000 * D.v < cabs D.t)
    {s s' : ZMod n₀} (hs : s ∈ D.heads) (hs' : s' ∈ D.heads) (hcl : D.IsClean s)
    (hcl' : D.IsClean s') :
    piElem R * (D.coeffB s * D.coeffC s' - D.coeffB s' * D.coeffC s) = 0 := by
  have hS' := hD.loc.toSubringSetup
  have : NeZero n₀ := ⟨hS'.n₀_pos.ne'⟩
  have hp5 := hD.loc.five_le_p
  by_cases hne : s = s'
  · subst hne
    ring
  by_contra hPi
  obtain ⟨hθ1, hθ2, hb⟩ := hD.sizes
  obtain ⟨hM0, -⟩ := hD.one_le_M0_M1
  have hθ2' : 2 ≤ D.theta := two_le_locTheta p R D.M0 D.M1
  have h8 : 1 ≤ D.M0 ^ 8 := Nat.one_le_pow _ _ hM0
  have hX2 : 2 ≤ D.M0 ^ 8 * D.theta := le_trans hθ2' (Nat.le_mul_of_pos_left _ h8)
  obtain ⟨hw, hcol⟩ := hD.deltaB_width_collected hs hs'
  obtain ⟨Z, G, hZG⟩ := exists_isSignMultiplier (p := p) hS' (by omega) hD.R_ge
    hD.loc.coprime_R_six (k := 2 * D.v) (by omega) hw (by rw [hcol]; exact hPi)
  have hB := hD.cleanB_basicHyp ht hs hs' hcl hcl' hne hZG
  have hineq := basic_inequality hD.loc hB
  obtain ⟨hm, -, -, -, -, hlb⟩ := hD.cleanB_bounds hs hs' hne hZG
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hineq
  -- the left side
  have hRr : (0 : ℝ) < R := by exact_mod_cast hS'.R_pos
  have hneg : (19 : ℝ) / 25 ≤ (negCount G : ℝ) / R := by
    rw [div_le_div_iff₀ (by norm_num) hRr]
    have := hZG.negCount_ge
    have : ((19 * R : ℕ) : ℝ) ≤ ((25 * negCount G : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hbl : (0 : ℝ) ≤ ((1000 * D.v : ℕ) : ℝ) - ((8 * D.v + D.theta : ℕ) : ℝ) := by
    have : ((8 * D.v + D.theta : ℕ) : ℝ) ≤ ((1000 * D.v : ℕ) : ℝ) := by exact_mod_cast hlb
    linarith
  have hL := mul_le_mul_of_nonneg_right hneg hbl
  -- the right side
  have hodd : Odd p := hD.loc.prime.odd_of_ne_two (by omega)
  have hprice := sum_plainFamily (p := p) hodd D.t D.EB
  have hpr : (4 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hS : (∑ y, (plainFamily p D.t D.EB y : ℝ)) / ((p : ℝ) - 1) =
      ((n₀ : ℝ) - ((D.EB ∪ D.EB.image (· - D.t)).card : ℝ)) / 2 := by
    have h := (Int.cast_inj (α := ℝ)).mpr hprice
    push_cast at h
    rw [div_eq_div_iff (by linarith) (by norm_num)]
    linarith
  have hUr : ((D.EB ∪ D.EB.image (· - D.t)).card : ℝ) ≤ ((3 * (1000 * D.v) : ℕ) : ℝ) := by
    exact_mod_cast hD.card_EB_union_le
  have hIcard : (thicken (supp0 n₀ (D.xiB s s' Z)) D.theta).card +
      (thicken (supp0 n₀ (D.etaB s s' Z)) D.theta).card ≤ 2 * (D.M0 ^ 8 * D.theta) := by
    have h1 := card_thicken_le (supp0 n₀ (D.xiB s s' Z)) D.theta
    have h2 := card_thicken_le (supp0 n₀ (D.etaB s s' Z)) D.theta
    calc _ ≤ (supp0 n₀ (D.xiB s s' Z)).card * D.theta +
          (supp0 n₀ (D.etaB s s' Z)).card * D.theta := Nat.add_le_add h1 h2
      _ = ((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card) * D.theta := by
          ring
      _ ≤ (2 * D.M0 ^ 8) * D.theta := Nat.mul_le_mul_right _ hm
      _ = 2 * (D.M0 ^ 8 * D.theta) := by ring
  have hIr : ((thicken (supp0 n₀ (D.xiB s s' Z)) D.theta).card : ℝ) +
      (thicken (supp0 n₀ (D.etaB s s' Z)) D.theta).card ≤
        ((2 * (D.M0 ^ 8 * D.theta) : ℕ) : ℝ) := by
    exact_mod_cast hIcard
  have hm1 : (((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card : ℕ) : ℝ) +
      1 ≤ ((2 * (D.M0 ^ 8 * D.theta) : ℕ) : ℝ) := by
    have : (supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card + 1 ≤
        2 * (D.M0 ^ 8 * D.theta) := by
      calc _ ≤ D.M0 ^ 8 * 2 + D.M0 ^ 8 * 2 := by omega
        _ = 2 * (D.M0 ^ 8 * 2) := by ring
        _ ≤ 2 * (D.M0 ^ 8 * D.theta) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hθ2')
    exact_mod_cast this
  have hm2 : (((supp0 n₀ (D.xiB s s' Z)).card + (supp0 n₀ (D.etaB s s' Z)).card : ℕ) + 1 : ℝ) /
      ((p : ℝ) - 1) ≤ ((2 * (D.M0 ^ 8 * D.theta) : ℕ) : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    have h0 : (0 : ℝ) ≤ (((supp0 n₀ (D.xiB s s' Z)).card +
        (supp0 n₀ (D.etaB s s' Z)).card : ℕ) : ℝ) := by positivity
    nlinarith
  have hX : 4 * ((D.M0 ^ 8 * D.theta : ℕ) : ℝ) ≤ D.v := by exact_mod_cast hθ2
  have hθr : 4 * (D.theta : ℝ) ≤ D.v := by
    have : 4 * D.theta ≤ D.v := by omega
    exact_mod_cast this
  have hv1 : (1 : ℝ) ≤ D.v := by exact_mod_cast (show 1 ≤ D.v by omega)
  rw [hS] at hineq
  push_cast at hineq hL hUr hIr hm2 hX hbl
  linarith

end ClusterData

end DembowskiOstrom.Localization
