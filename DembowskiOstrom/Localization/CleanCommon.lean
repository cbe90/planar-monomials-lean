module

public import DembowskiOstrom.Localization.ClusterData

@[expose] public section

/-!
# The clean clusters: common preparations

Write-up: `localization.tex`, Section "The clean clusters" (`sec:clean`):
`def:plainfamily`, `eq:price`, and the facts collected at the beginning of the proof of
`prop:clean` (`eq:sizes`, `eq:farmarks`, `eq:avoidance`), used in both parts.

`b = 1000 v` and `𝓔₀ = [0, b)` (`ClusterData.E0`).
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-! ### The family belonging to a set (`def:plainfamily`) -/

/-- **The family belonging to `𝓔`** (write-up: `def:plainfamily`): `a_s = 0` for
`s ∈ 𝓔 ∪ (𝓔 - t)` and `a_s = (p-1)/2` otherwise. -/
def plainFamily (p : ℕ) {n₀ : ℕ} (t : ZMod n₀) (E : Finset (ZMod n₀)) (s : ZMod n₀) : ℤ :=
  if s ∈ E ∪ E.image (· - t) then 0 else (((p - 1) / 2 : ℕ) : ℤ)

/-- The members of the family belonging to `𝓔` are nonnegative (write-up: after
`def:plainfamily`). -/
theorem plainFamily_nonneg (t : ZMod n₀) (E : Finset (ZMod n₀)) (s : ZMod n₀) :
    0 ≤ plainFamily p t E s := by
  unfold plainFamily
  split_ifs <;> positivity

/-- `a_s + a_{s-t} ≤ p - 1` (write-up: after `def:plainfamily`). -/
theorem plainFamily_add_le (hp : Odd p) (t : ZMod n₀) (E : Finset (ZMod n₀)) (s : ZMod n₀) :
    plainFamily p t E s + plainFamily p t E (s - t) ≤ (p : ℤ) - 1 := by
  obtain ⟨k, rfl⟩ := hp
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  unfold plainFamily
  rw [hk]
  split_ifs <;> push_cast <;> omega

/-- The family belonging to `𝓔` vanishes on `𝓔 ∪ (𝓔 - t)`. -/
theorem plainFamily_eq_zero (t : ZMod n₀) (E : Finset (ZMod n₀)) {s : ZMod n₀}
    (hs : s ∈ E ∪ E.image (· - t)) : plainFamily p t E s = 0 := by
  unfold plainFamily
  exact ite_eq_left hs

/-- **The price** (write-up: `eq:price`), doubled and multiplied by `p - 1`:
`(p-1) n₀ - 2 ∑_s a_s = (p-1) |𝓔 ∪ (𝓔 - t)|`, i.e.
`n₀/2 - (1/(p-1)) ∑_s a_s = |𝓔 ∪ (𝓔 - t)| / 2`. -/
theorem sum_plainFamily [NeZero n₀] (hp : Odd p) (t : ZMod n₀) (E : Finset (ZMod n₀)) :
    2 * ∑ s, plainFamily p t E s =
      ((p : ℤ) - 1) * ((n₀ : ℤ) - (E ∪ E.image (· - t)).card) := by
  classical
  obtain ⟨k, rfl⟩ := hp
  have hk : (2 * k + 1 - 1) / 2 = k := by omega
  set U := E ∪ E.image (· - t) with hU
  unfold plainFamily
  rw [hk, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.univ.filter fun s ↦ s ∉ U) = Uᶜ := by
    ext s
    simp
  have hle : U.card ≤ n₀ := by
    have := Finset.card_le_univ U
    rwa [ZMod.card] at this
  rw [← hU, hf, Finset.card_compl, ZMod.card, Nat.cast_sub hle]
  push_cast
  ring

/-! ### The facts collected at the beginning of the proof of `prop:clean` -/

/-- **Avoidance** (write-up: `eq:avoidance`).  Let `b = 1000 v`, `4θ ≤ v`, `4b ≤ n₀`.  If
`|ρ| > b` and `0 ≤ δ ≤ 7v`, then `[ρ + δ, ρ + δ + θ)` is disjoint from `𝓔₀ = [0, b)`. -/
theorem disjoint_cycInterval_of_far {v θ : ℕ} (hθ : 4 * θ ≤ v) (_hb : 4 * (1000 * v) ≤ n₀)
    {ρ : ZMod n₀} (hρ : 1000 * v < cabs ρ) {δ : ℕ} (hδ : δ ≤ 7 * v) :
    Disjoint (cycInterval (ρ + (δ : ZMod n₀)) θ) (cycInterval 0 (1000 * v)) := by
  rw [Finset.disjoint_left]
  intro x hx hx0
  obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hx
  obtain ⟨m, hm, hxm⟩ := mem_cycInterval.mp hx0
  have hρeq : ρ = (((m : ℤ) - δ - l : ℤ) : ZMod n₀) := by
    push_cast
    linear_combination hxm
  have := cabs_intCast_le (m := n₀) ((m : ℤ) - δ - l)
  rw [← hρeq] at this
  omega

/-- If `|t| ≤ v`, the set `[0, b) ∪ ([0, b) - t)` consists of the classes of at most
`b + v` consecutive integers (write-up: step in proof of `prop:clean`(a)). -/
theorem card_cycInterval_union_sub_le {v : ℕ} {t : ZMod n₀} (ht : cabs t ≤ v) (b : ℕ) :
    (cycInterval (0 : ZMod n₀) b ∪ (cycInterval 0 b).image (· - t)).card ≤ b + v := by
  classical
  have hcard : ∀ (s : ZMod n₀) (k : ℕ), (cycInterval s k).card ≤ k := fun s k ↦
    Finset.card_image_le.trans (Finset.card_range k).le
  have htv : (t.valMinAbs.natAbs) ≤ v := ht
  have ht' : ((t.valMinAbs : ℤ) : ZMod n₀) = t := ZMod.coe_valMinAbs t
  rcases le_or_gt 0 t.valMinAbs with hτ | hτ
  · set T := t.valMinAbs.toNat with hT
    have htT : t = (T : ZMod n₀) := by
      have h1 : ((T : ℕ) : ℤ) = t.valMinAbs := Int.toNat_of_nonneg hτ
      rw [← Int.cast_natCast, h1, ht']
    have hsub : cycInterval (0 : ZMod n₀) b ∪ (cycInterval 0 b).image (· - t) ⊆
        cycInterval (-(T : ZMod n₀)) (b + T) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hx
        exact mem_cycInterval.mpr ⟨T + l, by omega, by push_cast; ring⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hy
        exact mem_cycInterval.mpr ⟨l, by omega, by rw [htT]; ring⟩
    have := (Finset.card_le_card hsub).trans (hcard _ _)
    omega
  · set T := (-t.valMinAbs).toNat with hT
    have htT : t = -(T : ZMod n₀) := by
      have h1 : ((T : ℕ) : ℤ) = -t.valMinAbs := Int.toNat_of_nonneg (by omega)
      rw [← Int.cast_natCast, h1, Int.cast_neg, neg_neg, ht']
    have hsub : cycInterval (0 : ZMod n₀) b ∪ (cycInterval 0 b).image (· - t) ⊆
        cycInterval 0 (b + T) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hx
        exact mem_cycInterval.mpr ⟨l, by omega, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨l, hl, rfl⟩ := mem_cycInterval.mp hy
        exact mem_cycInterval.mpr ⟨l + T, by omega, by rw [htT]; push_cast; ring⟩
    have := (Finset.card_le_card hsub).trans (hcard _ _)
    omega

/-! ### Auxiliary facts on restrictions and supports -/

/-- `‖E_K‖₁ ≤ ‖E‖₁`. -/
theorem l1Norm_restrictRes_le (K : Finset (ZMod n₀)) (E : CyclicPoly n) :
    l1Norm (restrictRes n₀ K E) ≤ l1Norm E := by
  rw [l1Norm_eq_sum_of_subset _ (s := supp E) fun j hj ↦
    (ClusterData.mem_supp_restrictRes hj).2, l1Norm, Finsupp.sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [ClusterData.coeff_restrictRes]
  split_ifs <;> simp

/-- The coefficients of `E - E_K`. -/
theorem coeff_sub_restrictRes (K : Finset (ZMod n₀)) (E : CyclicPoly n) (j : ZMod n) :
    (E - restrictRes n₀ K E).coeff j = if residue n₀ j ∈ K then 0 else E.coeff j := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, ClusterData.coeff_restrictRes]
  split_ifs <;> ring

/-- `‖E - E_K‖₁ ≤ ‖E‖₁`. -/
theorem l1Norm_sub_restrictRes_le (K : Finset (ZMod n₀)) (E : CyclicPoly n) :
    l1Norm (E - restrictRes n₀ K E) ≤ l1Norm E := by
  rw [l1Norm_eq_sum_of_subset _ (s := supp E) fun j hj ↦ by
    rw [mem_supp_iff, coeff_sub_restrictRes] at hj
    split_ifs at hj
    · exact absurd rfl hj
    · exact mem_supp_iff.mpr hj, l1Norm, Finsupp.sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [coeff_sub_restrictRes]
  split_ifs <;> simp

/-- The residues of the exponents of `E - E_K` lie in `supp₀ E` and outside `K`. -/
theorem mem_supp0_sub_restrictRes {K : Finset (ZMod n₀)} {E : CyclicPoly n} {y : ZMod n₀}
    (hy : y ∈ supp0 n₀ (E - restrictRes n₀ K E)) : y ∈ supp0 n₀ E ∧ y ∉ K := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [mem_supp_iff, coeff_sub_restrictRes] at hj
  split_ifs at hj with h
  · exact absurd rfl hj
  · exact ⟨Finset.mem_image_of_mem _ (mem_supp_iff.mpr hj), h⟩

/-- The residues of the exponents of `X^{-\tilde s} Z E` are `i - s + z` with `z ∈ supp₀ Z`,
`i ∈ supp₀ E`. -/
theorem mem_supp0_xPow_mul_mul (hS : SubringSetup n n₀ R) {s : ZMod n₀} {Z E : CyclicPoly n}
    {y : ZMod n₀} (hy : y ∈ supp0 n₀ (xPow (-liftRes n s) * Z * E)) :
    ∃ z ∈ supp0 n₀ Z, ∃ i ∈ supp0 n₀ E, y = i - s + z := by
  have := hS.neZero
  rw [mul_assoc, supp0_xPow_mul hS.dvd, Finset.mem_image] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨z, hz, i, hi, rfl⟩ := exists_add_of_mem_supp0_mul hS.dvd hw
  refine ⟨z, hz, i, hi, ?_⟩
  rw [residue_neg hS.dvd, residue_liftRes hS.dvd]
  ring

/-- `|supp₀ (E E')| ≤ |supp₀ E| |supp₀ E'|`. -/
theorem card_supp0_mul_le (hS : SubringSetup n n₀ R) (E E' : CyclicPoly n) :
    (supp0 n₀ (E * E')).card ≤ (supp0 n₀ E).card * (supp0 n₀ E').card := by
  classical
  have := hS.neZero
  have hsub : supp0 n₀ (E * E') ⊆ (supp0 n₀ E ×ˢ supp0 n₀ E').image fun x ↦ x.1 + x.2 := by
    intro y hy
    obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := exists_add_of_mem_supp0_mul hS.dvd hy
    exact Finset.mem_image.mpr ⟨(y₁, y₂), Finset.mem_product.mpr ⟨h₁, h₂⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans
    (Finset.card_product _ _).le)

/-- `|supp₀ (X^j E)| ≤ |supp₀ E|`. -/
theorem card_supp0_xPow_mul_le (hS : SubringSetup n n₀ R) (j : ZMod n) (E : CyclicPoly n) :
    (supp0 n₀ (xPow j * E)).card ≤ (supp0 n₀ E).card := by
  have := hS.neZero
  rw [supp0_xPow_mul hS.dvd]
  exact Finset.card_image_le

/-- `|⋃_{s ∈ S} [s, s+θ)| ≤ |S| θ`. -/
theorem card_thicken_le (S : Finset (ZMod n₀)) (θ : ℕ) : (thicken S θ).card ≤ S.card * θ := by
  classical
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ s ∈ S, (cycInterval s θ).card ≤ ∑ _s ∈ S, θ :=
        Finset.sum_le_sum fun s _ ↦ Finset.card_image_le.trans (Finset.card_range θ).le
    _ = S.card * θ := by rw [Finset.sum_const, smul_eq_mul]

/-- Residues of exponents of an element of width at most `k` are classes of integers in
`[0, k]`. -/
theorem val_le_of_mem_supp0 {k : ℕ} {E : CyclicPoly n} (hw : HasWidthLE n₀ k E) {y : ZMod n₀}
    (hy : y ∈ supp0 n₀ E) : y.val ≤ k := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  exact hw j hj

namespace ClusterData

variable {D : ClusterData p n n₀ R}

/-- `X^0 = 1`. -/
theorem xPow_zero' : xPow (0 : ZMod n) = 1 := by
  rw [xPow, monomial, AddMonoidAlgebra.one_def]

/-- The norms and numbers of terms of `A` and `B` are at most `M₁` and `M₀`. -/
theorem le_M0_M1 :
    l1Norm D.A ≤ D.M1 ∧ l1Norm D.B ≤ D.M1 ∧ numTerms D.A ≤ D.M0 ∧ numTerms D.B ≤ D.M0 := by
  unfold M0 M1 locM0 locM1
  omega

/-- `32 R⁴ M₀⁸ M₁⁸ ≤ p^{θ-2} < p^{θ-1}`. -/
theorem IsValid.theta_bound (hD : D.IsValid) :
    32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 ≤ p ^ (D.theta - 2) ∧
      p ^ (D.theta - 2) < p ^ (D.theta - 1) := by
  have hp : 2 ≤ p := by have := hD.loc.five_le_p; omega
  refine ⟨le_pow_locTheta_sub_two hp R D.M0 D.M1, Nat.pow_lt_pow_right (by omega) ?_⟩
  have := two_le_locTheta p R D.M0 D.M1
  show locTheta p R D.M0 D.M1 - 2 < locTheta p R D.M0 D.M1 - 1
  omega

/-- `𝓔₀ = [0, b)` with `b = 1000 v` (write-up: proof of `prop:clean`). -/
def E0 (D : ClusterData p n n₀ R) : Finset (ZMod n₀) :=
  cycInterval 0 (1000 * D.v)

/-- **Sizes** (write-up: `eq:sizes`): `θ ≤ M₀⁸ θ ≤ v/4` (in the form `4 M₀⁸ θ ≤ v`) and
`4b ≤ n₀` with `b = 1000 v`. -/
theorem IsValid.sizes (hD : D.IsValid) :
    D.theta ≤ D.M0 ^ 8 * D.theta ∧ 4 * (D.M0 ^ 8 * D.theta) ≤ D.v ∧ 4 * (1000 * D.v) ≤ n₀ := by
  have hM := hD.one_le_M0_M1.1
  have h8 : 1 ≤ D.M0 ^ 8 := Nat.one_le_pow _ _ hM
  have hv0 : D.v0 = 4 * D.M0 ^ 8 * D.theta := rfl
  have h1 := hD.v0_le
  have h2 := hD.v_le_V1
  have h3 := hD.n₀_ge
  refine ⟨Nat.le_mul_of_pos_left _ h8, ?_, by omega⟩
  rw [← mul_assoc, ← hv0]
  exact h1

/-- **Marks far from a cluster** (write-up: `eq:farmarks`): if `s` is the head of a
cluster, then `|y - s| > b = 1000 v` for every mark `y` outside that cluster (in
particular for the tags if the cluster is clean). -/
theorem IsValid.far_of_not_mem_cluster (hD : D.IsValid) {s : ZMod n₀} (hs : s ∈ D.heads)
    {y : ZMod n₀} (hy : y ∈ D.marks) (hyc : y ∉ D.cluster s) : 1000 * D.v < cabs (y - s) := by
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hs
  have hsm := hD.decomp.head_mem y₀ hy₀
  have hss := hD.decomp.head_head y₀ hy₀
  refine hD.decomp.far y hy _ hsm ?_
  rw [hss]
  intro h
  exact hyc (Finset.mem_filter.mpr ⟨hy, h⟩)

/-- The elements of a cluster have the form `s + k` with `0 ≤ k ≤ v`, where `s` is its
head (write-up: (C1) in `def:clusters`, as used in the proofs of `prop:clean`). -/
theorem IsValid.exists_of_mem_cluster (hD : D.IsValid) {s y : ZMod n₀}
    (hy : y ∈ D.cluster s) : ∃ k : ℕ, k ≤ D.v ∧ y = s + (k : ZMod n₀) := by
  obtain ⟨hym, hys⟩ := Finset.mem_filter.mp hy
  obtain ⟨k, hk, hyk⟩ := hD.decomp.exists_le_scale y hym
  exact ⟨k, hk, by rw [hyk, hys]⟩

end ClusterData

end DembowskiOstrom.Localization
