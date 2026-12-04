module

public import DembowskiOstrom.Localization.CleanSmallShift
public import DembowskiOstrom.Localization.CleanLargeShift

@[expose] public section

/-!
# The localized relation

Write-up: `localization.tex`, Section "The localized relation" (`sec:localized`),
`prop:localized` (with `eq:cleanvanish`, `eq:phinorms`).

* `F = Π (φ₀ + X^{-\tilde t} φ₁)` is `locF n n₀ \tilde t φ₀ φ₁`.
* `𝒴` (heads of the clusters that are not clean) is `ClusterData.dirtyHeads`, and
  `B₁ = ∑_{𝔠 not clean} X^{\tilde s_𝔠} Π (φ₀ b_𝔠 + φ₁ c_𝔠)` is `ClusterData.localizedB`.

The proof is split into:
* `IsValid.exists_phi`: the choice of `φ₀`, `φ₁` (`eq:cleanvanish`, `eq:phinorms`, and
  the case distinction needed for (b));
* `IsValid.evalAtP_localizedB`, `IsValid.residue_mem_dirtyHeads`,
  `IsValid.card_dirtyHeads_le`, `residue_mem_of_mem_supp_mul_locF`: parts (a), (c);
* `IsValid.l1Norm_mul_locF_add_le`: part (d);
* `IsValid.evalAtP_locF_ne_zero`: part (b), via `lem:separation`;
* `exists_localizedRelation`: the proposition.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-- `F = Π (φ₀ + X^{-\tilde t} φ₁) ∈ ℛ_n` for `φ₀, φ₁ ∈ ℛ'` (write-up:
`prop:localized`; used in smallradical.tex, `lem:liftF` and Step 6). -/
noncomputable def locF (n n₀ : ℕ) {R : ℕ} (tt : ZMod n) (φ₀ φ₁ : CyclicPoly R) :
    CyclicPoly n :=
  incl n n₀ (piElem R) * (incl n n₀ φ₀ + xPow (-tt) * incl n n₀ φ₁)

/-! ### Auxiliary facts -/

/-- `j̄` is the image of `j` under the cast `ℤ/nℤ → ℤ/n₀ℤ`. -/
theorem residue_eq_cast [NeZero n] (j : ZMod n) : residue n₀ j = ZMod.cast j :=
  (ZMod.cast_eq_val j).symm

/-- The residue of an integer. -/
theorem residue_intCast [NeZero n] (h : n₀ ∣ n) (z : ℤ) :
    residue n₀ (z : ZMod n) = (z : ZMod n₀) := by
  rw [residue_eq_cast, ZMod.cast_intCast h]

/-- `|[j̄]_{n₀}| ≤ |[j]_n|`. -/
theorem cabs_residue_le [NeZero n] (h : n₀ ∣ n) (x : ZMod n) : cabs (residue n₀ x) ≤ cabs x := by
  have hx : residue n₀ x = ((x.valMinAbs : ℤ) : ZMod n₀) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs x]
    exact residue_intCast h _
  rw [hx]
  exact cabs_intCast_le _

/-- If `x ≠ 0` and `x̄ = 0`, then `|[x]_n| ≥ n₀`. -/
theorem le_cabs_of_residue_eq_zero [NeZero n] (h : n₀ ∣ n) {x : ZMod n} (hx : x ≠ 0)
    (hr : residue n₀ x = 0) : n₀ ≤ cabs x := by
  have hr' : ((x.valMinAbs : ℤ) : ZMod n₀) = 0 := by
    rw [← residue_intCast h, ZMod.coe_valMinAbs]
    exact hr
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hr'
  have hne : x.valMinAbs ≠ 0 := fun h0 ↦ hx ((ZMod.valMinAbs_eq_zero x).mp h0)
  obtain ⟨c, hc⟩ := hr'
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc
    exact hne hc
  unfold cabs
  rw [hc, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hc0)

/-- The exponents of `incl G` have residue `0`. -/
theorem residue_of_mem_supp_incl (hS : SubringSetup n n₀ R) (G : CyclicPoly R) {x : ZMod n}
    (hx : x ∈ supp (incl n n₀ G)) : residue n₀ x = 0 := by
  rw [supp_incl hS, Finset.mem_image] at hx
  obtain ⟨q, _, rfl⟩ := hx
  rw [residue_natCast hS.dvd, Nat.cast_mul, ZMod.natCast_self, zero_mul]

/-- The exponents of a finite sum. -/
theorem supp_sum_subset {ι : Type*} (s : Finset ι) (f : ι → CyclicPoly n) :
    supp (∑ i ∈ s, f i) ⊆ s.biUnion fun i ↦ supp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro j hj
      simp [mem_supp_iff] at hj
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.biUnion_insert]
      exact (supp_add_subset _ _).trans (Finset.union_subset_union le_rfl ih)

/-- `‖1‖₁ = 1`. -/
theorem l1Norm_one' : l1Norm (1 : CyclicPoly R) = 1 := by
  rw [AddMonoidAlgebra.one_def]
  exact l1Norm_monomial 0 1

/-- `F = X^0 incl(Π φ₀) + X^{-\tilde t} incl(Π φ₁)`. -/
theorem locF_eq (hS : SubringSetup n n₀ R) (tt : ZMod n) (φ₀ φ₁ : CyclicPoly R) :
    locF n n₀ tt φ₀ φ₁ =
      xPow 0 * incl n n₀ (piElem R * φ₀) + xPow (-tt) * incl n n₀ (piElem R * φ₁) := by
  rw [locF, incl_mul hS, incl_mul hS, ClusterData.xPow_zero']
  ring

/-- `‖F‖₁ ≤ R (‖φ₀‖₁ + ‖φ₁‖₁)` (write-up: proof of `prop:localized`, by `eq:Pinorm`). -/
theorem l1Norm_locF_le (hS : SubringSetup n n₀ R) (tt : ZMod n) (φ₀ φ₁ : CyclicPoly R) :
    l1Norm (locF n n₀ tt φ₀ φ₁) ≤ R * (l1Norm φ₀ + l1Norm φ₁) := by
  unfold locF
  refine (l1Norm_mul_le _ _).trans (Nat.mul_le_mul ?_ ?_)
  · rw [l1Norm_incl hS]
    exact l1Norm_piElem_le_self hS.R_pos
  · refine (l1Norm_add_le _ _).trans ?_
    rw [l1Norm_xPow_mul, l1Norm_incl hS, l1Norm_incl hS]

/-- **The residues of the exponents of `F`** (write-up: proof of
`prop:localized`(c); smallradical.tex, Step 6): every exponent of
`F = Π (φ₀ + X^{-\tilde t} φ₁)` has residue `0` or `-\bar{\tilde t}` modulo `n₀`. -/
theorem residue_of_mem_supp_locF (hS : SubringSetup n n₀ R) (tt : ZMod n)
    (φ₀ φ₁ : CyclicPoly R) {j : ZMod n} (hj : j ∈ supp (locF n n₀ tt φ₀ φ₁)) :
    residue n₀ j = 0 ∨ residue n₀ j = -residue n₀ tt := by
  have := hS.neZero
  rw [locF_eq hS] at hj
  rcases Finset.mem_union.mp (supp_add_subset _ _ hj) with h | h
  · left
    rw [residue_of_mem_supp_xPow_mul_incl hS _ _ h, residue_zero]
  · right
    rw [residue_of_mem_supp_xPow_mul_incl hS _ _ h, residue_neg hS.dvd]

/-- **The residues of the exponents of `AF`** (write-up: `prop:localized`(c), second
part): they belong to `supp₀ A ∪ (supp₀ A - t)`. -/
theorem residue_mem_of_mem_supp_mul_locF {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}
    (hS : LocHyp p n n₀ R d t tt) (A : CyclicPoly n) (φ₀ φ₁ : CyclicPoly R) {j : ZMod n}
    (hj : j ∈ supp (A * locF n n₀ tt φ₀ φ₁)) :
    residue n₀ j ∈ supp0 n₀ A ∪ (supp0 n₀ A).image (· - t) := by
  have hS' := hS.toSubringSetup
  have := hS'.neZero
  have hmem : residue n₀ j ∈ supp0 n₀ (A * locF n n₀ tt φ₀ φ₁) :=
    Finset.mem_image_of_mem _ hj
  obtain ⟨a, ha, f, hf, he⟩ := exists_add_of_mem_supp0_mul hS'.dvd hmem
  obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hf
  rw [he]
  rcases residue_of_mem_supp_locF hS' tt φ₀ φ₁ hj' with h0 | h1
  · rw [h0, add_zero]
    exact Finset.mem_union_left _ ha
  · rw [h1, hS.residue_tt, ← sub_eq_add_neg]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)

namespace ClusterData

/-- `𝒴`: the heads of the clusters that are not clean (write-up: proof of
`prop:localized`). -/
noncomputable def dirtyHeads (D : ClusterData p n n₀ R) : Finset (ZMod n₀) :=
  D.heads.filter fun s => ¬ Disjoint (D.cluster s) D.tags

/-- `B₁ = ∑_{𝔠 not clean} X^{\tilde s_𝔠} Π (φ₀ b_𝔠 + φ₁ c_𝔠)` (write-up: proof of
`prop:localized`). -/
noncomputable def localizedB (D : ClusterData p n n₀ R) (φ₀ φ₁ : CyclicPoly R) :
    CyclicPoly n :=
  ∑ s ∈ D.dirtyHeads,
    xPow (liftRes n s) * incl n n₀ (piElem R * (φ₀ * D.coeffB s + φ₁ * D.coeffC s))

variable {D : ClusterData p n n₀ R}

/-- **The elements `φ₀`, `φ₁`** (write-up: step in proof of `prop:localized`).  There are
`φ₀, φ₁ ∈ ℛ'` with `Π (φ₀ b_𝔠 + φ₁ c_𝔠) = 0` for every clean cluster (`eq:cleanvanish`)
and `‖φ₀‖₁ + ‖φ₁‖₁ ≤ 2 p^v M₁` (`eq:phinorms`), such that either `(φ₀, φ₁) = (1, 0)`, or
`|t| > 1000 v` and `(φ₀, φ₁) = (c_{𝔠₀}, -b_{𝔠₀})` for a clean cluster `𝔠₀` with
`Π b_{𝔠₀} ≠ 0`. -/
theorem IsValid.exists_phi (hD : D.IsValid) :
    ∃ φ₀ φ₁ : CyclicPoly R,
      (∀ s ∈ D.heads, D.IsClean s → piElem R * (φ₀ * D.coeffB s + φ₁ * D.coeffC s) = 0) ∧
      l1Norm φ₀ + l1Norm φ₁ ≤ 2 * p ^ D.v * D.M1 ∧
      ((φ₀ = 1 ∧ φ₁ = 0) ∨
        (1000 * D.v < cabs D.t ∧ ∃ s₀ ∈ D.heads, D.IsClean s₀ ∧
          piElem R * D.coeffB s₀ ≠ 0 ∧ φ₀ = D.coeffC s₀ ∧ φ₁ = -D.coeffB s₀)) := by
  obtain ⟨-, hM1⟩ := hD.one_le_M0_M1
  have hp0 : 0 < p := by have := hD.loc.five_le_p; omega
  have hpv : 1 ≤ p ^ D.v := Nat.one_le_pow _ _ hp0
  by_cases hall : ∀ s ∈ D.heads, D.IsClean s → piElem R * D.coeffB s = 0
  · refine ⟨1, 0, fun s hs hcl ↦ ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · rw [one_mul, zero_mul, add_zero]
      exact hall s hs hcl
    · rw [l1Norm_one', l1Norm_zero, add_zero]
      calc 1 ≤ p ^ D.v * D.M1 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        _ ≤ 2 * (p ^ D.v * D.M1) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * p ^ D.v * D.M1 := by ring
  · simp only [not_forall] at hall
    obtain ⟨s₀, hs₀, hcl₀, hb₀⟩ := hall
    have ht : 1000 * D.v < cabs D.t := by
      rcases hD.cabs_t_le_or_gt with h | h
      · exact absurd (hD.piElem_mul_coeffB_eq_zero h hs₀ hcl₀) hb₀
      · exact h
    refine ⟨D.coeffC s₀, -D.coeffB s₀, fun s hs hcl ↦ ?_, ?_,
      Or.inr ⟨ht, s₀, hs₀, hcl₀, hb₀, rfl, rfl⟩⟩
    · have := hD.piElem_mul_minor_eq_zero ht hs hs₀ hcl hcl₀
      rw [← this]
      ring
    · rw [l1Norm_neg]
      have h1 := hD.l1Norm_coeffC_le hs₀
      have h2 := hD.l1Norm_coeffB_le hs₀
      have h3 : l1Norm (D.partB s₀) ≤ D.M1 := by
        unfold partB
        exact (l1Norm_restrictRes_le _ _).trans (le_M0_M1 (D := D)).2.1
      have h4 : l1Norm (D.partB' s₀) ≤ D.M1 := by
        unfold partB'
        refine (l1Norm_restrictRes_le _ _).trans ?_
        rw [B', l1Norm_xPow_mul]
        exact (le_M0_M1 (D := D)).2.1
      calc l1Norm (D.coeffC s₀) + l1Norm (D.coeffB s₀)
          ≤ p ^ D.v * l1Norm (D.partB' s₀) + p ^ D.v * l1Norm (D.partB s₀) :=
            Nat.add_le_add h1 h2
        _ ≤ p ^ D.v * D.M1 + p ^ D.v * D.M1 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ h4) (Nat.mul_le_mul_left _ h3)
        _ = 2 * p ^ D.v * D.M1 := by ring

/-- **Part (a): `B₁(p) = B(p) F(p)`** (write-up: step in proof of `prop:localized`(a)),
given `eq:cleanvanish`. -/
theorem IsValid.evalAtP_localizedB (hD : D.IsValid) {φ₀ φ₁ : CyclicPoly R}
    (hvan : ∀ s ∈ D.heads, D.IsClean s → piElem R * (φ₀ * D.coeffB s + φ₁ * D.coeffC s) = 0) :
    evalAtP p n (D.localizedB φ₀ φ₁) =
      evalAtP p n D.B * evalAtP p n (locF n n₀ D.tt φ₀ φ₁) := by
  have hS' := hD.loc.toSubringSetup
  have hp : 0 < p := by have := hD.loc.five_le_p; omega
  have hn := hS'.n_pos
  have hterm : ∀ s, evalAtP p n (xPow (liftRes n s) *
      incl n n₀ (piElem R * (φ₀ * D.coeffB s + φ₁ * D.coeffC s))) =
      evalAtP p n (incl n n₀ (piElem R)) * (evalAtP p n (incl n n₀ φ₀) * evalAtP p n (D.partB s) +
        evalAtP p n (incl n n₀ φ₁) * evalAtP p n (D.partB' s)) := by
    intro s
    rw [hD.evalAtP_partB, hD.evalAtP_partB', evalAtP_mul hp hn, evalAtP_xPow, incl_mul hS',
      incl_add, incl_mul hS', incl_mul hS']
    simp only [evalAtP_mul hp hn, evalAtP_add]
    ring
  have hsum : ∑ s ∈ D.heads, evalAtP p n (xPow (liftRes n s) *
      incl n n₀ (piElem R * (φ₀ * D.coeffB s + φ₁ * D.coeffC s))) =
      evalAtP p n D.B * evalAtP p n (locF n n₀ D.tt φ₀ φ₁) := by
    simp only [hterm]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← evalAtP_sum, ← evalAtP_sum, hD.sum_partB, hD.sum_partB', B', locF]
    simp only [evalAtP_mul hp hn, evalAtP_add]
    ring
  rw [localizedB, evalAtP_sum, ← hsum, dirtyHeads, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  split_ifs with h
  · rw [hvan s hs h, incl_zero, mul_zero, evalAtP_zero]
  · rfl

/-- **Part (c): the residues of the exponents of `B₁` lie in `𝒴`** (write-up: step in
proof of `prop:localized`(c)). -/
theorem IsValid.residue_mem_dirtyHeads (hD : D.IsValid) (φ₀ φ₁ : CyclicPoly R) {j : ZMod n}
    (hj : j ∈ supp (D.localizedB φ₀ φ₁)) : residue n₀ j ∈ D.dirtyHeads := by
  have hS' := hD.loc.toSubringSetup
  have := hS'.neZero
  unfold localizedB at hj
  obtain ⟨s, hs, hjs⟩ := Finset.mem_biUnion.mp (supp_sum_subset _ _ hj)
  rw [residue_of_mem_supp_xPow_mul_incl hS' _ _ hjs, residue_liftRes hS'.dvd]
  exact hs

/-- **`|𝒴| ≤ 3 |supp A|`** (write-up: step in proof of `prop:localized`): each cluster that
is not clean contains a tag, and there are at most `3 |supp A|` tags. -/
theorem IsValid.card_dirtyHeads_le (_hD : D.IsValid) :
    D.dirtyHeads.card ≤ 3 * numTerms D.A := by
  have hsub : D.dirtyHeads ⊆ D.tags.image D.head := by
    intro s hs
    obtain ⟨-, hnd⟩ := Finset.mem_filter.mp hs
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨y, hyc, hyt⟩ := hnd
    exact Finset.mem_image.mpr ⟨y, hyt, (Finset.mem_filter.mp hyc).2⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  have h0 := card_supp0_le_numTerms (n₀ := n₀) D.A
  have h1 := Finset.card_union_le (supp0 n₀ D.A ∪ (supp0 n₀ D.A).image (· + D.t))
    ((supp0 n₀ D.A).image (· - D.t))
  have h2 := Finset.card_union_le (supp0 n₀ D.A) ((supp0 n₀ D.A).image (· + D.t))
  have h3 := Finset.card_image_le (s := supp0 n₀ D.A) (f := (· + D.t))
  have h4 := Finset.card_image_le (s := supp0 n₀ D.A) (f := (· - D.t))
  unfold tags
  omega

/-- **Part (d): the norms** (write-up: step in proof of `prop:localized`(d)): given
`eq:phinorms`, `‖AF‖₁ + ‖B₁‖₁ ≤ 2 R M₁² p^{2v} ≤ p^{2v+θ}`. -/
theorem IsValid.l1Norm_mul_locF_add_le (hD : D.IsValid) {φ₀ φ₁ : CyclicPoly R}
    (hφ : l1Norm φ₀ + l1Norm φ₁ ≤ 2 * p ^ D.v * D.M1) :
    l1Norm (D.A * locF n n₀ D.tt φ₀ φ₁) + l1Norm (D.localizedB φ₀ φ₁) ≤
      p ^ (2 * D.v + D.theta) := by
  have hS' := hD.loc.toSubringSetup
  have hR0 := hS'.R_pos
  have hp2 : 2 ≤ p := by have := hD.loc.five_le_p; omega
  obtain ⟨hM0, hM1⟩ := hD.one_le_M0_M1
  have hPi : l1Norm (piElem R) ≤ R := l1Norm_piElem_le_self hR0
  have hterm : ∀ s ∈ D.heads, l1Norm (xPow (liftRes n s) *
      incl n n₀ (piElem R * (φ₀ * D.coeffB s + φ₁ * D.coeffC s))) ≤
      R * (l1Norm φ₀ * (p ^ D.v * l1Norm (D.partB s)) +
        l1Norm φ₁ * (p ^ D.v * l1Norm (D.partB' s))) := by
    intro s hs
    rw [l1Norm_xPow_mul, l1Norm_incl hS']
    refine (l1Norm_mul_le _ _).trans (Nat.mul_le_mul hPi ?_)
    refine (l1Norm_add_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ (hD.l1Norm_coeffB_le hs))
    · exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ (hD.l1Norm_coeffC_le hs))
  have hB1 : l1Norm (D.localizedB φ₀ φ₁) ≤
      R * p ^ D.v * l1Norm D.B * (l1Norm φ₀ + l1Norm φ₁) := by
    unfold localizedB
    refine (l1Norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ s ∈ D.heads, l1Norm (xPow (liftRes n s) *
          incl n n₀ (piElem R * (φ₀ * D.coeffB s + φ₁ * D.coeffC s))) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ s ∈ D.heads, R * (l1Norm φ₀ * (p ^ D.v * l1Norm (D.partB s)) +
          l1Norm φ₁ * (p ^ D.v * l1Norm (D.partB' s))) := Finset.sum_le_sum hterm
      _ = R * p ^ D.v * l1Norm φ₀ * ∑ s ∈ D.heads, l1Norm (D.partB s) +
          R * p ^ D.v * l1Norm φ₁ * ∑ s ∈ D.heads, l1Norm (D.partB' s) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ by ring
      _ = R * p ^ D.v * l1Norm D.B * (l1Norm φ₀ + l1Norm φ₁) := by
          rw [hD.sum_l1Norm_partB, hD.sum_l1Norm_partB']
          ring
  have hA : l1Norm (D.A * locF n n₀ D.tt φ₀ φ₁) ≤ l1Norm D.A * (R * (2 * p ^ D.v * D.M1)) :=
    (l1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _
      ((l1Norm_locF_le hS' _ _ _).trans (Nat.mul_le_mul_left _ hφ)))
  have hB1' : l1Norm (D.localizedB φ₀ φ₁) ≤ R * p ^ D.v * l1Norm D.B * (2 * p ^ D.v * D.M1) :=
    hB1.trans (Nat.mul_le_mul_left _ hφ)
  have hM1' : l1Norm D.A + l1Norm D.B = D.M1 := rfl
  have hpv : 0 < p ^ D.v := Nat.pow_pos (by omega)
  have hkey : 2 * R * D.M1 ^ 2 ≤ p ^ D.theta := by
    calc 2 * R * D.M1 ^ 2 = 2 * R ^ 1 * 1 * D.M1 ^ 2 := by ring
      _ ≤ 32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
            (Nat.pow_le_pow_right hR0 (by norm_num))) (Nat.one_le_pow _ _ hM0))
            (Nat.pow_le_pow_right hM1 (by norm_num))
      _ ≤ p ^ (D.theta - 2) := hD.theta_bound.1
      _ ≤ p ^ D.theta := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  calc _ ≤ l1Norm D.A * (R * (2 * p ^ D.v * D.M1)) +
        R * p ^ D.v * l1Norm D.B * (2 * p ^ D.v * D.M1) := Nat.add_le_add hA hB1'
    _ ≤ l1Norm D.A * (R * (2 * p ^ D.v * D.M1)) * p ^ D.v +
        R * p ^ D.v * l1Norm D.B * (2 * p ^ D.v * D.M1) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hpv) _
    _ = (l1Norm D.A + l1Norm D.B) * D.M1 * (2 * R) * (p ^ D.v * p ^ D.v) := by ring
    _ = 2 * R * D.M1 ^ 2 * p ^ (2 * D.v) := by
        rw [hM1', ← pow_add, ← two_mul]
        ring
    _ ≤ p ^ D.theta * p ^ (2 * D.v) := Nat.mul_le_mul_right _ hkey
    _ = p ^ (2 * D.v + D.theta) := by rw [← pow_add, add_comm]

/-- **Part (b): `F(p) ≠ 0`** (write-up: step in proof of `prop:localized`(b), via
`lem:separation`), in both cases of `IsValid.exists_phi`. -/
theorem IsValid.evalAtP_locF_ne_zero (hD : D.IsValid) {φ₀ φ₁ : CyclicPoly R}
    (hφ : l1Norm φ₀ + l1Norm φ₁ ≤ 2 * p ^ D.v * D.M1)
    (hcase : (φ₀ = 1 ∧ φ₁ = 0) ∨
      (1000 * D.v < cabs D.t ∧ ∃ s₀ ∈ D.heads, D.IsClean s₀ ∧
        piElem R * D.coeffB s₀ ≠ 0 ∧ φ₀ = D.coeffC s₀ ∧ φ₁ = -D.coeffB s₀)) :
    evalAtP p n (locF n n₀ D.tt φ₀ φ₁) ≠ 0 := by
  have hS' := hD.loc.toSubringSetup
  have := hS'.neZero
  have hdvd := hS'.dvd
  have hR0 := hS'.R_pos
  have hp2 : 2 ≤ p := by have := hD.loc.five_le_p; omega
  obtain ⟨hθ1, hθ2, hb⟩ := hD.sizes
  obtain ⟨hM0, hM1⟩ := hD.one_le_M0_M1
  have hθ2' : 2 ≤ D.theta := two_le_locTheta p R D.M0 D.M1
  have h8 : 1 ≤ D.M0 ^ 8 := Nat.one_le_pow _ _ hM0
  have hX2 : 2 ≤ D.M0 ^ 8 * D.theta := le_trans hθ2' (Nat.le_mul_of_pos_left _ h8)
  have hθv : 4 * D.theta ≤ D.v := by omega
  have hv8 : 8 ≤ D.v := by omega
  have hn₀n : n₀ ≤ n := by
    rw [hS'.n_eq]
    exact Nat.le_mul_of_pos_right _ hR0
  -- the norm
  have hnorm : l1Norm (locF n n₀ D.tt φ₀ φ₁) < p ^ (4 * D.v - 1) := by
    have h2RM : 2 * R * D.M1 ≤ p ^ (D.theta - 2) := by
      calc 2 * R * D.M1 = 2 * R ^ 1 * 1 * D.M1 ^ 1 := by ring
        _ ≤ 32 * R ^ 4 * D.M0 ^ 8 * D.M1 ^ 8 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num)
              (Nat.pow_le_pow_right hR0 (by norm_num))) (Nat.one_le_pow _ _ hM0))
              (Nat.pow_le_pow_right hM1 (by norm_num))
        _ ≤ p ^ (D.theta - 2) := hD.theta_bound.1
    calc l1Norm (locF n n₀ D.tt φ₀ φ₁) ≤ R * (l1Norm φ₀ + l1Norm φ₁) := l1Norm_locF_le hS' _ _ _
      _ ≤ R * (2 * p ^ D.v * D.M1) := Nat.mul_le_mul_left _ hφ
      _ = p ^ D.v * (2 * R * D.M1) := by ring
      _ ≤ p ^ D.v * p ^ (D.theta - 2) := Nat.mul_le_mul_left _ h2RM
      _ = p ^ (D.v + (D.theta - 2)) := (pow_add _ _ _).symm
      _ < p ^ (4 * D.v - 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  -- exponents with the same residue
  have hsame : ∀ j ∈ supp (locF n n₀ D.tt φ₀ φ₁), ∀ j' ∈ supp (locF n n₀ D.tt φ₀ φ₁),
      j ≠ j' → residue n₀ j = residue n₀ j' → 4 * D.v ≤ cabs (j - j') := by
    intro j _ j' _ hne hr
    have h0 : residue n₀ (j - j') = 0 := by rw [residue_sub hdvd, hr, sub_self]
    exact le_trans (by omega) (le_cabs_of_residue_eq_zero hdvd (sub_ne_zero.mpr hne) h0)
  rcases hcase with ⟨rfl, rfl⟩ | ⟨ht, s₀, hs₀, -, hb₀, rfl, rfl⟩
  · have hF1 : locF n n₀ D.tt (1 : CyclicPoly R) 0 = incl n n₀ (piElem R) := by
      rw [locF, incl_one hS', incl_zero, mul_zero, add_zero, mul_one]
    refine evalAtP_ne_zero_of_separated hp2 ?_ (D := 4 * D.v) (by omega) (by omega) hnorm ?_
    · rw [hF1]
      intro h
      exact piElem_ne_zero hR0 (incl_injective hS' (h.trans incl_zero.symm))
    · intro j hj j' hj' hne
      refine hsame j hj j' hj' hne ?_
      rw [hF1] at hj hj'
      rw [residue_of_mem_supp_incl hS' _ hj, residue_of_mem_supp_incl hS' _ hj']
  · have htne : D.t ≠ 0 := by
      rintro h
      rw [h] at ht
      simp [cabs] at ht
    have hb₀' : piElem R * -D.coeffB s₀ ≠ 0 := by
      rw [mul_neg]
      exact neg_ne_zero.mpr hb₀
    obtain ⟨q, hq⟩ : (supp (piElem R * -D.coeffB s₀)).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      apply hb₀'
      apply AddMonoidAlgebra.coeff_injective
      rw [AddMonoidAlgebra.coeff_zero]
      exact Finsupp.support_eq_empty.mp h
    have hres : residue n₀ (-D.tt + ((n₀ * q.val : ℕ) : ZMod n)) ≠ 0 := by
      rw [residue_add hdvd, residue_neg hdvd, hD.loc.residue_tt, residue_natCast hdvd,
        Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
      exact neg_ne_zero.mpr htne
    have hcoeff : (locF n n₀ D.tt (D.coeffC s₀) (-D.coeffB s₀)).coeff
        (-D.tt + ((n₀ * q.val : ℕ) : ZMod n)) ≠ 0 := by
      rw [locF_eq hS', AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ClusterData.xPow_zero',
        one_mul, coeff_incl_eq_zero_of_residue_ne_zero hS' _ hres, zero_add,
        coeff_xPow_mul_incl hS']
      exact mem_supp_iff.mp hq
    refine evalAtP_ne_zero_of_separated hp2 ?_ (D := 4 * D.v) (by omega) (by omega) hnorm ?_
    · intro h
      rw [h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      exact hcoeff rfl
    · intro j hj j' hj' hne
      by_cases hr : residue n₀ j = residue n₀ j'
      · exact hsame j hj j' hj' hne hr
      have hj0 := residue_of_mem_supp_locF hS' _ _ _ hj
      have hj'0 := residue_of_mem_supp_locF hS' _ _ _ hj'
      rw [hD.loc.residue_tt] at hj0 hj'0
      have hcr := cabs_residue_le (n₀ := n₀) hdvd (j - j')
      rw [residue_sub hdvd] at hcr
      have hct : cabs (residue n₀ j - residue n₀ j') = cabs D.t := by
        rcases hj0 with h1 | h1 <;> rcases hj'0 with h2 | h2 <;> rw [h1, h2] at hr ⊢
        · exact absurd rfl hr
        · rw [zero_sub, neg_neg]
        · rw [sub_zero, cabs_neg]
        · exact absurd rfl hr
      omega

end ClusterData

/-- **The localized relation** (write-up: `prop:localized`).  Under the
standing assumptions of the chapter (`LocHyp`: `p ≥ 5` prime, `n ≥ 5` prime to `6`,
`R = rad(n)`, `n = n₀ R`, `d` satisfies (A3) and has image `1 + p^t` in `ℤ/N_{n₀}ℤ`,
`\bar{\tilde t} = t`), let `(A, B)` be a relation for `d` with `A ≠ 0`, and suppose
`R ≥ 2^50` and `n₀ ≥ 4000 V₁`.  Then there are `v` with `1 ≤ v ≤ V₁`, `φ₀, φ₁ ∈ ℛ'`,
`B₁ ∈ ℛ_n` and `𝒴 ⊆ ℤ/n₀ℤ` with at most `3 |supp A|` elements such that
`F = Π (φ₀ + X^{-\tilde t} φ₁)` satisfies:
(a) `B₁(p) = B(p) F(p)`, hence `(AF, B₁)` is a relation for `d`;
(b) `F(p) ≠ 0`;
(c) the residues modulo `n₀` of the exponents of `B₁` lie in `𝒴`, those of `AF` in
`supp₀ A ∪ (supp₀ A - t)`;
(d) `‖AF‖₁ + ‖B₁‖₁ ≤ p^{2v+θ}`.
Used in smallradical.tex (Step 3 of the proof of `prop:smallradical`). -/
theorem exists_localizedRelation {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}
    (hS : LocHyp p n n₀ R d t tt) {A B : CyclicPoly n} (hrel : IsRelation p n d A B)
    (hA : A ≠ 0) (hR : 2 ^ 50 ≤ R)
    (hn₀ : 4000 * locV1 p R (locM0 A B) (locM1 A B) ≤ n₀) :
    ∃ (v : ℕ) (φ₀ φ₁ : CyclicPoly R) (B₁ : CyclicPoly n) (Y : Finset (ZMod n₀)),
      1 ≤ v ∧ v ≤ locV1 p R (locM0 A B) (locM1 A B) ∧ Y.card ≤ 3 * numTerms A ∧
      evalAtP p n B₁ = evalAtP p n B * evalAtP p n (locF n n₀ tt φ₀ φ₁) ∧
      IsRelation p n d (A * locF n n₀ tt φ₀ φ₁) B₁ ∧
      evalAtP p n (locF n n₀ tt φ₀ φ₁) ≠ 0 ∧
      (∀ j ∈ supp B₁, residue n₀ j ∈ Y) ∧
      (∀ j ∈ supp (A * locF n n₀ tt φ₀ φ₁),
        residue n₀ j ∈ supp0 n₀ A ∪ (supp0 n₀ A).image (· - t)) ∧
      l1Norm (A * locF n n₀ tt φ₀ φ₁) + l1Norm B₁ ≤
        p ^ (2 * v + locTheta p R (locM0 A B) (locM1 A B)) := by
  have hS' := hS.toSubringSetup
  have hp : 0 < p := by have := hS.five_le_p; omega
  have hn := hS'.n_pos
  obtain ⟨v, head, hD⟩ := ClusterData.exists_isValid hS hrel hA hR hn₀
  obtain ⟨φ₀, φ₁, hvan, hφ, hcase⟩ := hD.exists_phi
  obtain ⟨-, hθ2, -⟩ := hD.sizes
  obtain ⟨hM0, -⟩ := hD.one_le_M0_M1
  have hθ2' := two_le_locTheta p R (locM0 A B) (locM1 A B)
  have h8 : 1 ≤ (locM0 A B) ^ 8 := Nat.one_le_pow _ _ hM0
  have hX2 : 2 ≤ (locM0 A B) ^ 8 * locTheta p R (locM0 A B) (locM1 A B) :=
    le_trans hθ2' (Nat.le_mul_of_pos_left _ h8)
  have hθ2'' : 4 * ((locM0 A B) ^ 8 * locTheta p R (locM0 A B) (locM1 A B)) ≤ v := hθ2
  have hB1 := hD.evalAtP_localizedB hvan
  have hrel' : d * evalAtP p n A = evalAtP p n B := hrel
  refine ⟨v, φ₀, φ₁, _, _, by omega, hD.v_le_V1, hD.card_dirtyHeads_le, hB1, ?_,
    hD.evalAtP_locF_ne_zero hφ hcase, fun j hj ↦ hD.residue_mem_dirtyHeads φ₀ φ₁ hj,
    fun j hj ↦ residue_mem_of_mem_supp_mul_locF hS A φ₀ φ₁ hj, hD.l1Norm_mul_locF_add_le hφ⟩
  show d * evalAtP p n (A * locF n n₀ tt φ₀ φ₁) = _
  rw [evalAtP_mul hp hn, hB1]
  linear_combination evalAtP p n (locF n n₀ tt φ₀ φ₁) * hrel'

end DembowskiOstrom.Localization
