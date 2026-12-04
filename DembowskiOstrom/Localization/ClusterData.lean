module

public import DembowskiOstrom.Localization.ClusterDecomposition
public import DembowskiOstrom.Localization.Subring

@[expose] public section

/-!
# The data of `sec:clusters`

Write-up: `localization.tex`, Section "Clusters" (`sec:clusters`): the standing data
(`eq:localparameters`, `eq:hypn0`, `eq:thetabound`), `def:marks`, `eq:scale`,
`def:clean`, `eq:clustersum`, `eq:clustervalues`.

* The parameters of `eq:localparameters` are `locM0`, `locM1`, `locTheta`, `locV0`,
  `locV1` (functions of the numbers `p, R, M₀, M₁`, so that smallradical.tex can bound
  them directly); `locTheta`, `locV0`, `locV1` and `le_pow_locTheta_sub_two`
  (`eq:thetabound`) are also used there.
* All data fixed in `sec:clusters` (`d`, `t`, `\tilde t`, the relation `(A, B)`, the scale
  `v` and the cluster decomposition) are bundled in `ClusterData p n n₀ R`; the
  hypotheses are `ClusterData.IsValid`.
* The fixed lifts `\tilde s_𝔠` of the heads are the canonical lifts `liftRes n s` (the
  write-up allows any lift; nothing depends on the choice).
* For a head `s`: `B_𝔠 = D.partB s`, `B'_𝔠 = D.partB' s`, `X^{-\tilde s} B_𝔠 = D.tildeB s`,
  `X^{-\tilde s} B'_𝔠 = D.tildeC s`, `b_𝔠 = D.coeffB s`, `c_𝔠 = D.coeffC s`.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-! ### The parameters (`eq:localparameters`, `eq:thetabound`) -/

/-- `M₀ = |supp A| + |supp B|` (write-up: `eq:localparameters`). -/
noncomputable def locM0 {n : ℕ} (A B : CyclicPoly n) : ℕ :=
  numTerms A + numTerms B

/-- `M₁ = ‖A‖₁ + ‖B‖₁` (write-up: `eq:localparameters`). -/
noncomputable def locM1 {n : ℕ} (A B : CyclicPoly n) : ℕ :=
  l1Norm A + l1Norm B

/-- `θ = 2 + ⌈log_p(32 R⁴ M₀⁸ M₁⁸)⌉` (write-up: `eq:localparameters`). -/
def locTheta (p R M₀ M₁ : ℕ) : ℕ :=
  2 + Nat.clog p (32 * R ^ 4 * M₀ ^ 8 * M₁ ^ 8)

/-- `v₀ = 4 M₀⁸ θ` (write-up: `eq:localparameters`). -/
def locV0 (p R M₀ M₁ : ℕ) : ℕ :=
  4 * M₀ ^ 8 * locTheta p R M₀ M₁

/-- `V₁ = 1001^{3M₀+2} v₀` (write-up: `eq:localparameters`). -/
def locV1 (p R M₀ M₁ : ℕ) : ℕ :=
  1001 ^ (3 * M₀ + 2) * locV0 p R M₀ M₁

/-- `θ ≥ 2`. -/
theorem two_le_locTheta (p R M₀ M₁ : ℕ) : 2 ≤ locTheta p R M₀ M₁ := by
  unfold locTheta
  omega

/-- **The defining property of `θ`** (write-up: `eq:thetabound`):
`32 R⁴ M₀⁸ M₁⁸ ≤ p^{θ-2}`.  Used in smallradical.tex (Step 8). -/
theorem le_pow_locTheta_sub_two (hp : 2 ≤ p) (R M₀ M₁ : ℕ) :
    32 * R ^ 4 * M₀ ^ 8 * M₁ ^ 8 ≤ p ^ (locTheta p R M₀ M₁ - 2) := by
  simp only [locTheta, Nat.add_sub_cancel_left]
  exact Nat.le_pow_clog (by omega) _

/-! ### The data fixed in `sec:clusters` -/

/-- **The data of `sec:clusters`**: `d`, `t`, `\tilde t` (`tt`), the relation `(A, B)`,
the scale `v` and the head map of the fixed cluster decomposition of the marks.  The
hypotheses on these data are `ClusterData.IsValid`. -/
structure ClusterData (p n n₀ R : ℕ) where
  d : ZMod (p ^ n - 1)
  t : ZMod n₀
  tt : ZMod n
  A : CyclicPoly n
  B : CyclicPoly n
  v : ℕ
  head : ZMod n₀ → ZMod n₀

namespace ClusterData

variable (D : ClusterData p n n₀ R)

/-- `B' = X^{-\tilde t} B` (write-up: `sec:clusters`). -/
noncomputable def B' : CyclicPoly n := xPow (-D.tt) * D.B

/-- `M₀` for `(A, B)`. -/
noncomputable def M0 : ℕ := locM0 D.A D.B

/-- `M₁` for `(A, B)`. -/
noncomputable def M1 : ℕ := locM1 D.A D.B

/-- `θ` for `(A, B)`. -/
noncomputable def theta : ℕ := locTheta p R D.M0 D.M1

/-- `v₀` for `(A, B)`. -/
noncomputable def v0 : ℕ := locV0 p R D.M0 D.M1

/-- `V₁` for `(A, B)`. -/
noncomputable def V1 : ℕ := locV1 p R D.M0 D.M1

/-- The tags `supp₀ A ∪ (supp₀ A + t) ∪ (supp₀ A - t)` (write-up: `def:marks`). -/
noncomputable def tags : Finset (ZMod n₀) :=
  supp0 n₀ D.A ∪ (supp0 n₀ D.A).image (· + D.t) ∪ (supp0 n₀ D.A).image (· - D.t)

/-- The marks `supp₀ B ∪ supp₀ B' ∪ tags ∪ {0, t}` (write-up: `def:marks`). -/
noncomputable def marks : Finset (ZMod n₀) :=
  supp0 n₀ D.B ∪ supp0 n₀ D.B' ∪ D.tags ∪ {0, D.t}

/-- The cluster with head `s`: the marks `y` with `head y = s` (write-up: `def:clusters`). -/
noncomputable def cluster (s : ZMod n₀) : Finset (ZMod n₀) :=
  D.marks.filter fun y => D.head y = s

/-- The set of heads of the clusters. -/
noncomputable def heads : Finset (ZMod n₀) :=
  D.marks.image D.head

/-- The cluster with head `s` is clean: it contains no tag (write-up: `def:clean`). -/
def IsClean (s : ZMod n₀) : Prop :=
  Disjoint (D.cluster s) D.tags

/-- `B_𝔠`: the sum of the terms `B_j X^j` with `j̄ ∈ 𝔠` (write-up: `def:clean`). -/
noncomputable def partB (s : ZMod n₀) : CyclicPoly n :=
  restrictRes n₀ (D.cluster s) D.B

/-- `B'_𝔠` (write-up: `def:clean`). -/
noncomputable def partB' (s : ZMod n₀) : CyclicPoly n :=
  restrictRes n₀ (D.cluster s) D.B'

/-- `X^{-\tilde s_𝔠} B_𝔠` (write-up: `def:clean`; `\tilde b` in the proof of
`prop:clean`). -/
noncomputable def tildeB (s : ZMod n₀) : CyclicPoly n :=
  xPow (-liftRes n s) * D.partB s

/-- `X^{-\tilde s_𝔠} B'_𝔠` (write-up: `def:clean`; `\tilde c` in the proof of
`prop:clean`). -/
noncomputable def tildeC (s : ZMod n₀) : CyclicPoly n :=
  xPow (-liftRes n s) * D.partB' s

/-- The cluster coefficient `b_𝔠 = (X^{-\tilde s_𝔠} B_𝔠)° ∈ ℛ'` (write-up: `def:clean`). -/
noncomputable def coeffB (s : ZMod n₀) : CyclicPoly R :=
  collected n₀ R p (D.tildeB s)

/-- The cluster coefficient `c_𝔠 = (X^{-\tilde s_𝔠} B'_𝔠)° ∈ ℛ'` (write-up: `def:clean`). -/
noncomputable def coeffC (s : ZMod n₀) : CyclicPoly R :=
  collected n₀ R p (D.tildeC s)

/-- **The hypotheses of `sec:clusters`**: the standing assumptions; `(A, B)` is a relation
for `d` with `A ≠ 0`; `eq:hypn0` (`R ≥ 2^50`, `n₀ ≥ 4000 V₁`); and `v`, `head` are a
scale and a cluster decomposition of the marks as fixed after `def:marks`
(`v₀ ≤ v ≤ 1001^{|𝓜|} v₀`). -/
structure IsValid : Prop where
  loc : LocHyp p n n₀ R D.d D.t D.tt
  rel : IsRelation p n D.d D.A D.B
  A_ne_zero : D.A ≠ 0
  /-- `eq:hypn0`, first part. -/
  R_ge : 2 ^ 50 ≤ R
  /-- `eq:hypn0`, second part. -/
  n₀_ge : 4000 * D.V1 ≤ n₀
  decomp : IsClusterDecomposition D.marks D.v D.head
  v0_le : D.v0 ≤ D.v
  le_pow : D.v ≤ 1001 ^ D.marks.card * D.v0

variable {D}

/-- A nonzero element has at least one term. -/
theorem one_le_numTerms_of_ne_zero {E : CyclicPoly n} (hE : E ≠ 0) : 1 ≤ numTerms E := by
  rw [numTerms_eq_card_supp, Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
  intro h
  apply hE
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_zero]
  exact Finsupp.support_eq_empty.mp h

/-- `M₀ ≥ 1` and `M₁ ≥ 1`, because `A ≠ 0`. -/
theorem IsValid.one_le_M0_M1 (hD : D.IsValid) : 1 ≤ D.M0 ∧ 1 ≤ D.M1 := by
  have h1 := one_le_numTerms_of_ne_zero hD.A_ne_zero
  have h2 := numTerms_le_l1Norm D.A
  unfold M0 M1 locM0 locM1
  omega

/-- There are at most `3 |supp A|` tags (write-up: proof of `prop:localized`). -/
theorem card_tags_le : D.tags.card ≤ 3 * numTerms D.A := by
  unfold tags
  have h1 := Finset.card_union_le (supp0 n₀ D.A ∪ (supp0 n₀ D.A).image (· + D.t))
    ((supp0 n₀ D.A).image (· - D.t))
  have h2 := Finset.card_union_le (supp0 n₀ D.A) ((supp0 n₀ D.A).image (· + D.t))
  have h3 : (supp0 n₀ D.A).card ≤ numTerms D.A := by
    rw [numTerms_eq_card_supp]
    exact Finset.card_image_le
  have h4 := Finset.card_image_le (s := supp0 n₀ D.A) (f := (· + D.t))
  have h5 := Finset.card_image_le (s := supp0 n₀ D.A) (f := (· - D.t))
  omega

/-- `supp₀ B' = supp₀ B - t`, under the standing assumptions. -/
theorem supp0_B'_of (hloc : LocHyp p n n₀ R D.d D.t D.tt) :
    supp0 n₀ D.B' = (supp0 n₀ D.B).image (· - D.t) := by
  have := hloc.toSubringSetup.neZero
  rw [B', supp0_xPow_mul hloc.toSubringSetup.dvd, residue_neg hloc.toSubringSetup.dvd,
    hloc.residue_tt]
  simp only [sub_eq_add_neg]

/-- At most `3M₀ + 2` marks, under the standing assumptions. -/
theorem card_marks_le_of (hloc : LocHyp p n n₀ R D.d D.t D.tt) :
    D.marks.card ≤ 3 * D.M0 + 2 := by
  unfold marks
  have h1 := Finset.card_union_le (supp0 n₀ D.B ∪ supp0 n₀ D.B' ∪ D.tags) {0, D.t}
  have h2 := Finset.card_union_le (supp0 n₀ D.B ∪ supp0 n₀ D.B') D.tags
  have h3 := Finset.card_union_le (supp0 n₀ D.B) (supp0 n₀ D.B')
  have h4 : (supp0 n₀ D.B).card ≤ numTerms D.B := by
    rw [numTerms_eq_card_supp]
    exact Finset.card_image_le
  have h5 : (supp0 n₀ D.B').card ≤ numTerms D.B := by
    rw [supp0_B'_of hloc]
    exact Finset.card_image_le.trans h4
  have h6 := card_tags_le (D := D)
  have h7 : ({0, D.t} : Finset (ZMod n₀)).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  unfold M0 locM0
  omega

/-- `supp₀ B' = supp₀ B - t` (write-up: after `def:marks`). -/
theorem IsValid.supp0_B' (hD : D.IsValid) : supp0 n₀ D.B' = (supp0 n₀ D.B).image (· - D.t) :=
  supp0_B'_of hD.loc

/-- There are at most `3M₀ + 2` marks (write-up: after `def:marks`). -/
theorem IsValid.card_marks_le (hD : D.IsValid) : D.marks.card ≤ 3 * D.M0 + 2 :=
  card_marks_le_of hD.loc

/-- The coefficients of `restrictRes`. -/
theorem coeff_restrictRes (K : Finset (ZMod n₀)) (E : CyclicPoly n) (j : ZMod n) :
    (restrictRes n₀ K E).coeff j = if residue n₀ j ∈ K then E.coeff j else 0 := by
  unfold restrictRes
  rw [AddMonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

/-- The exponents of `restrictRes`. -/
theorem mem_supp_restrictRes {K : Finset (ZMod n₀)} {E : CyclicPoly n} {j : ZMod n}
    (hj : j ∈ supp (restrictRes n₀ K E)) : residue n₀ j ∈ K ∧ j ∈ supp E := by
  rw [mem_supp_iff, coeff_restrictRes] at hj
  split_ifs at hj with h
  · exact ⟨h, mem_supp_iff.mpr hj⟩
  · exact absurd rfl hj

/-- The cluster parts of an element whose exponents have residues among the marks add up
to the element. -/
theorem sum_restrictRes_cluster (E : CyclicPoly n) (hE : supp0 n₀ E ⊆ D.marks) :
    ∑ s ∈ D.heads, restrictRes n₀ (D.cluster s) E = E := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun j ↦ ?_)
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_restrictRes, cluster, Finset.mem_filter]
  by_cases hr : residue n₀ j ∈ D.marks
  · simp only [hr, true_and]
    have hh : D.head (residue n₀ j) ∈ D.heads := Finset.mem_image_of_mem _ hr
    rw [Finset.sum_ite_eq, ite_eq_left hh]
  · simp only [hr, false_and, ↓reduceIte, Finset.sum_const_zero]
    by_contra hne
    exact hr (hE (Finset.mem_image_of_mem _ (mem_supp_iff.mpr (Ne.symm hne))))

/-- The norms of the cluster parts add up to the norm. -/
theorem sum_l1Norm_restrictRes_cluster (E : CyclicPoly n) (hE : supp0 n₀ E ⊆ D.marks) :
    ∑ s ∈ D.heads, l1Norm (restrictRes n₀ (D.cluster s) E) = l1Norm E := by
  have h1 : ∀ s, l1Norm (restrictRes n₀ (D.cluster s) E) =
      ∑ j ∈ supp E, if residue n₀ j ∈ D.cluster s then (E.coeff j).natAbs else 0 := by
    intro s
    rw [l1Norm_eq_sum_of_subset _ (s := supp E) fun j hj ↦ (mem_supp_restrictRes hj).2]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [coeff_restrictRes]
    split_ifs <;> simp
  simp_rw [h1]
  rw [Finset.sum_comm, l1Norm, Finsupp.sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hr : residue n₀ j ∈ D.marks := hE (Finset.mem_image_of_mem _ hj)
  simp only [cluster, Finset.mem_filter, hr, true_and]
  have hh : D.head (residue n₀ j) ∈ D.heads := Finset.mem_image_of_mem _ hr
  rw [Finset.sum_ite_eq, ite_eq_left hh]

/-- `X^{-\tilde s} E_𝔠` has width at most `v`, for every `E` (by (C1)). -/
theorem IsValid.hasWidthLE_xPow_mul_restrictRes (hD : D.IsValid) (s : ZMod n₀)
    (E : CyclicPoly n) (hvn : D.v < n₀) :
    HasWidthLE n₀ D.v (xPow (-liftRes n s) * restrictRes n₀ (D.cluster s) E) := by
  have hS' := hD.loc.toSubringSetup
  have := hS'.neZero
  intro j hj
  rw [supp_xPow_mul, Finset.mem_image] at hj
  obtain ⟨j', hj', rfl⟩ := hj
  obtain ⟨hres, -⟩ := mem_supp_restrictRes hj'
  rw [cluster, Finset.mem_filter] at hres
  obtain ⟨k, hk, hkeq⟩ := hD.decomp.exists_le_scale _ hres.1
  rw [hres.2] at hkeq
  rw [residue_add hS'.dvd, residue_neg hS'.dvd, residue_liftRes hS'.dvd, hkeq,
    neg_add_cancel_left, ZMod.val_cast_of_lt (by omega)]
  exact hk

/-- **Existence of the fixed scale and cluster decomposition** (write-up: after
`def:marks`, via `lem:clusters`): under the standing assumptions, for a relation `(A, B)`
for `d` with `A ≠ 0` and under `eq:hypn0`, there are `v` and a head map such that the
resulting `ClusterData` is valid. -/
theorem exists_isValid {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}
    (hS : LocHyp p n n₀ R d t tt) {A B : CyclicPoly n} (hrel : IsRelation p n d A B)
    (hA : A ≠ 0) (hR : 2 ^ 50 ≤ R) (hn₀ : 4000 * locV1 p R (locM0 A B) (locM1 A B) ≤ n₀) :
    ∃ (v : ℕ) (head : ZMod n₀ → ZMod n₀),
      (⟨d, t, tt, A, B, v, head⟩ : ClusterData p n n₀ R).IsValid := by
  set D₀ : ClusterData p n n₀ R := ⟨d, t, tt, A, B, 0, id⟩ with hD₀
  have hM0 : 1 ≤ D₀.M0 := by
    have := one_le_numTerms_of_ne_zero hA
    show 1 ≤ numTerms A + numTerms B
    omega
  have hmarks : D₀.marks.Nonempty := ⟨0, by simp [marks]⟩
  have hv0 : 1 ≤ D₀.v0 := by
    have h1 := two_le_locTheta p R D₀.M0 D₀.M1
    have h2 : 1 ≤ D₀.M0 ^ 8 := Nat.one_le_pow _ _ hM0
    show 1 ≤ 4 * D₀.M0 ^ 8 * locTheta p R D₀.M0 D₀.M1
    nlinarith
  have hcard := card_marks_le_of (D := D₀) hS
  have hV : D₀.v0 ≤ D₀.V1 := by
    show D₀.v0 ≤ 1001 ^ (3 * D₀.M0 + 2) * D₀.v0
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hlt : 1001 ^ D₀.marks.card * D₀.v0 < n₀ := by
    have h1 : 1001 ^ D₀.marks.card * D₀.v0 ≤ D₀.V1 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcard)
    have h2 : 4000 * D₀.V1 ≤ n₀ := hn₀
    omega
  obtain ⟨v, head, hv1, hv2, hdec⟩ := exists_isClusterDecomposition D₀.marks hmarks hv0 hlt
  exact ⟨v, head,
    { loc := hS
      rel := hrel
      A_ne_zero := hA
      R_ge := hR
      n₀_ge := hn₀
      decomp := hdec
      v0_le := hv1
      le_pow := hv2 }⟩

/-- **The scale, bounds** (write-up: `eq:scale`, first part): `v₀ ≤ v ≤ V₁`. -/
theorem IsValid.v_le_V1 (hD : D.IsValid) : D.v ≤ D.V1 :=
  calc D.v ≤ 1001 ^ D.marks.card * D.v0 := hD.le_pow
    _ ≤ 1001 ^ (3 * D.M0 + 2) * D.v0 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hD.card_marks_le)
    _ = D.V1 := rfl

/-- `v < n₀` (write-up: after `eq:clustersum`, from `eq:hypn0`). -/
theorem IsValid.v_lt_n₀ (hD : D.IsValid) : D.v < n₀ := by
  have h1 := hD.v_le_V1
  have h2 := hD.n₀_ge
  have h3 := hD.loc.toSubringSetup.n₀_pos
  omega

/-- **The scale and `t`** (write-up: `eq:scale`, second part): `|t| ≤ v` or
`|t| > 1000 v`. -/
theorem IsValid.cabs_t_le_or_gt (hD : D.IsValid) : cabs D.t ≤ D.v ∨ 1000 * D.v < cabs D.t := by
  have h0 : (0 : ZMod n₀) ∈ D.marks := by simp [marks]
  have ht : D.t ∈ D.marks := by simp [marks]
  by_cases hh : D.head D.t = D.head 0
  · left
    obtain ⟨k₁, hk₁, e₁⟩ := hD.decomp.exists_le_scale 0 h0
    obtain ⟨k₂, hk₂, e₂⟩ := hD.decomp.exists_le_scale D.t ht
    rw [hh] at e₂
    have : D.t = (((k₂ : ℤ) - k₁ : ℤ) : ZMod n₀) := by
      push_cast
      linear_combination e₂ - e₁
    rw [this]
    exact (cabs_intCast_le _).trans (by omega)
  · right
    have := hD.decomp.far D.t ht 0 h0 hh
    rwa [sub_zero] at this

/-- **`B` is the sum of its cluster parts** (write-up: `eq:clustersum`). -/
theorem IsValid.sum_partB (_hD : D.IsValid) : ∑ s ∈ D.heads, D.partB s = D.B :=
  sum_restrictRes_cluster D.B fun _ hy ↦ by simp [marks, hy]

/-- **`B'` is the sum of its cluster parts** (write-up: `eq:clustersum`). -/
theorem IsValid.sum_partB' (_hD : D.IsValid) : ∑ s ∈ D.heads, D.partB' s = D.B' :=
  sum_restrictRes_cluster D.B' fun _ hy ↦ by simp [marks, hy]

/-- The norms of the cluster parts of `B` add up to `‖B‖₁` (write-up: used in the proof of
`prop:localized`(d)). -/
theorem IsValid.sum_l1Norm_partB (_hD : D.IsValid) :
    ∑ s ∈ D.heads, l1Norm (D.partB s) = l1Norm D.B :=
  sum_l1Norm_restrictRes_cluster D.B fun _ hy ↦ by simp [marks, hy]

/-- The norms of the cluster parts of `B'` add up to `‖B‖₁` (write-up: used in the proof of
`prop:localized`(d)). -/
theorem IsValid.sum_l1Norm_partB' (_hD : D.IsValid) :
    ∑ s ∈ D.heads, l1Norm (D.partB' s) = l1Norm D.B := by
  rw [show ∑ s ∈ D.heads, l1Norm (D.partB' s) = l1Norm D.B' from
    sum_l1Norm_restrictRes_cluster D.B' fun _ hy ↦ by simp [marks, hy], B', l1Norm_xPow_mul]

/-- `X^{-\tilde s_𝔠} B_𝔠` has width at most `v` (write-up: after `eq:clustersum`, by (C1)). -/
theorem IsValid.hasWidthLE_tildeB (hD : D.IsValid) {s : ZMod n₀} (_hs : s ∈ D.heads) :
    HasWidthLE n₀ D.v (D.tildeB s) :=
  hD.hasWidthLE_xPow_mul_restrictRes s D.B hD.v_lt_n₀

/-- `X^{-\tilde s_𝔠} B'_𝔠` has width at most `v` (write-up: after `eq:clustersum`). -/
theorem IsValid.hasWidthLE_tildeC (hD : D.IsValid) {s : ZMod n₀} (_hs : s ∈ D.heads) :
    HasWidthLE n₀ D.v (D.tildeC s) :=
  hD.hasWidthLE_xPow_mul_restrictRes s D.B' hD.v_lt_n₀

/-- **Values of the cluster parts** (write-up: `eq:clustervalues`):
`B_𝔠(p) = p^{\tilde s_𝔠} b_𝔠(p)`. -/
theorem IsValid.evalAtP_partB (hD : D.IsValid) (s : ZMod n₀) :
    evalAtP p n (D.partB s) =
      (p : ZMod (p ^ n - 1)) ^ (liftRes n s).val * evalAtP p n (incl n n₀ (D.coeffB s)) := by
  have hS' := hD.loc.toSubringSetup
  have hp : 2 ≤ p := by have := hD.loc.five_le_p; omega
  rw [coeffB, evalAtP_incl_collected hS' hp, tildeB, evalAtP_mul (by omega) hS'.n_pos,
    evalAtP_xPow, ← mul_assoc, ← p_pow_val_add (by omega) hS'.n_pos, add_neg_cancel,
    ZMod.val_zero, pow_zero, one_mul]

/-- **Values of the cluster parts** (write-up: `eq:clustervalues`):
`B'_𝔠(p) = p^{\tilde s_𝔠} c_𝔠(p)`. -/
theorem IsValid.evalAtP_partB' (hD : D.IsValid) (s : ZMod n₀) :
    evalAtP p n (D.partB' s) =
      (p : ZMod (p ^ n - 1)) ^ (liftRes n s).val * evalAtP p n (incl n n₀ (D.coeffC s)) := by
  have hS' := hD.loc.toSubringSetup
  have hp : 2 ≤ p := by have := hD.loc.five_le_p; omega
  rw [coeffC, evalAtP_incl_collected hS' hp, tildeC, evalAtP_mul (by omega) hS'.n_pos,
    evalAtP_xPow, ← mul_assoc, ← p_pow_val_add (by omega) hS'.n_pos, add_neg_cancel,
    ZMod.val_zero, pow_zero, one_mul]

/-- **Norms of the cluster coefficients** (write-up: `eq:clustervalues`):
`‖b_𝔠‖₁ ≤ p^v ‖B_𝔠‖₁`. -/
theorem IsValid.l1Norm_coeffB_le (hD : D.IsValid) {s : ZMod n₀} (hs : s ∈ D.heads) :
    l1Norm (D.coeffB s) ≤ p ^ D.v * l1Norm (D.partB s) := by
  have hS' := hD.loc.toSubringSetup
  have hp : 0 < p := by have := hD.loc.five_le_p; omega
  refine (l1Norm_collected_le hS' hp (hD.hasWidthLE_tildeB hs)).trans ?_
  rw [tildeB, l1Norm_xPow_mul]

/-- **Norms of the cluster coefficients** (write-up: `eq:clustervalues`):
`‖c_𝔠‖₁ ≤ p^v ‖B'_𝔠‖₁`. -/
theorem IsValid.l1Norm_coeffC_le (hD : D.IsValid) {s : ZMod n₀} (hs : s ∈ D.heads) :
    l1Norm (D.coeffC s) ≤ p ^ D.v * l1Norm (D.partB' s) := by
  have hS' := hD.loc.toSubringSetup
  have hp : 0 < p := by have := hD.loc.five_le_p; omega
  refine (l1Norm_collected_le hS' hp (hD.hasWidthLE_tildeC hs)).trans ?_
  rw [tildeC, l1Norm_xPow_mul]

end ClusterData

end DembowskiOstrom.Localization
