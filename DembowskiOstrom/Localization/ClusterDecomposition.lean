module

public import DembowskiOstrom.Localization.Residues

@[expose] public section

/-!
# Cluster decompositions

Write-up: `localization.tex`, Section "Clusters" (`sec:clusters`): `def:clusters`,
`lem:clusters`.

A cluster decomposition of `M` is given by a *head map* `head : ℤ/n₀ℤ → ℤ/n₀ℤ`: the
clusters are the fibres `{y ∈ M : head y = s}` over the heads `s ∈ head '' M`, and the
head of such a cluster is `s` itself (`IsClusterDecomposition`).  This is equivalent to
the write-up's partition-with-heads.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-- **Cluster decomposition of scale `v`** (write-up: `def:clusters`), described by the
head map: the clusters are the sets `{y ∈ M : head y = s}`, `s ∈ head '' M`, with head
`s`; (C1) every element of the cluster with head `s` is `s + k` with `0 ≤ k ≤ v`; (C2)
`|y - y'| > 1000 v` for elements of different clusters. -/
structure IsClusterDecomposition {n₀ : ℕ} (M : Finset (ZMod n₀)) (v : ℕ)
    (head : ZMod n₀ → ZMod n₀) : Prop where
  one_le_scale : 1 ≤ v
  head_mem : ∀ y ∈ M, head y ∈ M
  head_head : ∀ y ∈ M, head (head y) = head y
  /-- (C1) -/
  exists_le_scale : ∀ y ∈ M, ∃ k : ℕ, k ≤ v ∧ y = head y + (k : ZMod n₀)
  /-- (C2) -/
  far : ∀ y ∈ M, ∀ y' ∈ M, head y ≠ head y' → 1000 * v < cabs (y - y')

/-- **Choice of the scale, for gaps indexed by a finite set** (the greedy form of the step
in the proof of `lem:clusters`: gaps `≤ 1000 v` are joined one at a time). -/
theorem exists_scale_finset {α : Type*} [DecidableEq α] (M : Finset α) (g : α → ℕ) {v' : ℕ}
    (hsum : 1001 ^ M.card * v' < v' + ∑ y ∈ M, g y) :
    ∃ (v : ℕ) (J : Finset α), J ⊆ M ∧ v' ≤ v ∧ v ≤ 1001 ^ M.card * v' ∧
      v = v' + ∑ y ∈ J, g y ∧ (∀ y ∈ M, y ∉ J → 1000 * v < g y) ∧ ∃ y ∈ M, y ∉ J := by
  have key : ∀ m : ℕ, ∀ J : Finset α, J ⊆ M → M.card - J.card = m →
      v' + ∑ y ∈ J, g y ≤ 1001 ^ J.card * v' →
      ∃ J' : Finset α, J' ⊆ M ∧ v' + ∑ y ∈ J', g y ≤ 1001 ^ J'.card * v' ∧
        ∀ y ∈ M, y ∉ J' → 1000 * (v' + ∑ z ∈ J', g z) < g y := by
    intro m
    induction m with
    | zero =>
      intro J hJM hcard hle
      refine ⟨J, hJM, hle, fun y hy hyJ ↦ ?_⟩
      have hJ : J = M := Finset.eq_of_subset_of_card_le hJM (by omega)
      exact absurd (hJ ▸ hy) hyJ
    | succ m ih =>
      intro J hJM hcard hle
      by_cases h : ∀ y ∈ M, y ∉ J → 1000 * (v' + ∑ z ∈ J, g z) < g y
      · exact ⟨J, hJM, hle, h⟩
      · simp only [not_forall, not_lt] at h
        obtain ⟨y, hyM, hyJ, hgy⟩ := h
        refine ih (insert y J) (Finset.insert_subset hyM hJM) ?_ ?_
        · rw [Finset.card_insert_of_notMem hyJ]
          omega
        · rw [Finset.sum_insert hyJ, Finset.card_insert_of_notMem hyJ, pow_succ]
          nlinarith
  obtain ⟨J, hJM, hle, hfar⟩ := key _ ∅ (Finset.empty_subset _) rfl (by simp)
  refine ⟨v' + ∑ y ∈ J, g y, J, hJM, by omega,
    hle.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
      (Finset.card_le_card hJM))), rfl, hfar, ?_⟩
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hJ : J = M := Finset.Subset.antisymm hJM hall
  rw [hJ] at hle
  omega

/-- **Choice of the scale from the gaps** (write-up: step in proof of `lem:clusters`).
Let `g_1, …, g_τ` be natural numbers (the gaps between consecutive elements of `M`) and
`v' ≥ 1` with `1001^τ v' < v' + ∑ g_i`.  Then there are `v` and a set `J` of "joined"
indices with `v' ≤ v ≤ 1001^τ v'`, `v = v' + ∑_{i ∈ J} g_i`, `g_i > 1000 v` for
`i ∉ J`, and `J` is not everything. -/
theorem exists_scale_of_gaps {τ : ℕ} (g : Fin τ → ℕ) {v' : ℕ} (_hv' : 1 ≤ v')
    (hsum : 1001 ^ τ * v' < v' + ∑ i, g i) :
    ∃ (v : ℕ) (J : Finset (Fin τ)), v' ≤ v ∧ v ≤ 1001 ^ τ * v' ∧ v = v' + ∑ i ∈ J, g i ∧
      (∀ i ∉ J, 1000 * v < g i) ∧ ∃ i, i ∉ J := by
  classical
  have hsum' : 1001 ^ (Finset.univ : Finset (Fin τ)).card * v' < v' + ∑ i, g i := by
    rwa [Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, J, -, hv1, hv2, hvJ, hfar, i, -, hi⟩ := exists_scale_finset Finset.univ g hsum'
  rw [Finset.card_univ, Fintype.card_fin] at hv2
  exact ⟨v, J, hv1, hv2, hvJ, fun i hi ↦ hfar i (Finset.mem_univ _) hi, i, hi⟩

/-! ### Auxiliary facts on `ℤ/n₀ℤ` -/

/-- The forward distance from `y` to `y'`: `⟨y' - y⟩`, and `n₀` for `y' = y`. -/
def fwdDist (y y' : ZMod n₀) : ℕ := if y' = y then n₀ else (y' - y).val

/-- `⟨a + b⟩ = ⟨a⟩ + ⟨b⟩` if `⟨a⟩ ≤ ⟨a + b⟩` (no carry). -/
theorem val_add_eq_of_le [NeZero n₀] {a b : ZMod n₀} (h : a.val ≤ (a + b).val) :
    (a + b).val = a.val + b.val := by
  rw [ZMod.val_add] at h ⊢
  have hb := ZMod.val_lt b
  have ha := ZMod.val_lt a
  by_contra hne
  have hge : n₀ ≤ a.val + b.val := by
    by_contra hlt
    exact hne (Nat.mod_eq_of_lt (not_le.mp hlt))
  rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- `|[x]| ≤ L` implies `⟨x⟩ ≤ L` or `⟨-x⟩ ≤ L`. -/
theorem val_le_or_neg_val_le_of_cabs_le [NeZero n₀] {x : ZMod n₀} {L : ℕ} (h : cabs x ≤ L) :
    x.val ≤ L ∨ (-x).val ≤ L := by
  unfold cabs at h
  rw [ZMod.valMinAbs_def_pos] at h
  have hx := ZMod.val_lt x
  split_ifs at h with h1
  · left
    omega
  · right
    rw [ZMod.neg_val]
    split_ifs with h0
    · exact Nat.zero_le _
    · omega

/-- **Existence of cluster decompositions** (write-up: `lem:clusters`).  Let
`M ⊆ ℤ/n₀ℤ` have `τ ≥ 1` elements and let `v' ≥ 1` with `1001^τ v' < n₀`.  Then there is
`v` with `v' ≤ v ≤ 1001^τ v'` such that `M` has a cluster decomposition of scale `v`. -/
theorem exists_isClusterDecomposition (M : Finset (ZMod n₀)) (hM : M.Nonempty) {v' : ℕ}
    (hv' : 1 ≤ v') (hlt : 1001 ^ M.card * v' < n₀) :
    ∃ (v : ℕ) (head : ZMod n₀ → ZMod n₀), v' ≤ v ∧ v ≤ 1001 ^ M.card * v' ∧
      IsClusterDecomposition M v head := by
  classical
  have hn₀ : 0 < n₀ := lt_of_le_of_lt (Nat.zero_le _) hlt
  have : NeZero n₀ := ⟨hn₀.ne'⟩
  -- the gaps: `gap y` is the forward distance from `y` to the next element of `M`
  choose nxt hnxtM hnxtMin using fun y : ZMod n₀ ↦ Finset.exists_min_image M (fwdDist y) hM
  set gap : ZMod n₀ → ℕ := fun y ↦ fwdDist y (nxt y) with hgap
  have gap_le : ∀ y, ∀ y' ∈ M, gap y ≤ fwdDist y y' := fun y y' hy' ↦ hnxtMin y y' hy'
  -- the previous element of `M`
  choose prev hprevM hprevMin using
    fun x : ZMod n₀ ↦ Finset.exists_min_image M (fun y ↦ (x - y).val) hM
  have hcover : ∀ x, (x - prev x).val < gap (prev x) := by
    intro x
    by_contra hge
    rw [not_lt] at hge
    simp only [hgap, fwdDist] at hge
    split_ifs at hge with h
    · exact absurd (ZMod.val_lt (x - prev x)) (not_lt.mpr hge)
    · have hsub : x - nxt (prev x) = (x - prev x) - (nxt (prev x) - prev x) := by ring
      have hpos : 0 < (nxt (prev x) - prev x).val := by
        rw [ZMod.val_pos]
        exact sub_ne_zero.mpr h
      have hlt' : (x - nxt (prev x)).val < (x - prev x).val := by
        rw [hsub, ZMod.val_sub hge]
        omega
      exact absurd (hprevMin x _ (hnxtM _)) (not_le.mpr hlt')
  -- counting through `prev`
  have hcount : ∀ X P : Finset (ZMod n₀), (∀ x ∈ X, prev x ∈ P) →
      X.card ≤ ∑ q ∈ P, gap q := by
    intro X P hXP
    rw [Finset.card_eq_sum_card_fiberwise hXP]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    calc (X.filter fun x ↦ prev x = q).card ≤ (Finset.range (gap q)).card := by
          refine Finset.card_le_card_of_injOn (fun x ↦ (x - q).val) ?_ ?_
          · intro x hx
            rw [Finset.mem_coe, Finset.mem_filter] at hx
            rw [Finset.mem_coe, Finset.mem_range, ← hx.2]
            exact hcover x
          · intro x _ x' _ hxx
            have := ZMod.val_injective n₀ hxx
            simpa using this
      _ = gap q := Finset.card_range _
  have htot : n₀ ≤ ∑ q ∈ M, gap q := by
    have := hcount Finset.univ M fun x _ ↦ hprevM x
    rwa [Finset.card_univ, ZMod.card] at this
  -- the scale and the joined elements
  obtain ⟨v, J, hJM, hv1, hv2, hvJ, hfar, e₀, he₀M, he₀J⟩ :=
    exists_scale_finset (v' := v') M gap (by omega)
  set E := M \ J with hE
  have hE0 : E.Nonempty := ⟨e₀, Finset.mem_sdiff.mpr ⟨he₀M, he₀J⟩⟩
  -- the end of the cluster of `y`: the nearest element of `E` at or after `y`
  choose tail htailE htailMin using
    fun y : ZMod n₀ ↦ Finset.exists_min_image E (fun e ↦ (e - y).val) hE0
  have tail_unique : ∀ y e, e ∈ E → (∀ e' ∈ E, (e - y).val ≤ (e' - y).val) → tail y = e := by
    intro y e he hmin
    have h1 := htailMin y e he
    have h2 := hmin _ (htailE y)
    have h3 : tail y - y = e - y := ZMod.val_injective n₀ (le_antisymm h1 h2)
    simpa using h3
  -- nearby elements of `M` have the same end
  have near : ∀ y ∈ M, ∀ y' ∈ M, (y' - y).val ≤ 1000 * v → tail y = tail y' := by
    intro y _ y' hy' hd
    have hnoE : ∀ e ∈ E, (y' - y).val ≤ (e - y).val := by
      intro e he
      by_contra hlt
      rw [not_le] at hlt
      have heM := (Finset.mem_sdiff.mp he).1
      have heJ := (Finset.mem_sdiff.mp he).2
      have hne : y' ≠ e := by
        rintro rfl
        exact lt_irrefl _ hlt
      have hsplit : (y' - y).val = (e - y).val + (y' - e).val := by
        have := val_add_eq_of_le (a := e - y) (b := y' - e) (by
          rw [show e - y + (y' - e) = y' - y by ring]
          exact hlt.le)
        rwa [show e - y + (y' - e) = y' - y by ring] at this
      have hg := gap_le e y' hy'
      simp only [fwdDist, hne, ↓reduceIte] at hg
      have := hfar e heM heJ
      omega
    have hsh : ∀ e ∈ E, (e - y).val = (y' - y).val + (e - y').val := by
      intro e he
      have := val_add_eq_of_le (a := y' - y) (b := e - y') (by
        rw [show y' - y + (e - y') = e - y by ring]
        exact hnoE e he)
      rwa [show y' - y + (e - y') = e - y by ring] at this
    symm
    refine tail_unique y' (tail y) (htailE y) fun e' he' ↦ ?_
    have h1 := hsh _ (htailE y)
    have h2 := hsh _ he'
    have h3 := htailMin y e' he'
    omega
  -- the head of a cluster: its element farthest from the end
  have hH : ∀ e : ZMod n₀, ∃ h : ZMod n₀, (M.filter fun z ↦ tail z = e).Nonempty →
      h ∈ M.filter (fun z ↦ tail z = e) ∧
        ∀ z ∈ M.filter (fun z ↦ tail z = e), (e - z).val ≤ (e - h).val := by
    intro e
    by_cases hne : (M.filter fun z ↦ tail z = e).Nonempty
    · obtain ⟨h, hh, hmax⟩ := Finset.exists_max_image _ (fun z ↦ (e - z).val) hne
      exact ⟨h, fun _ ↦ ⟨hh, hmax⟩⟩
    · exact ⟨e, fun h ↦ absurd h hne⟩
  choose H hHspec using hH
  have hHy : ∀ y ∈ M, H (tail y) ∈ M ∧ tail (H (tail y)) = tail y ∧
      ∀ z ∈ M, tail z = tail y → (tail y - z).val ≤ (tail y - H (tail y)).val := by
    intro y hy
    have hne : (M.filter fun z ↦ tail z = tail y).Nonempty :=
      ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    obtain ⟨hmem, hmax⟩ := hHspec (tail y) hne
    rw [Finset.mem_filter] at hmem
    exact ⟨hmem.1, hmem.2, fun z hz hzt ↦ hmax z (Finset.mem_filter.mpr ⟨hz, hzt⟩)⟩
  refine ⟨v, fun y ↦ H (tail y), hv1, hv2, ?_⟩
  refine
    { one_le_scale := le_trans hv' hv1
      head_mem := fun y hy ↦ (hHy y hy).1
      head_head := fun y hy ↦ by
        show H (tail (H (tail y))) = H (tail y)
        rw [(hHy y hy).2.1]
      exists_le_scale := fun y hy ↦ ?_
      far := fun y hy y' hy' hne ↦ ?_ }
  · -- (C1)
    obtain ⟨hhM, hht, hmax⟩ := hHy y hy
    set e := tail y with he
    set h := H e with hh
    have hey : (e - y).val ≤ (e - h).val := hmax y hy rfl
    have hsplit : (e - h).val = (e - y).val + (y - h).val := by
      have := val_add_eq_of_le (a := e - y) (b := y - h) (by
        rw [show e - y + (y - h) = e - h by ring]
        exact hey)
      rwa [show e - y + (y - h) = e - h by ring] at this
    -- `⟨e - h⟩ ≤ ∑_{J} gap`
    have hc : (e - h).val ≤ ∑ q ∈ J, gap q := by
      set c := (e - h).val with hcdef
      have hcn : c < n₀ := ZMod.val_lt _
      have hX : ((Finset.range c).image fun l : ℕ ↦ h + (l : ZMod n₀)).card = c := by
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro l hl l' hl' hll
        rw [Finset.mem_coe, Finset.mem_range] at hl hl'
        have := congrArg ZMod.val (add_left_cancel hll)
        rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this
      rw [← hX]
      refine hcount _ _ fun x hx ↦ ?_
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      rw [Finset.mem_range] at hl
      set q := prev (h + (l : ZMod n₀)) with hq
      have hqM := hprevM (h + (l : ZMod n₀))
      have hxh : (h + (l : ZMod n₀) - h).val = l := by
        rw [add_sub_cancel_left, ZMod.val_cast_of_lt (by omega)]
      have hqx : (h + (l : ZMod n₀) - q).val ≤ l := by
        have := hprevMin (h + (l : ZMod n₀)) h hhM
        rwa [hxh] at this
      have hqh : (q - h).val ≤ l := by
        have := val_add_eq_of_le (a := h + (l : ZMod n₀) - q) (b := q - h) (by
          rw [show h + (l : ZMod n₀) - q + (q - h) = h + (l : ZMod n₀) - h by ring, hxh]
          exact hqx)
        rw [show h + (l : ZMod n₀) - q + (q - h) = h + (l : ZMod n₀) - h by ring, hxh] at this
        omega
      by_contra hqJ
      have hqE : q ∈ E := Finset.mem_sdiff.mpr ⟨hqM, hqJ⟩
      have := htailMin h q hqE
      rw [hht] at this
      omega
    refine ⟨(y - h).val, by omega, ?_⟩
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  · -- (C2)
    have htne : tail y ≠ tail y' := fun ht ↦ hne (by simp only [ht])
    by_contra hle
    rw [not_lt] at hle
    rcases val_le_or_neg_val_le_of_cabs_le hle with h1 | h1
    · exact htne (near y' hy' y hy h1).symm
    · rw [neg_sub] at h1
      exact htne (near y hy y' hy' h1)

end DembowskiOstrom.Localization
