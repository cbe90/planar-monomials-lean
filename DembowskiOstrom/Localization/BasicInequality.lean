module

public import DembowskiOstrom.Localization.BasicSides

@[expose] public section

/-!
# The basic inequality

Write-up: `localization.tex`, Section "The basic inequality" (`sec:basic`):
`prop:basic` (with `eq:twoexpansions`).

* The hypotheses of `prop:basic`, including (B1)–(B5), are bundled in `BasicHyp`.
* Step 1 is `exists_modifiedFamily`, Step 2 is `periodicElt_add_evalAtP` /
  `neg_mul_periodicElt_add_evalAtP`; Steps 3 and 4 are `digitSum_inputSide`,
  `digitSum_outputSide` (`BasicSides`); Step 5 is the proof of `basic_inequality`.
-/

namespace DembowskiOstrom.Localization

open CyclicPoly

variable {p n n₀ R : ℕ}

/-- **The hypotheses of `prop:basic`** (write-up: `prop:basic`): `a` is a family of
nonnegative integers with `a_s + a_{s-t} ≤ p - 1`; `(ξ, η)` with
`η = η' + ∑_ν X^{j_ν} G_ν` is a relation for `d`; `1 ≤ λ_ν ≤ b_ν`; `θ ≥ 1`; and
(B1)–(B5) hold, where `𝒮 = supp₀ ξ`, `𝒮' = supp₀ η'`, `m = |𝒮| + |𝒮'|`,
`I = ⋃_{s∈𝒮} [s, s+θ)`, `I' = ⋃_{s∈𝒮'} [s, s+θ)`.  Coefficients are compared through
`Int.natAbs`; (B3) is required for all coefficients, including the zero ones, as in the
write-up. -/
structure BasicHyp (p n n₀ R : ℕ) [NeZero n₀] (d : ZMod (p ^ n - 1)) (t : ZMod n₀)
    (a : ZMod n₀ → ℤ) (ξ η' : CyclicPoly n) {r : ℕ} (j : Fin r → ZMod n)
    (G : Fin r → CyclicPoly R) (b lam : Fin r → ℕ) (θ : ℕ) : Prop where
  a_nonneg : ∀ s, 0 ≤ a s
  a_add_le : ∀ s, a s + a (s - t) ≤ (p : ℤ) - 1
  rel : IsRelation p n d ξ (rowSum n n₀ η' j G)
  one_le_lam : ∀ ν, 1 ≤ lam ν
  lam_le_b : ∀ ν, lam ν ≤ b ν
  one_le_theta : 1 ≤ θ
  /-- (B1), first part. -/
  disjoint_E : ∀ ν ν', ν ≠ ν' → Disjoint (basicInterval n₀ j b ν) (basicInterval n₀ j b ν')
  /-- (B1), second part. -/
  a_eq_zero : ∀ s ∈ basicUnion n₀ j b ∪ (basicUnion n₀ j b).image (· - t), a s = 0
  /-- (B2), first part. -/
  disjoint_I : Disjoint (thicken (supp0 n₀ ξ) θ)
    (basicUnion n₀ j b ∪ (basicUnion n₀ j b).image (· - t))
  /-- (B2), second part. -/
  disjoint_I' : Disjoint (thicken (supp0 n₀ η') θ) (basicUnion n₀ j b)
  /-- (B3) for `ξ`. -/
  coeff_ξ : ∀ i, ((supp0 n₀ ξ).card + (supp0 n₀ η').card) * (ξ.coeff i).natAbs < p ^ (θ - 1)
  /-- (B3) for `η'`. -/
  coeff_η' : ∀ i,
    ((supp0 n₀ ξ).card + (supp0 n₀ η').card) * (η'.coeff i).natAbs < p ^ (θ - 1)
  /-- (B4). -/
  coeff_G : ∀ ν q, ((G ν).coeff q).natAbs ≤ p ^ (lam ν - 1)
  /-- (B5). -/
  sum_a : 3 * ((p : ℤ) - 1) *
      (((thicken (supp0 n₀ ξ) θ).card : ℤ) + (thicken (supp0 n₀ η') θ).card) < ∑ s, a s

section Steps

variable {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}

/-- `powSum` of a difference. -/
theorem powSum_sub {m : ℕ} (c c' : ZMod m → ℤ) :
    powSum p m (fun j ↦ c j - c' j) = powSum p m c - powSum p m c' := by
  unfold powSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- `∑_j (p - 1) p^j = N = 0` in `ℤ/Nℤ`. -/
theorem powSum_p_sub_one (hp : 0 < p) : powSum p n (fun _ ↦ (p : ℤ) - 1) = 0 := by
  unfold powSum
  push_cast
  rw [← Finset.mul_sum, mul_comm, geom_sum_mul, p_pow_n_eq_one hp, sub_self]

/-- **Step 1 of the proof of `prop:basic`: a modified family** (write-up: step in proof
of `prop:basic`).  There is a family `a'` with the properties (i)–(iv) (where
`q_s = a'_s + a'_{s-t}`), such that `z = z_{a'} + ξ(p) ≠ 0`; moreover some `s_*` lies
outside `I ∪ I' ∪ 𝓔`. -/
theorem exists_modifiedFamily [NeZero n₀] (hS : LocHyp p n n₀ R d t tt) {a : ZMod n₀ → ℤ}
    {ξ η' : CyclicPoly n} {r : ℕ} {j : Fin r → ZMod n} {G : Fin r → CyclicPoly R}
    {b lam : Fin r → ℕ} {θ : ℕ} (hB : BasicHyp p n n₀ R d t a ξ η' j G b lam θ) :
    ∃ a' : ZMod n₀ → ℤ,
      (∀ s, 0 ≤ a' s) ∧ (∀ s, a' s + a' (s - t) ≤ (p : ℤ) - 1) ∧
      (∀ s ∈ basicUnion n₀ j b ∪ (basicUnion n₀ j b).image (· - t), a' s = 0) ∧
      (∀ s ∈ basicUnion n₀ j b, a' s + a' (s - t) = 0) ∧
      (∀ s ∈ thicken (supp0 n₀ ξ) θ, a' s = 1) ∧
      (∀ s ∈ thicken (supp0 n₀ η') θ, a' s + a' (s - t) ≤ 2) ∧
      ∑ s, a s - 3 * ((p : ℤ) - 1) *
          (((thicken (supp0 n₀ ξ) θ).card : ℤ) + (thicken (supp0 n₀ η') θ).card) - 1 ≤
        ∑ s, a' s ∧
      periodicElt p n n₀ a' + evalAtP p n ξ ≠ 0 ∧
      ∃ s₀, s₀ ∉ thicken (supp0 n₀ ξ) θ ∧ s₀ ∉ thicken (supp0 n₀ η') θ ∧
        s₀ ∉ basicUnion n₀ j b := by
  classical
  have hS' := hS.toSubringSetup
  have hnpos : 0 < n := hS'.n_pos
  have : NeZero n := ⟨hnpos.ne'⟩
  have hp5 := hS.five_le_p
  have hp1 : (4 : ℤ) ≤ (p : ℤ) - 1 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    linarith
  have hB5 := hB.sum_a
  have hBdisjI := hB.disjoint_I
  have hBaeq := hB.a_eq_zero
  set I := thicken (supp0 n₀ ξ) θ with hIdef
  set I' := thicken (supp0 n₀ η') θ with hI'def
  set E := basicUnion n₀ j b with hEdef
  set J := I ∪ I' with hJ
  set D := J ∪ J.image (· + t) ∪ J.image (· - t) with hD
  have hDcard : (D.card : ℤ) ≤ 3 * ((I.card : ℤ) + I'.card) := by
    have h3 : J.card ≤ I.card + I'.card := Finset.card_union_le I I'
    have : D.card ≤ 3 * (I.card + I'.card) :=
      calc D.card ≤ (J ∪ J.image (· + t)).card + (J.image (· - t)).card :=
            Finset.card_union_le _ _
        _ ≤ (J.card + (J.image (· + t)).card) + (J.image (· - t)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (J.card + J.card) + J.card :=
            Nat.add_le_add (Nat.add_le_add_left Finset.card_image_le _) Finset.card_image_le
        _ ≤ 3 * (I.card + I'.card) := by omega
    exact_mod_cast this
  have hJD : ∀ s ∈ J, s ∈ D := fun s hs ↦
    Finset.mem_union_left _ (Finset.mem_union_left _ hs)
  have hJD' : ∀ s ∈ J, s - t ∈ D := fun s hs ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
  have hJD'' : ∀ s, s - t ∈ J → s ∈ D := fun s hs ↦
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨s - t, hs, sub_add_cancel s t⟩))
  have hIJ : ∀ s ∈ I, s ∈ J := fun s hs ↦ Finset.mem_union_left _ hs
  have hI'J : ∀ s ∈ I', s ∈ J := fun s hs ↦ Finset.mem_union_right _ hs
  have ha0 := hB.a_nonneg
  have ha_le : ∀ s, a s ≤ (p : ℤ) - 1 := fun s ↦ by
    have := hB.a_add_le s
    have := ha0 (s - t)
    linarith
  -- an element `s_* ∉ 𝒟` with `a_{s_*} ≥ 1`
  obtain ⟨sst, hsD, hsa⟩ : ∃ s, s ∉ D ∧ 1 ≤ a s := by
    by_contra hall
    simp only [not_exists, not_and, not_le] at hall
    have h1 : ∑ s ∈ D, a s ≤ ∑ _s ∈ D, ((p : ℤ) - 1) := Finset.sum_le_sum fun s _ ↦ ha_le s
    have h2 : ∑ s ∈ Dᶜ, a s ≤ 0 := Finset.sum_nonpos fun s hs ↦ by
      have := hall s (Finset.mem_compl.mp hs)
      omega
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hsum := Finset.sum_add_sum_compl D a
    have := mul_le_mul_of_nonneg_left hDcard (by linarith : (0 : ℤ) ≤ (p : ℤ) - 1)
    linarith
  -- facts on `𝓔 ∪ (𝓔 - t)`
  have hEfacts : ∀ s ∈ E ∪ E.image (· - t), a s = 0 ∧ s ∉ I ∧ s ≠ sst := by
    intro s hs
    have h0 := hBaeq s hs
    refine ⟨h0, fun hI ↦ Finset.disjoint_left.mp hBdisjI hI hs, ?_⟩
    rintro rfl
    omega
  -- the modified families
  set af : ℤ → ZMod n₀ → ℤ := fun ε s ↦
    if s ∈ I then 1 else if s ∈ D then 0 else if s = sst then a s - ε else a s with haf
  have hsstI : sst ∉ I := fun h ↦ hsD (hJD _ (hIJ _ h))
  have hP0 : ∀ ε, ∀ s ∈ D, af ε s ≤ 1 := by
    intro ε s hs
    simp only [haf]
    split_ifs <;> omega
  have hP0' : ∀ ε, 0 ≤ ε → ∀ s, s ∉ I → af ε s ≤ a s := by
    intro ε hε s hs
    simp only [haf, hs, ↓reduceIte]
    split_ifs
    · exact ha0 s
    · omega
    · exact le_rfl
  have hP1 : ∀ ε, ε ≤ 1 → ∀ s, 0 ≤ af ε s := by
    intro ε hε s
    simp only [haf]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · subst h3
      omega
    · exact ha0 s
  have hP2 : ∀ ε, 0 ≤ ε → ∀ s, af ε s + af ε (s - t) ≤ (p : ℤ) - 1 := by
    intro ε hε s
    by_cases hs : s ∈ I
    · have := hP0 ε s (hJD _ (hIJ _ hs))
      have := hP0 ε (s - t) (hJD' _ (hIJ _ hs))
      linarith
    · by_cases hs' : s - t ∈ I
      · have := hP0 ε s (hJD'' _ (hIJ _ hs'))
        have := hP0 ε (s - t) (hJD _ (hIJ _ hs'))
        linarith
      · have := hP0' ε hε s hs
        have := hP0' ε hε (s - t) hs'
        have := hB.a_add_le s
        linarith
  have hP3 : ∀ ε, ∀ s ∈ E ∪ E.image (· - t), af ε s = 0 := by
    intro ε s hs
    obtain ⟨h0, hI, hne⟩ := hEfacts s hs
    simp only [haf, hI, hne, ↓reduceIte, h0]
    split_ifs <;> rfl
  have hP4 : ∀ ε, ∀ s ∈ E, af ε s + af ε (s - t) = 0 := by
    intro ε s hs
    rw [hP3 ε s (Finset.mem_union_left _ hs),
      hP3 ε (s - t) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)), add_zero]
  have hP5 : ∀ ε, ∀ s ∈ I, af ε s = 1 := by
    intro ε s hs
    simp only [haf, hs, ↓reduceIte]
  have hP6 : ∀ ε, ∀ s ∈ I', af ε s + af ε (s - t) ≤ 2 := by
    intro ε s hs
    have := hP0 ε s (hJD _ (hI'J _ hs))
    have := hP0 ε (s - t) (hJD' _ (hI'J _ hs))
    linarith
  have hP7 : ∀ ε, ε ≤ 1 → ∑ s, a s - 3 * ((p : ℤ) - 1) * ((I.card : ℤ) + I'.card) - 1 ≤
      ∑ s, af ε s := by
    intro ε hε
    have hD1 : ∑ s ∈ D, (af ε s - a s) ≥ ∑ _s ∈ D, (-((p : ℤ) - 1)) :=
      Finset.sum_le_sum fun s _ ↦ by
        have := hP1 ε hε s
        have := ha_le s
        linarith
    have hD2 : ∑ s ∈ Dᶜ, (af ε s - a s) = -ε := by
      rw [Finset.sum_eq_single sst]
      · have hsI : sst ∉ I := hsstI
        simp only [haf, hsI, hsD, ↓reduceIte]
        ring
      · intro s hs hne
        have hsD' := Finset.mem_compl.mp hs
        have hsI : s ∉ I := fun h ↦ hsD' (hJD _ (hIJ _ h))
        simp only [haf, hsI, hsD', hne, ↓reduceIte, sub_self]
      · intro h
        exact absurd (Finset.mem_compl.mpr hsD) h
    rw [Finset.sum_const, nsmul_eq_mul] at hD1
    have hsum := Finset.sum_add_sum_compl D fun s ↦ af ε s - a s
    have htot : ∑ s, (af ε s - a s) = ∑ s, af ε s - ∑ s, a s := Finset.sum_sub_distrib _ _
    have := mul_le_mul_of_nonneg_left hDcard (by linarith : (0 : ℤ) ≤ (p : ℤ) - 1)
    linarith
  -- `z_{a^0} - z_{a^1} ≠ 0`
  have hdiff : periodicElt p n n₀ (af 0) = periodicElt p n n₀ (af 1) +
      periodicElt p n n₀ fun s ↦ if s = sst then 1 else 0 := by
    unfold periodicElt
    rw [← powSum_add]
    congr 1
    funext i
    simp only [haf]
    by_cases h1 : residue n₀ i ∈ I
    · have hne : residue n₀ i ≠ sst := fun h ↦ hsstI (h ▸ h1)
      simp only [h1, hne, ↓reduceIte]
      ring
    · by_cases h2 : residue n₀ i ∈ D
      · have hne : residue n₀ i ≠ sst := fun h ↦ hsD (h ▸ h2)
        simp only [h1, h2, hne, ↓reduceIte]
        ring
      · by_cases h3 : residue n₀ i = sst
        · simp only [h3, hsstI, hsD, ↓reduceIte]
          ring
        · simp only [h1, h2, h3, ↓reduceIte]
          ring
  have hne0 : periodicElt p n n₀ (fun s ↦ if s = sst then (1 : ℤ) else 0) ≠ 0 := by
    set x : ℕ := ∑ i ∈ (Finset.range n).filter fun i : ℕ ↦ residue n₀ (i : ZMod n) = sst, p ^ i
      with hx
    have hval : periodicElt p n n₀ (fun s ↦ if s = sst then (1 : ℤ) else 0) =
        ((x : ℕ) : ZMod (p ^ n - 1)) := by
      unfold periodicElt powSum
      rw [hx, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : residue n₀ (i : ZMod n) = sst <;> simp [h]
    rw [hval]
    have hxpos : 0 < x := by
      have hmem : sst.val ∈ (Finset.range n).filter fun i : ℕ ↦ residue n₀ (i : ZMod n) = sst := by
        rw [Finset.mem_filter, Finset.mem_range, residue_natCast hS'.dvd, ZMod.natCast_zmod_val]
        refine ⟨?_, rfl⟩
        have := ZMod.val_lt sst
        have := Nat.le_of_dvd hnpos hS'.dvd
        omega
      exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (f := fun i ↦ p ^ i)
        (fun _ _ ↦ Nat.zero_le _) hmem)
    have hxlt : x < p ^ n - 1 := by
      have hsub : x ≤ ∑ i ∈ Finset.range n, p ^ i :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have hgeo : ((∑ i ∈ Finset.range n, p ^ i : ℕ) : ℤ) * ((p : ℤ) - 1) = (p : ℤ) ^ n - 1 := by
        push_cast
        exact geom_sum_mul (p : ℤ) n
      have hS1 : 1 ≤ ∑ i ∈ Finset.range n, p ^ i :=
        le_trans (by simp) (Finset.single_le_sum (f := fun i ↦ p ^ i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_range.mpr hnpos))
      have hpn : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
      have : ((x : ℕ) : ℤ) < ((p ^ n - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hpn]
        push_cast
        have h1 : ((x : ℕ) : ℤ) ≤ ((∑ i ∈ Finset.range n, p ^ i : ℕ) : ℤ) := by exact_mod_cast hsub
        have h2 : (1 : ℤ) ≤ ((∑ i ∈ Finset.range n, p ^ i : ℕ) : ℤ) := by exact_mod_cast hS1
        push_cast at hgeo h1 h2
        nlinarith
      exact_mod_cast this
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd hxpos h0) (not_le.mpr hxlt)
  -- choice of `ε`
  obtain ⟨ε, hε0, hε1, hz⟩ : ∃ ε : ℤ, 0 ≤ ε ∧ ε ≤ 1 ∧
      periodicElt p n n₀ (af ε) + evalAtP p n ξ ≠ 0 := by
    by_cases h0 : periodicElt p n n₀ (af 0) + evalAtP p n ξ = 0
    · refine ⟨1, by norm_num, le_rfl, fun h1 ↦ hne0 ?_⟩
      rw [hdiff] at h0
      linear_combination h0 - h1
    · exact ⟨0, le_rfl, by norm_num, h0⟩
  refine ⟨af ε, hP1 ε hε1, hP2 ε hε0, hP3 ε, hP4 ε, hP5 ε, hP6 ε, hP7 ε hε1, hz, sst, hsstI,
    fun h ↦ hsD (hJD _ (hI'J _ h)), fun h ↦ ?_⟩
  obtain ⟨h0, -, -⟩ := hEfacts sst (Finset.mem_union_left _ h)
  omega

/-- **Step 2 of the proof of `prop:basic`, first expansion** (write-up:
`eq:twoexpansions`): `z_{a'} + ξ(p) = ∑_j (a'_{j̄} + ξ_j) p^j`. -/
theorem periodicElt_add_evalAtP (hn : 0 < n) (a' : ZMod n₀ → ℤ) (ξ : CyclicPoly n) :
    periodicElt p n n₀ a' + evalAtP p n ξ =
      powSum p n fun j => a' (residue n₀ j) + ξ.coeff j := by
  rw [periodicElt, evalAtP_eq_powSum hn, ← powSum_add]

/-- **Step 2 of the proof of `prop:basic`, second expansion** (write-up:
`eq:twoexpansions`): for a relation `(ξ, η)` for `d` and `z = z_{a'} + ξ(p)`,
`-dz = ∑_j (p - 1 - q_{j̄} - η_j) p^j` with `q_s = a'_s + a'_{s-t}`. -/
theorem neg_mul_periodicElt_add_evalAtP (hS : LocHyp p n n₀ R d t tt) (a' : ZMod n₀ → ℤ)
    {ξ η : CyclicPoly n} (hrel : IsRelation p n d ξ η) :
    -(d * (periodicElt p n n₀ a' + evalAtP p n ξ)) =
      powSum p n fun j =>
        (p : ℤ) - 1 - (a' (residue n₀ j) + a' (residue n₀ j - t)) - η.coeff j := by
  have hn : 0 < n := hS.toSubringSetup.n_pos
  have hp : 0 < p := by have := hS.five_le_p; omega
  rw [powSum_sub (fun j ↦ (p : ℤ) - 1 - (a' (residue n₀ j) + a' (residue n₀ j - t)))
      fun j ↦ η.coeff j,
    powSum_sub (fun _ ↦ (p : ℤ) - 1) fun j ↦ a' (residue n₀ j) + a' (residue n₀ j - t),
    powSum_p_sub_one hp, ← evalAtP_eq_powSum hn, ← hrel]
  show -(d * (periodicElt p n n₀ a' + evalAtP p n ξ)) =
    (0 - periodicElt p n n₀ (fun s ↦ a' s + a' (s - t))) - d * evalAtP p n ξ
  rw [mul_add, mul_periodicElt hS a']
  ring

end Steps

/-- **The basic inequality** (write-up: `prop:basic`).  Under the standing assumptions and
the hypotheses `BasicHyp` (including (B1)–(B5)), with `n⁻_ν` the number of negative
coefficients of `G_ν`:
`∑_ν (n⁻_ν / R)(b_ν - λ_ν) ≤ n₀/2 - (1/(p-1)) ∑_s a_s + 4(|I| + |I'|) + (m+1)/(p-1)`. -/
theorem basic_inequality [NeZero n₀] {d : ZMod (p ^ n - 1)} {t : ZMod n₀} {tt : ZMod n}
    (hS : LocHyp p n n₀ R d t tt) {a : ZMod n₀ → ℤ} {ξ η' : CyclicPoly n} {r : ℕ}
    {j : Fin r → ZMod n} {G : Fin r → CyclicPoly R} {b lam : Fin r → ℕ} {θ : ℕ}
    (hB : BasicHyp p n n₀ R d t a ξ η' j G b lam θ) :
    ∑ ν, (negCount (G ν) : ℝ) / R * ((b ν : ℝ) - lam ν) ≤
      (n₀ : ℝ) / 2 - (∑ s, (a s : ℝ)) / ((p : ℝ) - 1) +
        4 * (((thicken (supp0 n₀ ξ) θ).card : ℝ) + (thicken (supp0 n₀ η') θ).card) +
        (((supp0 n₀ ξ).card + (supp0 n₀ η').card : ℕ) + 1 : ℝ) / ((p : ℝ) - 1) := by
  classical
  have hS' := hS.toSubringSetup
  have hn : 0 < n := hS'.n_pos
  have : NeZero n := ⟨hn.ne'⟩
  have hp5 := hS.five_le_p
  have hR0 := hS'.R_pos
  obtain ⟨a', ha'0, hq1, -, hqE, ha'I, hqI', hsuma', hz, s₀, hs₀I, hs₀I', hs₀E⟩ :=
    exists_modifiedFamily hS hB
  have ha'1 : ∀ s, a' s ≤ (p : ℤ) - 1 := fun s ↦ by
    have := hq1 s
    have := ha'0 (s - t)
    linarith
  -- Steps 3 and 4
  have hw1 := digitSum_inputSide hS' (by omega) hB.one_le_theta ha'0 ha'1 ha'I ⟨s₀, hs₀I⟩
    (Nat.le_add_right _ _) hB.coeff_ξ
  have hw2 := digitSum_outputSide hS' hp5 hB.one_le_theta (q := fun s ↦ a' s + a' (s - t))
    (fun s ↦ add_nonneg (ha'0 s) (ha'0 (s - t))) hq1 hqI' hqE hB.one_le_lam hB.lam_le_b
    hB.disjoint_E hB.disjoint_I' ⟨s₀, hs₀I', hs₀E⟩ (Nat.le_add_left _ _) hB.coeff_η' hB.coeff_G
  beta_reduce at hw2
  -- (A3) and Step 2
  have hA3 := hS.a3 _ hz
  rw [neg_mul_periodicElt_add_evalAtP hS a' hB.rel, periodicElt_add_evalAtP hn a' ξ] at hA3
  have hA3' : (n : ℤ) * ((p : ℤ) - 1) ≤ 2 * ((digitSum p n (powSum p n fun i ↦
      a' (residue n₀ i) + ξ.coeff i) : ℤ) + (digitSum p n (powSum p n fun i ↦
        (p : ℤ) - 1 - (a' (residue n₀ i) + a' (residue n₀ i - t)) -
          (rowSum n n₀ η' j G).coeff i) : ℤ)) := by
    have h := (Nat.cast_le (α := ℤ)).mpr hA3
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h
    exact h
  set S := supp0 n₀ ξ with hSdef
  set S' := supp0 n₀ η' with hS'def
  set I := thicken S θ with hIdef
  set I' := thicken S' θ with hI'def
  -- Step 5
  have hF1 : ∑ s ∈ Finset.univ \ I, a' s ≤ ∑ s, a' s :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun s _ _ ↦ ha'0 s
  have hF2 : ∑ s ∈ Finset.univ \ I', ((p : ℤ) - 1 - (a' s + a' (s - t))) ≤
      ∑ s, ((p : ℤ) - 1 - (a' s + a' (s - t))) :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun s _ _ ↦ by
      have := hq1 s
      linarith
  have hshift : ∑ s, a' (s - t) = ∑ s, a' s :=
    Fintype.sum_equiv (Equiv.subRight t) _ _ fun s ↦ rfl
  have hF3 : ∑ s, ((p : ℤ) - 1 - (a' s + a' (s - t))) = (n₀ : ℤ) * ((p : ℤ) - 1) - 2 * ∑ s, a' s := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hshift, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    ring
  have hnR : (n : ℤ) = R * n₀ := by rw [hS'.n_eq]; push_cast; ring
  have hRz : (0 : ℤ) ≤ R := by positivity
  have h1 := mul_le_mul_of_nonneg_left hF1 hRz
  have h2 := mul_le_mul_of_nonneg_left hF2 hRz
  have h5 := mul_le_mul_of_nonneg_left hsuma' hRz
  have hK : 2 * ((p : ℤ) - 1) * ∑ ν, (negCount (G ν) : ℤ) * ((b ν : ℤ) - lam ν) ≤
      (R : ℤ) * n₀ * ((p : ℤ) - 1) - 2 * R * ∑ s, a s +
        8 * R * ((p : ℤ) - 1) * ((I.card : ℤ) + I'.card) + 2 * R * (((S.card + S'.card : ℕ) : ℤ) + 1) := by
    rw [hF3] at h2
    rw [hnR] at hA3'
    push_cast
    nlinarith
  -- division by `2 R (p - 1)`
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR0
  have hpr : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    linarith
  have hK' : 2 * ((p : ℝ) - 1) * ∑ ν, (negCount (G ν) : ℝ) * ((b ν : ℝ) - lam ν) ≤
      (R : ℝ) * n₀ * ((p : ℝ) - 1) - 2 * R * ∑ s, (a s : ℝ) +
        8 * R * ((p : ℝ) - 1) * ((I.card : ℝ) + I'.card) +
        2 * R * (((S.card + S'.card : ℕ) : ℝ) + 1) := by
    have := (Int.cast_le (R := ℝ)).mpr hK
    push_cast at this ⊢
    exact this
  have hL : ∑ ν, (negCount (G ν) : ℝ) / R * ((b ν : ℝ) - lam ν) =
      (∑ ν, (negCount (G ν) : ℝ) * ((b ν : ℝ) - lam ν)) / R := by
    rw [eq_div_iff hRr.ne', Finset.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    field_simp
  rw [hL, div_le_iff₀ hRr]
  have e : ((n₀ : ℝ) / 2 - (∑ s, (a s : ℝ)) / ((p : ℝ) - 1) +
      4 * ((I.card : ℝ) + I'.card) + (((S.card + S'.card : ℕ) : ℝ) + 1) / ((p : ℝ) - 1)) * R =
      ((R : ℝ) * n₀ * ((p : ℝ) - 1) - 2 * R * ∑ s, (a s : ℝ) +
        8 * R * ((p : ℝ) - 1) * ((I.card : ℝ) + I'.card) +
        2 * R * (((S.card + S'.card : ℕ) : ℝ) + 1)) / (2 * ((p : ℝ) - 1)) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  linarith

end DembowskiOstrom.Localization
