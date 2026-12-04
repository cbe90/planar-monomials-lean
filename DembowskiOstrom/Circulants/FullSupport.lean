module

public import DembowskiOstrom.Circulants.HalfIntegral

@[expose] public section

/-!
# The case of full support: all coefficients of the inverse are `±1/2`

Write-up: `circulants.tex`, Section "The case of full support", labels `eq:fullsign`,
`lem:halves`, `eq:Phi`.

Under the hypothesis `α_k ≠ 0` for all `k` (`V = ℤ/tℤ`):
* `odd_of_forall_alpha_ne_zero`: `t` is odd (from `lem:inversemultiset`(a));
* `one_le_sum_sign_of_forall_alpha_ne_zero`: `eq:fullsign`, i.e.
  `∑_g sgn((Γ⁻¹ y)_g) ≥ 1` for `y ≥ 0` with `Γ⁻¹ y` nowhere zero (from `lem:signineq`
  applied to `z = Γ⁻¹ e_j`, with `Ω(z) = ℤ/tℤ` by `lem:halfintegral`(a)).

The proof of `lem:halves` is split into
1. `one_le_sum_chi` (test vectors `y = (1+η) e_J + e_K`);
2. `le_sum_chi` (`eq:Phi`: `Φ ≥ t`);
3. `sum_chi_eq_card` (the combinatorial evaluation `Φ = m₁`, for an arbitrary family of
   half-integers with the multiplicities of `lem:inversemultiset`);
4. `alpha_eq_half_or_eq_neg_half` (`lem:halves`).
-/

namespace DembowskiOstrom

/-- The function `χ(β, β') = sgn(β + β')` if `β + β' ≠ 0`, and `sgn(β)` if
`β + β' = 0` (write-up: proof of `lem:halves`, circulants.tex). -/
noncomputable def chi (β β' : ℝ) : ℤ :=
  if β + β' ≠ 0 then (SignType.sign (β + β') : ℤ) else (SignType.sign β : ℤ)

/-- **Evaluation of `Φ`** (write-up: proof of `lem:halves`, computation of `Φ`,
circulants.tex).  Let `a` be a finite family of numbers in `ℤ + 1/2` with
`n_{1/2}(a) = n_{-1/2}(a) + 1` and `n_β(a) = n_{-β}(a)` for `β > 0`, `β ≠ 1/2`.  Then
`Φ = ∑_{k,l} χ(a_k, a_l)` equals the number `m₁` of indices `k` with `|a_k| = 1/2`. -/
theorem sum_chi_eq_card {X : Type*} [Fintype X] (a : X → ℝ) (ha : ∀ k, IsHalfInteger (a k))
    (h₁ : coordMult a (1 / 2) = coordMult a (-(1 / 2)) + 1)
    (h₂ : ∀ β : ℝ, 0 < β → β ≠ 1 / 2 → coordMult a β = coordMult a (-β)) :
    ∑ k, ∑ l, chi (a k) (a l) = ((Finset.univ.filter fun k => |a k| = 1 / 2).card : ℤ) := by
  classical
  -- the positive absolute values are `1/2` or at least `3/2`
  have hP : ∀ β ∈ posAbsValues a, β = 1 / 2 ∨ 3 / 2 ≤ β := by
    intro β hβ
    simp only [posAbsValues, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
      true_and] at hβ
    obtain ⟨⟨k, hk⟩, hpos⟩ := hβ
    have hhalf : IsHalfInteger β := by
      rw [← hk]
      rcases abs_choice (a k) with h | h <;> rw [h]
      · exact ha k
      · exact isHalfInteger_neg_iff.mpr (ha k)
    obtain ⟨m, hm⟩ := hhalf
    have h0 : (-1 : ℝ) < m := by linarith
    have h0' : -1 < m := by exact_mod_cast h0
    rcases (show m = 0 ∨ 1 ≤ m by omega) with h | h
    · left
      rw [hm, h]
      norm_num
    · right
      have : (1 : ℝ) ≤ m := by exact_mod_cast h
      linarith
  have hn0 : coordMult a 0 = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ h ↦
      not_isHalfInteger_zero (h ▸ ha k))
  -- `e(β) = sgn(1/2 + β) + sgn(1/2 - β) = [β = 1/2]` on the positive absolute values
  have he : ∀ β ∈ posAbsValues a, (SignType.sign (1 / 2 + β) : ℤ) +
      (SignType.sign (1 / 2 + -β) : ℤ) = if β = 1 / 2 then 1 else 0 := by
    intro β hβ
    have hpos : 0 < β := (Finset.mem_filter.mp hβ).2
    rcases hP β hβ with rfl | h
    · rw [sign_pos (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2),
        show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num, sign_zero]
      simp
    · rw [sign_pos (by linarith : (0 : ℝ) < 1 / 2 + β),
        sign_neg (by linarith : (1 / 2 : ℝ) + -β < 0), ite_eq_right (by intro h'; linarith)]
      simp
  -- sums of odd functions
  have hodd : ∀ G : ℝ → ℤ, (∀ x, G (-x) = -G x) → ∑ k, G (a k) = G (1 / 2) := by
    intro G hG
    rw [sum_comp_eq_of_coordMult a h₁ h₂ G, hn0, zero_smul, zero_add,
      Finset.sum_eq_zero fun β _ ↦ by rw [hG, add_neg_cancel, smul_zero], zero_add]
  -- `χ = sgn(β + β') + [β + β' = 0] sgn β`
  have hchi : ∀ x y : ℝ, chi x y =
      (SignType.sign (x + y) : ℤ) + (if x + y = 0 then (SignType.sign x : ℤ) else 0) := by
    intro x y
    unfold chi
    by_cases h : x + y = 0
    · simp [h]
    · simp [h]
  have hT : ∑ k, ∑ l, (if a k + a l = 0 then (SignType.sign (a k) : ℤ) else 0) = 0 := by
    have hswap : ∑ k, ∑ l, (if a k + a l = 0 then (SignType.sign (a k) : ℤ) else 0) =
        ∑ k, ∑ l, (if a l + a k = 0 then (SignType.sign (a l) : ℤ) else 0) := Finset.sum_comm
    have hneg : ∀ k l, (if a l + a k = 0 then (SignType.sign (a l) : ℤ) else 0) =
        -(if a k + a l = 0 then (SignType.sign (a k) : ℤ) else 0) := by
      intro k l
      by_cases h : a k + a l = 0
      · have hl : a l = -a k := by linarith
        rw [ite_eq_left (by linarith), ite_eq_left h, hl, Left.sign_neg, SignType.coe_neg]
      · rw [ite_eq_right (fun h' ↦ h (by linarith)), ite_eq_right h, neg_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hneg k l] at hswap
    simp only [Finset.sum_neg_distrib] at hswap
    linarith
  -- the main sum
  have hrow : ∀ k, ∑ l, (SignType.sign (a k + a l) : ℤ) =
      ∑ β ∈ posAbsValues a, coordMult a (-β) •
        ((SignType.sign (a k + β) : ℤ) + (SignType.sign (a k + -β) : ℤ)) +
        (SignType.sign (a k + 1 / 2) : ℤ) := by
    intro k
    rw [sum_comp_eq_of_coordMult a h₁ h₂ fun x ↦ (SignType.sign (a k + x) : ℤ), hn0, zero_smul, zero_add]
  have hcol : ∀ β ∈ posAbsValues a, ∑ k, ((SignType.sign (a k + β) : ℤ) +
      (SignType.sign (a k + -β) : ℤ)) = if β = 1 / 2 then 1 else 0 := by
    intro β hβ
    rw [hodd (fun x ↦ (SignType.sign (x + β) : ℤ) + (SignType.sign (x + -β) : ℤ)) fun x ↦ by
      rw [show -x + β = -(x + -β) by ring, show -x + -β = -(x + β) by ring, Left.sign_neg,
        Left.sign_neg, SignType.coe_neg, SignType.coe_neg]
      ring]
    exact he β hβ
  have hH : ∑ k, (SignType.sign (a k + 1 / 2) : ℤ) =
      ∑ β ∈ posAbsValues a, coordMult a (-β) • (if β = 1 / 2 then (1 : ℤ) else 0) + 1 := by
    rw [sum_comp_eq_of_coordMult a h₁ h₂ fun x ↦ (SignType.sign (x + 1 / 2) : ℤ), hn0, zero_smul, zero_add,
      sign_pos (by norm_num : (0 : ℝ) < 1 / 2 + 1 / 2), SignType.coe_one]
    congr 1
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    rw [← he β hβ, add_comm β, add_comm (-β)]
  have hΦ : ∑ k, ∑ l, chi (a k) (a l) =
      2 * ∑ β ∈ posAbsValues a, coordMult a (-β) • (if β = 1 / 2 then (1 : ℤ) else 0) + 1 := by
    simp only [hchi, Finset.sum_add_distrib, hT, add_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ hrow k, Finset.sum_add_distrib, hH, Finset.sum_comm]
    simp only [← Finset.smul_sum]
    rw [Finset.sum_congr rfl fun β hβ ↦ by rw [hcol β hβ]]
    ring
  -- the count of `|a_k| = 1/2`
  have hcard : ((Finset.univ.filter fun k => |a k| = 1 / 2).card : ℤ) =
      2 * ∑ β ∈ posAbsValues a, coordMult a (-β) • (if β = 1 / 2 then (1 : ℤ) else 0) + 1 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comp_eq_of_coordMult a h₁ h₂ fun x ↦ if |x| = 1 / 2 then (1 : ℤ) else 0, hn0, zero_smul, zero_add,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ite_eq_left rfl, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hpos : 0 < β := (Finset.mem_filter.mp hβ).2
    rw [abs_neg, abs_of_pos hpos, ← two_mul]
    simp only [nsmul_eq_mul]
    ring
  rw [hΦ, hcard]

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- **Full support forces odd size** (write-up: first lines of Section "The case of
full support", circulants.tex; from `lem:inversemultiset`(a)). -/
theorem odd_of_forall_alpha_ne_zero (hfull : ∀ k, S.alpha k ≠ 0) : Odd t := by
  have h := S.odd_invSupportCard
  have huniv : S.invSupport = Finset.univ :=
    Finset.eq_univ_of_forall fun k ↦ S.mem_invSupport.mpr (hfull k)
  unfold invSupportCard at h
  rwa [huniv, Finset.card_univ, ZMod.card] at h

/-- `Γ (Γ⁻¹ e_j) = e_j` has integral coordinates. -/
theorem circulant_column_eq_int (j g : ZMod t) :
    ∃ m : ℤ, circulant S.c (S.column j) g = m := by
  classical
  have hΓ : circulant S.c (S.column j) = Pi.single j 1 := by
    rw [← S.realCirculant_alpha_single]
    exact S.alpha_right_inv _
  rw [hΓ]
  by_cases hg : g = j
  · subst hg
    exact ⟨1, by simp⟩
  · exact ⟨0, by simp [hg]⟩

/-- **Sign inequality under full support** (write-up: `eq:fullsign`, circulants.tex).
If no `α_k` vanishes, `y ≥ 0` and no coordinate of `Γ⁻¹ y` vanishes, then
`∑_g sgn((Γ⁻¹ y)_g) ≥ 1`. -/
theorem one_le_sum_sign_of_forall_alpha_ne_zero (hfull : ∀ k, S.alpha k ≠ 0)
    (y : ZMod t → ℝ) (hy : ∀ g, 0 ≤ y g) (hne : ∀ g, realCirculant S.alpha y g ≠ 0) :
    1 ≤ ∑ g, (SignType.sign (realCirculant S.alpha y g) : ℤ) := by
  classical
  have hΩ : halfIntCoords (S.column 0) = Finset.univ :=
    Finset.eq_univ_of_forall fun g ↦ mem_halfIntCoords.mpr (S.isHalfInteger_alpha _ (hfull _))
  have hnn := S.sum_sign_nonneg (S.column 0) (S.circulant_column_eq_int 0) y hy
    fun g _ ↦ hne g
  rw [hΩ] at hnn
  obtain ⟨k, hk⟩ := S.odd_of_forall_alpha_ne_zero hfull
  have hpar : ∑ g, (SignType.sign (realCirculant S.alpha y g) : ℤ) =
      (t : ℤ) - 2 * ∑ g, (if (SignType.sign (realCirculant S.alpha y g) : ℤ) = 1 then 0 else 1) := by
    have : (t : ℤ) = ∑ _g : ZMod t, (1 : ℤ) := by simp [ZMod.card]
    rw [this, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rcases lt_or_gt_of_ne (hne g) with h | h
    · rw [sign_neg h]
      simp
    · rw [sign_pos h]
      simp
  have ht : (t : ℤ) = 2 * k + 1 := by exact_mod_cast hk
  rw [hpar, ht] at hnn ⊢
  omega

/-- **`χ`-sums along columns** (write-up: proof of `lem:halves`, display before
`eq:Phi`, circulants.tex): `∑_g χ(α_{J-g}, α_{K-g}) ≥ 1` for all `J, K`. -/
theorem one_le_sum_chi (hfull : ∀ k, S.alpha k ≠ 0) (J K : ZMod t) :
    1 ≤ ∑ g, chi (S.alpha (J - g)) (S.alpha (K - g)) := by
  classical
  set A := ∑ k, |S.alpha k| with hAdef
  have hA : ∀ k, |S.alpha k| ≤ A := fun k ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (S.alpha i)) (Finset.mem_univ k)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ abs_nonneg (S.alpha i)
  set η : ℝ := 1 / (2 * (A + 1)) with hηdef
  have hη : 0 < η := by positivity
  have hηA : η * A < 1 := by
    rw [hηdef, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  set y : ZMod t → ℝ := fun h ↦ (1 + η) * (Pi.single J 1 : ZMod t → ℝ) h +
    (Pi.single K 1 : ZMod t → ℝ) h with hydef
  have hy : ∀ h, 0 ≤ y h := by
    intro h
    simp only [hydef, Pi.single_apply]
    split_ifs <;> positivity
  have hval : ∀ g, realCirculant S.alpha y g =
      (S.alpha (J - g) + S.alpha (K - g)) + η * S.alpha (J - g) := by
    intro g
    have h1 := congrFun (S.realCirculant_alpha_single J) g
    have h2 := congrFun (S.realCirculant_alpha_single K) g
    simp only [realCirculant, column] at h1 h2 ⊢
    rw [show ∑ a, S.alpha a * y (g + a) =
        (1 + η) * ∑ a, S.alpha a * (Pi.single J 1 : ZMod t → ℝ) (g + a) +
          ∑ a, S.alpha a * (Pi.single K 1 : ZMod t → ℝ) (g + a) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [hydef]; ring, h1, h2]
    ring
  have hsign : ∀ g, (SignType.sign (realCirculant S.alpha y g) : ℤ) =
      chi (S.alpha (J - g)) (S.alpha (K - g)) := by
    intro g
    set β := S.alpha (J - g)
    set β' := S.alpha (K - g)
    obtain ⟨m, hm⟩ : IsHalfInteger β := S.isHalfInteger_alpha _ (hfull (J - g))
    obtain ⟨m', hm'⟩ : IsHalfInteger β' := S.isHalfInteger_alpha _ (hfull (K - g))
    have hint : β + β' = ((m + m' + 1 : ℤ) : ℝ) := by
      rw [hm, hm']
      push_cast
      ring
    rw [hval]
    unfold chi
    by_cases h0 : β + β' = 0
    · rw [h0, zero_add, ite_eq_right (not_not.mpr rfl)]
      rw [sign_mul, sign_pos hη, one_mul]
    · rw [ite_eq_left h0, sign_add_of_abs_lt]
      have h1 : (1 : ℝ) ≤ |β + β'| := by
        rw [hint]
        have : m + m' + 1 ≠ 0 := fun h ↦ h0 (by rw [hint, h]; simp)
        exact_mod_cast Int.one_le_abs this
      rw [abs_mul, abs_of_pos hη]
      calc η * |β| ≤ η * A := mul_le_mul_of_nonneg_left (hA _) hη.le
        _ < 1 := hηA
        _ ≤ |β + β'| := h1
  have hne : ∀ g, realCirculant S.alpha y g ≠ 0 := by
    intro g h0
    have := hsign g
    rw [h0, sign_zero, SignType.coe_zero] at this
    unfold chi at this
    split_ifs at this with h
    · exact absurd this.symm (by
        rcases lt_or_gt_of_ne h with h' | h'
        · rw [sign_neg h']
          simp
        · rw [sign_pos h']
          simp)
    · exact absurd this.symm (by
        rcases lt_or_gt_of_ne (hfull (J - g)) with h' | h'
        · rw [sign_neg h']
          simp
        · rw [sign_pos h']
          simp)
  have := S.one_le_sum_sign_of_forall_alpha_ne_zero hfull y hy hne
  rwa [Finset.sum_congr rfl fun g _ ↦ hsign g] at this

/-- **`Φ ≥ t`** (write-up: `eq:Phi` in the proof of `lem:halves`, circulants.tex):
`Φ = ∑_{k,l} χ(α_k, α_l) ≥ t`. -/
theorem le_sum_chi (hfull : ∀ k, S.alpha k ≠ 0) :
    (t : ℤ) ≤ ∑ k, ∑ l, chi (S.alpha k) (S.alpha l) := by
  have h2 : (t : ℤ) * t ≤ ∑ J : ZMod t, ∑ K : ZMod t, ∑ g, chi (S.alpha (J - g)) (S.alpha (K - g)) := by
    calc (t : ℤ) * t = ∑ _J : ZMod t, ∑ _K : ZMod t, (1 : ℤ) := by simp [ZMod.card]
      _ ≤ _ := Finset.sum_le_sum fun J _ ↦ Finset.sum_le_sum fun K _ ↦ S.one_le_sum_chi hfull J K
  have hre : ∀ g : ZMod t, ∑ J, ∑ K, chi (S.alpha (J - g)) (S.alpha (K - g)) =
      ∑ k, ∑ l, chi (S.alpha k) (S.alpha l) := by
    intro g
    exact Fintype.sum_equiv (Equiv.subRight g) _ _ fun J ↦
      Fintype.sum_equiv (Equiv.subRight g) _ _ fun K ↦ rfl
  have h3 : ∑ J : ZMod t, ∑ K : ZMod t, ∑ g, chi (S.alpha (J - g)) (S.alpha (K - g)) =
      (t : ℤ) * ∑ k, ∑ l, chi (S.alpha k) (S.alpha l) := by
    rw [Finset.sum_congr rfl fun J _ ↦ Finset.sum_comm, Finset.sum_comm,
      Finset.sum_congr rfl fun g _ ↦ hre g, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
  rw [h3] at h2
  have ht : (0 : ℤ) < t := by exact_mod_cast NeZero.pos t
  exact le_of_mul_le_mul_left h2 ht

/-- **All coefficients are `±1/2`** (write-up: `lem:halves`, circulants.tex).  If
`α_k ≠ 0` for all `k`, then `α_k ∈ {1/2, -1/2}` for all `k`. -/
theorem alpha_eq_half_or_eq_neg_half (hfull : ∀ k, S.alpha k ≠ 0) (k : ZMod t) :
    S.alpha k = 1 / 2 ∨ S.alpha k = -(1 / 2) := by
  classical
  have hΦ := sum_chi_eq_card S.alpha (fun k ↦ S.isHalfInteger_alpha k (hfull k))
    S.coordMult_alpha_half S.coordMult_alpha_neg
  have hle := S.le_sum_chi hfull
  rw [hΦ] at hle
  have hle' : t ≤ (Finset.univ.filter fun k => |S.alpha k| = 1 / 2).card := by exact_mod_cast hle
  have huniv : (Finset.univ.filter fun k => |S.alpha k| = 1 / 2) = Finset.univ := by
    apply Finset.eq_univ_of_card
    apply le_antisymm (Finset.card_le_univ _)
    rwa [ZMod.card]
  have hk : k ∈ Finset.univ.filter fun k => |S.alpha k| = 1 / 2 := by
    rw [huniv]
    exact Finset.mem_univ k
  have habs := (Finset.mem_filter.mp hk).2
  exact (abs_eq (by norm_num)).mp habs

end InvertibleCirculantSetting

end DembowskiOstrom
