module

public import DembowskiOstrom.Circulants.FullSupport

@[expose] public section

/-!
# Two shifts

Write-up: `circulants.tex`, Section "The case of full support", label `lem:twoshifts`
(`eq:lastvalues`): if all `α_k = ±1/2`, then `Γ = S^a + S^b`.

With `V⁻ = {q : α_q = -1/2}` (`|V⁻| = (t-1)/2`), the proof is split into
1. `two_mul_coordMult_neg_half_add_one`: `2 |V⁻| + 1 = t`;
2. `exists_disjoint_neg_half_translate`: some `k` with `V⁻ ∩ (k + V⁻) = ∅` (test vector
   `y = (|V⁻| - 1/2) e_j + ∑_{q ∈ V⁻} e_q` and `eq:fullsign`);
3. `exists_alpha_add_alpha_sub_eq_ite`: then `α_q + α_{q-k} = [q = q₀]` for some `q₀`;
4. `circulant_eq_shift_add_shift_of_alpha`: then `Γ = S^{-q₀} + S^{k-q₀}`.

(The write-up treats `t = 1` separately; the steps above also cover it.)
-/

namespace DembowskiOstrom

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- **`|V⁻| = (t-1)/2`** (write-up: proof of `lem:twoshifts`, from
`lem:inversemultiset`, circulants.tex): if all `α_k = ±1/2`, then
`2 n_{-1/2}(α) + 1 = t`. -/
theorem two_mul_coordMult_neg_half_add_one
    (hhalf : ∀ k, S.alpha k = 1 / 2 ∨ S.alpha k = -(1 / 2)) :
    2 * coordMult S.alpha (-(1 / 2)) + 1 = t := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun k : ZMod t ↦ S.alpha k = 1 / 2)
  rw [Finset.card_univ, ZMod.card] at hsplit
  have hneg : (Finset.univ.filter fun k ↦ ¬ S.alpha k = 1 / 2) =
      Finset.univ.filter fun k ↦ S.alpha k = -(1 / 2) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact (hhalf k).resolve_left h
    · intro h
      rw [h]
      norm_num
  rw [hneg] at hsplit
  have h1 := S.coordMult_alpha_half
  unfold coordMult at h1 ⊢
  omega

/-- **A disjoint translate of `V⁻`** (write-up: proof of `lem:twoshifts`, paragraphs
around `eq:lastvalues`, circulants.tex): if all `α_k = ±1/2`, there is `k` with
`V⁻ ∩ (k + V⁻) = ∅`, i.e. no `q` has `α_q = α_{q-k} = -1/2`. -/
theorem exists_disjoint_neg_half_translate
    (hhalf : ∀ k, S.alpha k = 1 / 2 ∨ S.alpha k = -(1 / 2)) :
    ∃ k : ZMod t, ∀ q, ¬ (S.alpha q = -(1 / 2) ∧ S.alpha (q - k) = -(1 / 2)) := by
  classical
  set Vm := Finset.univ.filter fun q ↦ S.alpha q = -(1 / 2) with hVm
  set N := Vm.card with hN
  have ht := S.two_mul_coordMult_neg_half_add_one hhalf
  have hNc : coordMult S.alpha (-(1 / 2)) = N := rfl
  rw [hNc] at ht
  by_cases hN0 : N = 0
  · refine ⟨0, fun q hq ↦ ?_⟩
    have hmem : q ∈ Vm := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1⟩
    rw [Finset.card_eq_zero.mp hN0] at hmem
    exact Finset.notMem_empty _ hmem
  by_contra hno
  simp only [not_exists, not_forall, not_not] at hno
  obtain ⟨j, hj⟩ : ∃ j, S.alpha j = 1 / 2 := by
    have h := S.coordMult_alpha_half
    by_contra hno'
    simp only [not_exists] at hno'
    have : coordMult S.alpha (1 / 2) = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ hno' k)
    omega
  have hfull : ∀ k, S.alpha k ≠ 0 := fun k ↦ by
    rcases hhalf k with h | h <;> rw [h] <;> norm_num
  set c : ZMod t → ℕ := fun k ↦ (Vm.filter fun q ↦ S.alpha (q - k) = -(1 / 2)).card with hcdef
  set y : ZMod t → ℝ := fun h ↦ ((N : ℝ) - 1 / 2) * (Pi.single j 1 : ZMod t → ℝ) h +
    (if S.alpha h = -(1 / 2) then 1 else 0) with hydef
  have hval : ∀ k, realCirculant S.alpha y k =
      ((N : ℝ) - 1 / 2) * S.alpha (j - k) + (N : ℝ) / 2 - c k := by
    intro k
    have h1 := congrFun (S.realCirculant_alpha_single j) k
    simp only [realCirculant, column] at h1
    have h2 : ∑ a, S.alpha a * (if S.alpha (k + a) = -(1 / 2) then (1 : ℝ) else 0) =
        (N : ℝ) / 2 - c k := by
      rw [show ∑ a, S.alpha a * (if S.alpha (k + a) = -(1 / 2) then (1 : ℝ) else 0) =
          ∑ q, S.alpha (q - k) * (if S.alpha q = -(1 / 2) then (1 : ℝ) else 0) from
        Fintype.sum_equiv (Equiv.addLeft k) _ _ fun a ↦ by simp]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter, ← hVm]
      have hterm : ∀ q ∈ Vm, S.alpha (q - k) =
          1 / 2 - (if S.alpha (q - k) = -(1 / 2) then 1 else 0) := by
        intro q _
        rcases hhalf (q - k) with h | h
        · rw [ite_eq_right (by rw [h]; norm_num), h]
          ring
        · rw [ite_eq_left h, h]
          ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← hN, Finset.sum_boole]
      simp only [hcdef]
      ring
    simp only [realCirculant] at h2 ⊢
    rw [show ∑ a, S.alpha a * y (k + a) =
        ((N : ℝ) - 1 / 2) * ∑ a, S.alpha a * (Pi.single j 1 : ZMod t → ℝ) (k + a) +
          ∑ a, S.alpha a * (if S.alpha (k + a) = -(1 / 2) then (1 : ℝ) else 0) by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [hydef]; ring, h1, h2]
    ring
  have hne : ∀ k, realCirculant S.alpha y k ≠ 0 := by
    intro k h0
    rw [hval] at h0
    rcases hhalf (j - k) with h | h <;> rw [h] at h0
    · have h' : ((4 * N : ℕ) : ℝ) = ((4 * c k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h'' : 4 * N = 4 * c k + 1 := by exact_mod_cast h'
      omega
    · have h' : ((1 : ℕ) : ℝ) = ((4 * c k : ℕ) : ℝ) := by push_cast; linarith
      have h'' : 1 = 4 * c k := by exact_mod_cast h'
      omega
  have hy : ∀ h, 0 ≤ y h := by
    intro h
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
    simp only [hydef, Pi.single_apply]
    split_ifs <;> nlinarith
  have hfs := S.one_le_sum_sign_of_forall_alpha_ne_zero hfull y hy hne
  set Neg := Finset.univ.filter fun k ↦ realCirculant S.alpha y k < 0 with hNegdef
  have hsgn : ∑ k, (SignType.sign (realCirculant S.alpha y k) : ℤ) = t - 2 * Neg.card := by
    rw [hNegdef, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    have : (t : ℤ) = ∑ _k : ZMod t, (1 : ℤ) := by simp [ZMod.card]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_or_gt_of_ne (hne k) with h | h
    · rw [sign_neg h]
      simp [h]
    · rw [sign_pos h]
      simp [not_lt.mpr h.le]
  rw [hsgn] at hfs
  -- `0` and `j - V⁻` are negative coordinates
  have hneg0 : realCirculant S.alpha y 0 < 0 := by
    rw [hval, sub_zero, hj]
    have hc0 : c 0 = N := by
      simp only [hcdef, sub_zero]
      rw [Finset.filter_true_of_mem fun q hq ↦ (Finset.mem_filter.mp hq).2]
    rw [hc0]
    linarith
  have hnegk : ∀ q ∈ Vm, realCirculant S.alpha y (j - q) < 0 := by
    intro q hq
    rw [hval, sub_sub_cancel, (Finset.mem_filter.mp hq).2]
    obtain ⟨q', hq'1, hq'2⟩ := hno (j - q)
    have hc1 : 1 ≤ c (j - q) :=
      Finset.card_pos.mpr ⟨q', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hq'1⟩, hq'2⟩⟩
    have hc1' : (1 : ℝ) ≤ c (j - q) := by exact_mod_cast hc1
    linarith
  have hsub : insert 0 (Vm.image fun q ↦ j - q) ⊆ Neg := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneg0⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnegk q hq⟩
  have h0notin : (0 : ZMod t) ∉ Vm.image fun q ↦ j - q := by
    intro h0
    obtain ⟨q, hq, hq0⟩ := Finset.mem_image.mp h0
    have : q = j := by rw [← sub_eq_zero, ← neg_sub, hq0, neg_zero]
    rw [this] at hq
    have := (Finset.mem_filter.mp hq).2
    rw [hj] at this
    norm_num at this
  have hcardNeg : N + 1 ≤ Neg.card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_insert_of_notMem h0notin,
      Finset.card_image_of_injective _ fun a b h ↦ sub_right_inj.mp h] at this
  have : (2 * N + 1 : ℤ) = t := by exact_mod_cast ht
  omega

/-- **Two rows of `Γ⁻¹` add up to a unit vector** (write-up: proof of `lem:twoshifts`,
last paragraph, circulants.tex): if all `α_k = ±1/2` and `V⁻ ∩ (k + V⁻) = ∅`, then
there is `q₀` (the element outside `V⁻ ∪ (k + V⁻)`) with
`α_q + α_{q-k} = [q = q₀]` for all `q`. -/
theorem exists_alpha_add_alpha_sub_eq_ite
    (hhalf : ∀ k, S.alpha k = 1 / 2 ∨ S.alpha k = -(1 / 2)) (k : ZMod t)
    (hk : ∀ q, ¬ (S.alpha q = -(1 / 2) ∧ S.alpha (q - k) = -(1 / 2))) :
    ∃ q₀ : ZMod t, ∀ q, S.alpha q + S.alpha (q - k) = if q = q₀ then 1 else 0 := by
  classical
  set A := Finset.univ.filter fun q ↦ S.alpha q = -(1 / 2) with hA
  set B := Finset.univ.filter fun q ↦ S.alpha (q - k) = -(1 / 2) with hB
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun q _ h1 h2 ↦ hk q ⟨h1, h2⟩
  have hBc : B.card = A.card := by
    refine Finset.card_nbij' (fun q ↦ q - k) (fun q ↦ q + k) ?_ ?_ ?_ ?_
    · intro q hq
      simpa [hA, hB] using hq
    · intro q hq
      simpa [hA, hB] using hq
    · intro q _
      simp
    · intro q _
      simp
  have ht := S.two_mul_coordMult_neg_half_add_one hhalf
  have hAc : coordMult S.alpha (-(1 / 2)) = A.card := rfl
  have hcompl : (A ∪ B)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hAB, hBc, ZMod.card]
    omega
  obtain ⟨q₀, hq₀⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨q₀, fun q ↦ ?_⟩
  by_cases hq : q = q₀
  · subst hq
    have hmem : q ∈ (A ∪ B)ᶜ := by
      rw [hq₀]
      exact Finset.mem_singleton_self _
    rw [Finset.mem_compl, Finset.mem_union, not_or] at hmem
    have h1 : S.alpha q = 1 / 2 := (hhalf q).resolve_right fun h ↦
      hmem.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have h2 : S.alpha (q - k) = 1 / 2 := (hhalf _).resolve_right fun h ↦
      hmem.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [h1, h2, ite_eq_left rfl]
    norm_num
  · have hmem : q ∈ A ∪ B := by
      by_contra hn
      have hc : q ∈ (A ∪ B)ᶜ := Finset.mem_compl.mpr hn
      rw [hq₀, Finset.mem_singleton] at hc
      exact hq hc
    rw [ite_eq_right hq]
    rcases Finset.mem_union.mp hmem with hqA | hqB
    · have h1 : S.alpha q = -(1 / 2) := (Finset.mem_filter.mp hqA).2
      have h2 : S.alpha (q - k) = 1 / 2 := (hhalf _).resolve_right fun h ↦ hk q ⟨h1, h⟩
      rw [h1, h2]
      norm_num
    · have h2 : S.alpha (q - k) = -(1 / 2) := (Finset.mem_filter.mp hqB).2
      have h1 : S.alpha q = 1 / 2 := (hhalf _).resolve_right fun h ↦ hk q ⟨h, h2⟩
      rw [h1, h2]
      norm_num

/-- **From rows of `Γ⁻¹` to `Γ`** (write-up: proof of `lem:twoshifts`, last display,
circulants.tex): if `α_q + α_{q-k} = [q = q₀]` for all `q`, then
`(Γ⁻¹ x)_0 + (Γ⁻¹ x)_k = x_{q₀}`, hence `w_0 + w_k = (Γ w)_{q₀}` and
`Γ = S^{-q₀} + S^{k-q₀}`. -/
theorem circulant_eq_shift_add_shift_of_alpha (k q₀ : ZMod t)
    (h : ∀ q, S.alpha q + S.alpha (q - k) = if q = q₀ then 1 else 0) :
    ∀ x : ZMod t → ℝ, circulant S.c x = shift (-q₀) x + shift (k - q₀) x := by
  classical
  have hrow : ∀ x : ZMod t → ℝ, realCirculant S.alpha x 0 + realCirculant S.alpha x k = x q₀ := by
    intro x
    unfold realCirculant
    have h2 : ∑ a, S.alpha a * x (k + a) = ∑ q, S.alpha (q - k) * x q :=
      Fintype.sum_equiv (Equiv.addLeft k) _ _ fun a ↦ by simp
    rw [h2, Finset.sum_congr rfl fun a _ ↦ by rw [zero_add], ← Finset.sum_add_distrib]
    simp only [← add_mul, h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hw : ∀ w : ZMod t → ℝ, circulant S.c w q₀ = w 0 + w k := by
    intro w
    have := hrow (circulant S.c w)
    rw [S.alpha_left_inv] at this
    exact this.symm
  intro x
  funext g
  have hshift : circulant S.c (shift (g - q₀) x) = shift (g - q₀) (circulant S.c x) := by
    rw [circulant_eq_realCirculant, circulant_eq_realCirculant, realCirculant_shift]
  have h := hw (shift (g - q₀) x)
  rw [hshift] at h
  simp only [shift, Pi.add_apply] at h ⊢
  rw [show q₀ + (g - q₀) = g by abel] at h
  rw [h]
  congr 1 <;> congr 1 <;> abel

/-- **Two shifts** (write-up: `lem:twoshifts`, circulants.tex).  If `α_k ∈ {1/2, -1/2}`
for all `k`, then `Γ = S^a + S^b` for some `a, b`. -/
theorem exists_shift_add_shift_of_alpha_eq_half
    (hhalf : ∀ k, S.alpha k = 1 / 2 ∨ S.alpha k = -(1 / 2)) :
    ∃ a b : ZMod t, ∀ x : ZMod t → ℝ, circulant S.c x = shift a x + shift b x := by
  obtain ⟨k, hk⟩ := S.exists_disjoint_neg_half_translate hhalf
  obtain ⟨q₀, hq₀⟩ := S.exists_alpha_add_alpha_sub_eq_ite hhalf k hk
  exact ⟨-q₀, k - q₀, S.circulant_eq_shift_add_shift_of_alpha k q₀ hq₀⟩

end InvertibleCirculantSetting

end DembowskiOstrom
