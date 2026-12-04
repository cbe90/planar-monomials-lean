module

public import Mathlib.Basic.Sign.Basic
public import DembowskiOstrom.Circulants.Setting
public import DembowskiOstrom.Circulants.Sawtooth

@[expose] public section

/-!
# The coefficients of the inverse

Write-up: `circulants.tex`, Section "The coefficients of the inverse", label
`lem:inversemultiset`: the nonzero coefficients of `Γ⁻¹` consist of one `1/2` and of
pairs of opposite numbers.

The proof is split into:
1. `InvertibleCirculantSetting.sum_sawtooth_column_mem_Icc`: the sandwich
   `eq:sandwich` (the analytic step, testing `eq:test` at `x = 𝟏/2 ± u v - ε 𝟏` with
   `v = Γ⁻¹ e_j`);
2. `eq_sawtooth_half_of_mem_Icc`: an elementary identification of the sum with
   `ψ(u/2)`;
3. `InvertibleCirculantSetting.sum_sawtooth_column`: `∑_g ψ(u v_g) = ψ(u/2)`;
4. the main assertion via `lem:multiset`(b), and the consequences (a)–(c).

Signs `sgn` are `(SignType.sign x : ℤ)`.
-/

namespace DembowskiOstrom

/-- **Identifying the sandwiched sum** (write-up: proof of `lem:inversemultiset`, the
paragraph after `eq:sandwich`, circulants.tex).  If `u ∉ ℤ`, `w ≡ u/2 (mod 1)` and
`{u} - 1 ≤ w ≤ {u}`, then `w = ψ(u/2)`. -/
theorem eq_sawtooth_half_of_mem_Icc (u w : ℝ) (hu : ∀ m : ℤ, u ≠ m)
    (hw : ∃ m : ℤ, w - u / 2 = m) (h₁ : Int.fract u - 1 ≤ w) (h₂ : w ≤ Int.fract u) :
    w = sawtooth (u / 2) := by
  obtain ⟨m, hm⟩ := hw
  obtain ⟨k, hk⟩ := exists_int_sawtooth_sub (u / 2)
  have hfl := Int.self_sub_fract u
  have hf0 : 0 < Int.fract u := by
    refine lt_of_le_of_ne (Int.fract_nonneg u) fun h ↦ hu ⌊u⌋ ?_
    rw [← h, sub_zero] at hfl
    exact hfl
  have hf1 := Int.fract_lt_one u
  have hlo := neg_half_le_sawtooth (u / 2)
  have hhi := sawtooth_lt_half (u / 2)
  have hK : 2 * sawtooth (u / 2) - Int.fract u = ((2 * k + ⌊u⌋ : ℤ) : ℝ) := by
    push_cast
    linarith
  have hK1 : ((2 * k + ⌊u⌋ : ℤ) : ℝ) < 1 := by linarith
  have hK2 : (-2 : ℝ) < ((2 * k + ⌊u⌋ : ℤ) : ℝ) := by linarith
  have hK1' : 2 * k + ⌊u⌋ < 1 := by exact_mod_cast hK1
  have hK2' : -2 < 2 * k + ⌊u⌋ := by exact_mod_cast hK2
  have hψ : Int.fract u - 1 < sawtooth (u / 2) ∧ sawtooth (u / 2) < Int.fract u := by
    rcases (show 2 * k + ⌊u⌋ = -1 ∨ 2 * k + ⌊u⌋ = 0 by omega) with h | h <;>
      rw [h] at hK <;> push_cast at hK <;> constructor <;> linarith
  have hN : w - sawtooth (u / 2) = ((m - k : ℤ) : ℝ) := by
    push_cast
    linarith
  have hN1 : ((m - k : ℤ) : ℝ) < 1 := by linarith [hψ.1]
  have hN2 : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by linarith [hψ.2]
  have hN1' : m - k < 1 := by exact_mod_cast hN1
  have hN2' : -1 < m - k := by exact_mod_cast hN2
  have h0 : m - k = 0 := by omega
  rw [h0, Int.cast_zero] at hN
  linarith

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- **Columns have the multiplicities of `α`** (write-up: first lines of the proof of
`lem:inversemultiset`, circulants.tex): `n_β(Γ⁻¹ e_j) = n_β(α)`. -/
theorem coordMult_column (j : ZMod t) (β : ℝ) :
    coordMult (S.column j) β = coordMult S.alpha β := by
  unfold coordMult column
  refine Finset.card_nbij' (fun g ↦ j - g) (fun k ↦ j - k) ?_ ?_ ?_ ?_
  · intro g hg
    simpa using hg
  · intro k hk
    simpa using hk
  · intro g _
    exact sub_sub_cancel j g
  · intro k _
    exact sub_sub_cancel j k

/-- **The sandwich inequality** (write-up: `eq:sandwich` in the proof of
`lem:inversemultiset`, circulants.tex).  For `u ∉ ℤ` such that no `u (Γ⁻¹ e_j)_g` lies
in `ℤ + 1/2`: `{u} - 1 ≤ ∑_g ψ(u (Γ⁻¹ e_j)_g) ≤ {u}`. -/
theorem sum_sawtooth_column_mem_Icc (j : ZMod t) (u : ℝ) (hu : ∀ m : ℤ, u ≠ m)
    (hu' : ∀ g, ¬ IsHalfInteger (u * S.column j g)) :
    Int.fract u - 1 ≤ ∑ g, sawtooth (u * S.column j g) ∧
      ∑ g, sawtooth (u * S.column j g) ≤ Int.fract u := by
  classical
  have hΓv : circulant S.c (S.column j) = Pi.single j 1 := by
    rw [← S.realCirculant_alpha_single]
    exact S.alpha_right_inv _
  have hfu : Int.fract u ≠ 0 := by
    intro h
    have hfl := Int.self_sub_fract u
    rw [h, sub_zero] at hfl
    exact hu ⌊u⌋ hfl
  have key : ∀ θ : ℝ, (θ = 1 ∨ θ = -1) →
      0 ≤ ∑ g, sawtooth (θ * (u * S.column j g)) + Int.fract (-(θ * u)) := by
    intro θ hθ
    have hnh : ∀ g, ¬ IsHalfInteger (θ * (u * S.column j g)) := by
      intro g
      rcases hθ with rfl | rfl
      · rw [one_mul]
        exact hu' g
      · rw [neg_one_mul, isHalfInteger_neg_iff]
        exact hu' g
    have hΓw : circulant S.c (fun g ↦ θ * (u * S.column j g)) =
        fun g ↦ θ * u * (Pi.single j 1 : ZMod t → ℝ) g := by
      have := circulant_const_mul S.c (θ * u) (S.column j)
      simp only [mul_assoc] at this ⊢
      rw [this, hΓv]
    have h := S.le_sum_of_half_add_sub_mul (fun g ↦ θ * (u * S.column j g)) (fun _ ↦ 1)
      (fun g ↦ Int.fract (1 / 2 + θ * (u * S.column j g)))
      (fun g ↦ Or.inl ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h ↦
        hnh g (isHalfInteger_iff_fract_eq_zero.mpr h.symm), rfl⟩)
      (fun g ↦ Or.inr (by rw [S.circulant_one]; norm_num))
    rw [hΓw] at h
    have hs : ∑ g, Int.fract (-(θ * u * (Pi.single j 1 : ZMod t → ℝ) g)) =
        Int.fract (-(θ * u)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro g _ hg
        simp [hg]
      · simp
    rw [hs] at h
    simp only [fract_half_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul] at h
    linarith
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  simp only [one_mul] at h1
  simp only [neg_one_mul, neg_neg] at h2
  rw [Finset.sum_congr rfl fun g _ ↦ sawtooth_neg (hu' g), Finset.sum_neg_distrib] at h2
  rw [Int.fract_neg hfu] at h1
  constructor <;> linarith

/-- **Sawtooth sums over a column** (write-up: display before the end of the first
paragraph of the proof of `lem:inversemultiset`, circulants.tex).  For `u` as in
`sum_sawtooth_column_mem_Icc`: `∑_g ψ(u (Γ⁻¹ e_j)_g) = ψ(u/2)`. -/
theorem sum_sawtooth_column (j : ZMod t) (u : ℝ) (hu : ∀ m : ℤ, u ≠ m)
    (hu' : ∀ g, ¬ IsHalfInteger (u * S.column j g)) :
    ∑ g, sawtooth (u * S.column j g) = sawtooth (u / 2) := by
  obtain ⟨h1, h2⟩ := S.sum_sawtooth_column_mem_Icc j u hu hu'
  refine eq_sawtooth_half_of_mem_Icc u _ hu ?_ h1 h2
  choose m hm using fun g ↦ exists_int_sawtooth_sub (u * S.column j g)
  refine ⟨∑ g, m g, ?_⟩
  have hsumv : ∑ g, S.column j g = 1 / 2 := by
    unfold column
    rw [← S.sum_alpha]
    exact Fintype.sum_equiv (Equiv.subLeft j) _ _ fun g ↦ rfl
  push_cast
  rw [← Finset.sum_congr rfl fun g _ ↦ hm g, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumv]
  ring

/-- The exceptional set `E = ℤ ∪ {u : ∃ g, u (Γ⁻¹ e_j)_g ∈ ℤ + 1/2}` of the proof of
`lem:inversemultiset` (write-up, circulants.tex): it is countable. -/
theorem countable_exceptional (j : ZMod t) :
    (Set.range (Int.cast : ℤ → ℝ) ∪ {u : ℝ | ∃ g, IsHalfInteger (u * S.column j g)}).Countable :=
  (Set.countable_range _).union (countable_setOf_isHalfInteger_mul _)

/-- `∑_g ψ(u (Γ⁻¹ e_j)_g) = ψ(u/2)` outside the exceptional set. -/
theorem sum_sawtooth_column_of_notMem (j : ZMod t) :
    ∀ u ∉ Set.range (Int.cast : ℤ → ℝ) ∪ {u : ℝ | ∃ g, IsHalfInteger (u * S.column j g)},
      ∑ g, sawtooth (u * S.column j g) = sawtooth (u / 2) :=
  fun u hu ↦ S.sum_sawtooth_column j u (fun m hm ↦ hu (Or.inl ⟨m, hm.symm⟩))
    fun g hg ↦ hu (Or.inr ⟨g, hg⟩)

/-- **Multiplicity of `1/2` in `α`** (write-up: `lem:inversemultiset`, first assertion,
circulants.tex): `n_{1/2}(α) = n_{-1/2}(α) + 1`. -/
theorem coordMult_alpha_half :
    coordMult S.alpha (1 / 2) = coordMult S.alpha (-(1 / 2)) + 1 := by
  have h := coordMult_half_of_sum_sawtooth_eq (S.column 0) _ (S.countable_exceptional 0)
    (S.sum_sawtooth_column_of_notMem 0)
  rwa [S.coordMult_column, S.coordMult_column] at h

/-- **Other multiplicities in `α`** (write-up: `lem:inversemultiset`, first assertion,
circulants.tex): `n_β(α) = n_{-β}(α)` for `β > 0`, `β ≠ 1/2`. -/
theorem coordMult_alpha_neg (β : ℝ) (hβ : 0 < β) (hβ' : β ≠ 1 / 2) :
    coordMult S.alpha β = coordMult S.alpha (-β) := by
  have h := coordMult_eq_coordMult_neg_of_sum_sawtooth_eq (S.column 0) _
    (S.countable_exceptional 0) (S.sum_sawtooth_column_of_notMem 0) β hβ hβ'
  rwa [S.coordMult_column, S.coordMult_column] at h

/-- `1/2` is the absolute value of some coefficient `α_k`. -/
theorem half_mem_posAbsValues : (1 / 2 : ℝ) ∈ posAbsValues S.alpha := by
  have h := S.coordMult_alpha_half
  obtain ⟨k, hk⟩ : ∃ k, S.alpha k = 1 / 2 := by
    by_contra hno
    simp only [not_exists] at hno
    have : coordMult S.alpha (1 / 2) = 0 :=
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ hno k)
    omega
  simp only [posAbsValues, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨⟨k, by rw [hk]; norm_num⟩, by norm_num⟩

/-- **Sums over the coefficients via `lem:inversemultiset`** (write-up: proof of
`lem:inversemultiset`(a)–(c), circulants.tex): the coefficients consist of
`n_0(α)` zeros, one `1/2`, and pairs `±β`:
`∑_k F(α_k) = n_0 F(0) + ∑_{β > 0} n_{-β} (F(β) + F(-β)) + F(1/2)`. -/
theorem sum_comp_alpha {M : Type*} [AddCommMonoid M] (F : ℝ → M) :
    ∑ k, F (S.alpha k) = coordMult S.alpha 0 • F 0 +
      (∑ β ∈ posAbsValues S.alpha, coordMult S.alpha (-β) • (F β + F (-β)) + F (1 / 2)) := by
  rw [sum_comp_eq_sum_posAbsValues]
  congr 1
  have hhalf := S.half_mem_posAbsValues
  rw [← Finset.add_sum_erase _ _ hhalf, ← Finset.add_sum_erase _ _ hhalf,
    S.coordMult_alpha_half, add_smul, one_smul, smul_add]
  have hrest : ∀ β ∈ (posAbsValues S.alpha).erase (1 / 2),
      coordMult S.alpha β • F β + coordMult S.alpha (-β) • F (-β) =
        coordMult S.alpha (-β) • (F β + F (-β)) := by
    intro β hβ
    obtain ⟨hne, hβP⟩ := Finset.mem_erase.mp hβ
    rw [S.coordMult_alpha_neg β (Finset.mem_filter.mp hβP).2 hne, smul_add]
  rw [Finset.sum_congr rfl hrest]
  abel

/-- **`s` is odd** (write-up: `lem:inversemultiset`(a), circulants.tex). -/
theorem odd_invSupportCard : Odd S.invSupportCard := by
  unfold invSupportCard invSupport
  rw [Finset.card_filter]
  rw [S.sum_comp_alpha (fun x ↦ if x ≠ 0 then 1 else 0)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, smul_zero, zero_add]
  rw [Finset.sum_congr rfl fun β hβ ↦ by
    have hβpos : 0 < β := (Finset.mem_filter.mp hβ).2
    rw [ite_eq_left hβpos.ne', ite_eq_left (neg_ne_zero.mpr hβpos.ne'), smul_eq_mul,
      ← two_mul, mul_comm, mul_assoc], ← Finset.mul_sum, ite_eq_left (by norm_num)]
  exact odd_two_mul_add_one _

/-- **Sign sum of `α`** (write-up: `lem:inversemultiset`(b), circulants.tex):
`∑_{k ∈ V} sgn(α_k) = 1`. -/
theorem sum_sign_alpha : ∑ k ∈ S.invSupport, (SignType.sign (S.alpha k) : ℤ) = 1 := by
  unfold invSupport
  rw [Finset.sum_filter_of_ne fun k _ h ↦ by
    intro h0
    rw [h0, sign_zero, SignType.coe_zero] at h
    exact h rfl]
  rw [S.sum_comp_alpha (fun x ↦ (SignType.sign x : ℤ)), sign_zero, SignType.coe_zero, smul_zero,
    zero_add, Finset.sum_eq_zero fun β hβ ↦ by
      have hβpos : 0 < β := (Finset.mem_filter.mp hβ).2
      rw [sign_pos hβpos, sign_neg (neg_neg_of_pos hβpos), SignType.coe_one,
        SignType.coe_neg_one, add_neg_cancel, smul_zero], zero_add,
    sign_pos (by norm_num : (0 : ℝ) < 1 / 2), SignType.coe_one]

/-- **Half-integral coefficients are odd in number** (write-up:
`lem:inversemultiset`(c), circulants.tex): `#{k : α_k ∈ ℤ + 1/2}` is odd. -/
theorem odd_card_halfIntCoords_alpha : Odd (halfIntCoords S.alpha).card := by
  classical
  have h0 : ¬ IsHalfInteger 0 := by
    rintro ⟨m, hm⟩
    have h2 : ((2 * m + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
    have h3 : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  have hhalf : IsHalfInteger (1 / 2) := ⟨0, by norm_num⟩
  unfold halfIntCoords
  rw [Finset.card_filter, S.sum_comp_alpha (fun x ↦ if IsHalfInteger x then 1 else 0)]
  simp only [h0, hhalf, ↓reduceIte, smul_zero, zero_add, isHalfInteger_neg_iff]
  rw [Finset.sum_congr rfl fun β _ ↦ by rw [smul_eq_mul, ← two_mul, mul_left_comm],
    ← Finset.mul_sum]
  exact odd_two_mul_add_one _

end InvertibleCirculantSetting

end DembowskiOstrom
