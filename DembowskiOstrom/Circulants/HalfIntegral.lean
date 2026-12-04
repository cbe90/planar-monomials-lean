module

public import Mathlib.Data.Fintype.Perm
public import DembowskiOstrom.Circulants.InverseCoeff
public import DembowskiOstrom.Circulants.SignIneq

@[expose] public section

/-!
# Orderings, leading signs and half-integrality

Write-up: `circulants.tex`, Section "Half-integrality and the support of the inverse",
labels `def:ordering`, `lem:halfintegral`, `eq:leadingsign`, `eq:oddsum`.

An ordering of `ℤ/tℤ` (`def:ordering`) is a bijection onto `{1, …, t}`; here it is an
equivalence `π : ZMod t ≃ Fin t`, with values in `{0, …, t-1}` (only the relative
order matters).  `S.leadingIndex π g = τ_π(g)` is the element of `g + V` at which `π`
is largest, and `S.leadingSign π g = σ_π(g) = sgn(α_{τ_π(g) - g})`.

The proof of `lem:halfintegral` is split into:
1. `exists_pos_sign_eq_leadingSign` (`eq:leadingsign`);
2. `one_le_sum_leadingSign_halfIntCoords` (`eq:oddsum`, uses `lem:signineq` and
   `lem:inversemultiset`(c));
3. the averaging over all `t!` orderings: `invSupportCard_mul_card_leadingIndex_eq`,
   `invSupportCard_mul_sum_leadingSign` (uses `lem:inversemultiset`(b));
4. `halfIntCoords_column` (`Ω(Γ⁻¹ e_j) = j - V`), then parts (a) and (b).
-/

namespace DembowskiOstrom

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- The leading index `τ_π(g)`: the element of `g + V` at which the ordering `π` takes
its largest value (write-up: `def:ordering`, circulants.tex).  Defined as
`π⁻¹(max_{k ∈ V} π(g + k))`; when `V = ∅` (which does not happen, see
`odd_invSupportCard`) the value is meaningless. -/
noncomputable def leadingIndex (π : ZMod t ≃ Fin t) (g : ZMod t) : ZMod t :=
  π.symm (S.invSupport.sup fun k => π (g + k))

/-- The leading sign `σ_π(g) = sgn(α_{τ_π(g) - g}) ∈ {1, -1}` (write-up:
`def:ordering`, circulants.tex). -/
noncomputable def leadingSign (π : ZMod t ≃ Fin t) (g : ZMod t) : ℤ :=
  SignType.sign (S.alpha (S.leadingIndex π g - g))

/-- `V ≠ ∅` (from `lem:inversemultiset`(a): `s` is odd). -/
theorem invSupport_nonempty : S.invSupport.Nonempty := by
  rw [← Finset.card_pos]
  obtain ⟨k, hk⟩ := S.odd_invSupportCard
  unfold invSupportCard at hk
  omega

/-- The number of orderings is `t!`. -/
theorem card_orderings : Fintype.card (ZMod t ≃ Fin t) = t.factorial := by
  rw [Fintype.card_equiv (ZMod.finEquiv t).symm.toEquiv, ZMod.card]

/-- **The leading index lies in `g + V`** (write-up: `def:ordering`, circulants.tex). -/
theorem leadingIndex_sub_mem (π : ZMod t ≃ Fin t) (g : ZMod t) :
    S.leadingIndex π g - g ∈ S.invSupport := by
  obtain ⟨k, hk, hsup⟩ :=
    Finset.exists_mem_eq_sup S.invSupport S.invSupport_nonempty fun k ↦ π (g + k)
  unfold leadingIndex
  rw [hsup, Equiv.symm_apply_apply, add_sub_cancel_left]
  exact hk

/-- **The leading index maximises `π` on `g + V`** (write-up: `def:ordering`,
circulants.tex). -/
theorem le_leadingIndex (π : ZMod t ≃ Fin t) (g k : ZMod t) (hk : k ∈ S.invSupport) :
    π (g + k) ≤ π (S.leadingIndex π g) := by
  unfold leadingIndex
  rw [Equiv.apply_symm_apply]
  exact Finset.le_sup (f := fun k ↦ π (g + k)) hk

/-- **Characterisation of the leading index** (write-up: `def:ordering`,
circulants.tex): `τ_π(g)` is the element `x ∈ g + V` with `π(x)` maximal. -/
theorem leadingIndex_eq_iff (π : ZMod t ≃ Fin t) (g x : ZMod t) :
    S.leadingIndex π g = x ↔
      x - g ∈ S.invSupport ∧ ∀ k ∈ S.invSupport, π (g + k) ≤ π x := by
  constructor
  · rintro rfl
    exact ⟨S.leadingIndex_sub_mem π g, fun k hk ↦ S.le_leadingIndex π g k hk⟩
  · rintro ⟨hx, hmax⟩
    apply π.injective
    apply le_antisymm
    · have := hmax _ (S.leadingIndex_sub_mem π g)
      rwa [show g + (S.leadingIndex π g - g) = S.leadingIndex π g by abel] at this
    · have := S.le_leadingIndex π g _ hx
      rwa [show g + (x - g) = x by abel] at this

/-- **Leading signs are `±1`** (write-up: `def:ordering`, circulants.tex). -/
theorem leadingSign_eq_one_or_eq_neg_one (π : ZMod t ≃ Fin t) (g : ZMod t) :
    S.leadingSign π g = 1 ∨ S.leadingSign π g = -1 := by
  unfold leadingSign
  rcases lt_or_gt_of_ne (S.mem_invSupport.mp (S.leadingIndex_sub_mem π g)) with h | h
  · right
    rw [sign_neg h]
    rfl
  · left
    rw [sign_pos h]
    rfl

/-- A perturbation smaller than `|x|` does not change the sign of `x`. -/
theorem sign_add_of_abs_lt {x r : ℝ} (h : |r| < |x|) :
    SignType.sign (x + r) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [abs_of_neg hx] at h
    rw [sign_neg hx, sign_neg (by linarith [le_abs_self r])]
  · rw [hx, abs_zero] at h
    exact absurd h (not_lt.mpr (abs_nonneg r))
  · rw [abs_of_pos hx] at h
    rw [sign_pos hx, sign_pos (by linarith [neg_abs_le r])]

/-- **Rapidly increasing test vectors** (write-up: `eq:leadingsign` in the proof of
`lem:halfintegral`, circulants.tex).  For every ordering `π` there is a vector `y > 0`
(namely `y_h = ϱ^{π(h)}` with `ϱ = 1 + max|α_k| / min_{k ∈ V}|α_k|`) such that
`sgn((Γ⁻¹ y)_g) = σ_π(g)` for all `g`. -/
theorem exists_pos_sign_eq_leadingSign (π : ZMod t ≃ Fin t) :
    ∃ y : ZMod t → ℝ, (∀ h, 0 < y h) ∧
      ∀ g, (SignType.sign (realCirculant S.alpha y g) : ℤ) = S.leadingSign π g := by
  classical
  obtain ⟨k₀, hk₀V, hk₀min⟩ :=
    S.invSupport.exists_min_image (fun k ↦ |S.alpha k|) S.invSupport_nonempty
  set m := |S.alpha k₀| with hmdef
  have hm : 0 < m := abs_pos.mpr (S.mem_invSupport.mp hk₀V)
  set A := ∑ k, |S.alpha k| with hAdef
  have hA : ∀ k, |S.alpha k| ≤ A := fun k ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (S.alpha i)) (Finset.mem_univ k)
  have hApos : 0 < A := lt_of_lt_of_le hm (hA k₀)
  set ϱ := 1 + A / m with hϱdef
  have hϱm : ϱ - 1 = A / m := by rw [hϱdef]; ring
  have hϱ1 : 1 < ϱ := by
    have : 0 < A / m := div_pos hApos hm
    linarith
  have hϱpos : 0 < ϱ := by linarith
  refine ⟨fun h ↦ ϱ ^ (π h : ℕ), fun h ↦ pow_pos hϱpos _, fun g ↦ ?_⟩
  set τ := S.leadingIndex π g with hτ
  set a₀ := τ - g with ha₀
  have ha₀V : a₀ ∈ S.invSupport := S.leadingIndex_sub_mem π g
  have hga₀ : g + a₀ = τ := by rw [ha₀]; abel
  set q : ℕ := (π τ : ℕ) with hq
  have hsplit : realCirculant S.alpha (fun h ↦ ϱ ^ (π h : ℕ)) g =
      S.alpha a₀ * ϱ ^ q + ∑ a ∈ Finset.univ.erase a₀, S.alpha a * ϱ ^ (π (g + a) : ℕ) := by
    unfold realCirculant
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀), hga₀]
  have hgeom : A * ∑ i ∈ Finset.range q, ϱ ^ i = m * (ϱ ^ q - 1) := by
    rw [geom_sum_eq hϱ1.ne', hϱm]
    field_simp
  have hrest : |∑ a ∈ Finset.univ.erase a₀, S.alpha a * ϱ ^ (π (g + a) : ℕ)| ≤
      A * ∑ i ∈ Finset.range q, ϱ ^ i := by
    calc |∑ a ∈ Finset.univ.erase a₀, S.alpha a * ϱ ^ (π (g + a) : ℕ)|
        ≤ ∑ a ∈ Finset.univ.erase a₀, |S.alpha a * ϱ ^ (π (g + a) : ℕ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a ∈ Finset.univ.erase a₀, |S.alpha a| * ϱ ^ (π (g + a) : ℕ) :=
          Finset.sum_congr rfl fun a _ ↦ by rw [abs_mul, abs_of_pos (pow_pos hϱpos _)]
      _ = ∑ a ∈ S.invSupport.erase a₀, |S.alpha a| * ϱ ^ (π (g + a) : ℕ) := by
          refine (Finset.sum_subset (Finset.erase_subset_erase _ (Finset.subset_univ _))
            fun a ha hna ↦ ?_).symm
          have hα : S.alpha a = 0 := by
            by_contra hα
            exact hna (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
              S.mem_invSupport.mpr hα⟩)
          rw [hα, abs_zero, zero_mul]
      _ ≤ ∑ a ∈ S.invSupport.erase a₀, A * ϱ ^ (π (g + a) : ℕ) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hA a) (pow_pos hϱpos _).le
      _ = A * ∑ a ∈ S.invSupport.erase a₀, ϱ ^ (π (g + a) : ℕ) := (Finset.mul_sum _ _ _).symm
      _ ≤ A * ∑ i ∈ Finset.range q, ϱ ^ i := by
          apply mul_le_mul_of_nonneg_left _ hApos.le
          rw [← Finset.sum_image (f := fun i ↦ ϱ ^ i) (g := fun a ↦ (π (g + a) : ℕ))
            fun a _ b _ h ↦ add_left_cancel (π.injective (Fin.ext h))]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ (pow_pos hϱpos i).le
          intro i hi
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨hne, haV⟩ := Finset.mem_erase.mp ha
          rw [Finset.mem_range]
          have hle := S.le_leadingIndex π g a haV
          have hne' : π (g + a) ≠ π τ := fun h ↦ hne (by
            have h' := π.injective h
            rw [← hga₀] at h'
            exact add_left_cancel h')
          exact Fin.lt_def.mp (lt_of_le_of_ne hle hne')
  have hmle : m ≤ |S.alpha a₀| := hk₀min a₀ ha₀V
  have hlt : |∑ a ∈ Finset.univ.erase a₀, S.alpha a * ϱ ^ (π (g + a) : ℕ)| <
      |S.alpha a₀ * ϱ ^ q| := by
    rw [abs_mul, abs_of_pos (pow_pos hϱpos q)]
    have hpq : 0 < ϱ ^ q := pow_pos hϱpos q
    calc _ ≤ A * ∑ i ∈ Finset.range q, ϱ ^ i := hrest
      _ = m * (ϱ ^ q - 1) := hgeom
      _ < m * ϱ ^ q := by nlinarith
      _ ≤ |S.alpha a₀| * ϱ ^ q := mul_le_mul_of_nonneg_right hmle hpq.le
  rw [hsplit, sign_add_of_abs_lt hlt, sign_mul, sign_pos (pow_pos hϱpos q), mul_one]
  rfl

/-- `|Ω(Γ⁻¹ e_j)| = |Ω(α)|`: the coordinates of a column are the `α_k` in another
order. -/
theorem card_halfIntCoords_column (j : ZMod t) :
    (halfIntCoords (S.column j)).card = (halfIntCoords S.alpha).card := by
  refine Finset.card_nbij' (fun g ↦ j - g) (fun k ↦ j - k) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_coe, mem_halfIntCoords, column] at hg ⊢
    exact hg
  · intro k hk
    simp only [Finset.mem_coe, mem_halfIntCoords, column] at hk ⊢
    rwa [sub_sub_cancel]
  · intro g _
    exact sub_sub_cancel j g
  · intro k _
    exact sub_sub_cancel j k

/-- **Leading signs on `Ω(Γ⁻¹ e_j)`** (write-up: `eq:oddsum` in the proof of
`lem:halfintegral`, circulants.tex): `∑_{g ∈ Ω(z)} σ_π(g) ≥ 1` for `z = Γ⁻¹ e_j` and
every ordering `π`. -/
theorem one_le_sum_leadingSign_halfIntCoords (π : ZMod t ≃ Fin t) (j : ZMod t) :
    1 ≤ ∑ g ∈ halfIntCoords (S.column j), S.leadingSign π g := by
  classical
  obtain ⟨y, hypos, hsign⟩ := S.exists_pos_sign_eq_leadingSign π
  have hΓ : circulant S.c (S.column j) = Pi.single j 1 := by
    rw [← S.realCirculant_alpha_single]
    exact S.alpha_right_inv _
  have hz : ∀ g, ∃ m : ℤ, circulant S.c (S.column j) g = m := by
    intro g
    rw [hΓ]
    by_cases hg : g = j
    · subst hg
      exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hg]⟩
  have hne : ∀ g ∈ halfIntCoords (S.column j), realCirculant S.alpha y g ≠ 0 := by
    intro g _ h0
    have := hsign g
    rw [h0, sign_zero] at this
    rcases S.leadingSign_eq_one_or_eq_neg_one π g with h | h <;> rw [h] at this <;>
      simp at this
  have hnn := S.sum_sign_nonneg (S.column j) hz y (fun h ↦ (hypos h).le) hne
  rw [Finset.sum_congr rfl fun g _ ↦ hsign g] at hnn
  have hodd : Odd (halfIntCoords (S.column j)).card := by
    rw [S.card_halfIntCoords_column]
    exact S.odd_card_halfIntCoords_alpha
  have hpar : ∑ g ∈ halfIntCoords (S.column j), S.leadingSign π g =
      ((halfIntCoords (S.column j)).card : ℤ) -
        2 * ∑ g ∈ halfIntCoords (S.column j), (if S.leadingSign π g = 1 then 0 else 1) := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rcases S.leadingSign_eq_one_or_eq_neg_one π g with h | h <;> simp [h]
  obtain ⟨k, hk⟩ := hodd
  rw [hpar, hk] at hnn ⊢
  push_cast at hnn ⊢
  omega

/-- **Transpositions move the leading index** (write-up: proof of `lem:halfintegral`,
averaging paragraph, circulants.tex): if `τ_π(g) = g + k` and `k' ∈ V`, then
`τ_{π ∘ (g+k g+k')}(g) = g + k'`. -/
theorem leadingIndex_swap_trans (g : ZMod t) {k k' : ZMod t} (hk' : k' ∈ S.invSupport)
    (π : ZMod t ≃ Fin t) (hπ : S.leadingIndex π g = g + k) :
    S.leadingIndex ((Equiv.swap (g + k) (g + k')).trans π) g = g + k' := by
  rw [S.leadingIndex_eq_iff] at hπ ⊢
  refine ⟨by rwa [add_sub_cancel_left], fun a ha ↦ ?_⟩
  simp only [Equiv.trans_apply, Equiv.swap_apply_right]
  rcases eq_or_ne (g + a) (g + k) with h1 | h1
  · rw [h1, Equiv.swap_apply_left]
    exact hπ.2 k' hk'
  · rcases eq_or_ne (g + a) (g + k') with h2 | h2
    · rw [h2, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      exact hπ.2 a ha

/-- **Every element of `g + V` leads equally often** (write-up: proof of
`lem:halfintegral`, averaging paragraph, circulants.tex): composition with the
transposition of `g + k` and `g + k'` is a bijection between the orderings with
`τ_π(g) = g + k` and those with `τ_π(g) = g + k'`. -/
theorem card_leadingIndex_eq (g : ZMod t) {k k' : ZMod t} (hk : k ∈ S.invSupport)
    (hk' : k' ∈ S.invSupport) :
    (Finset.univ.filter fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g = g + k).card =
      (Finset.univ.filter fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g = g + k').card := by
  refine Finset.card_nbij' (fun π ↦ (Equiv.swap (g + k) (g + k')).trans π)
    (fun π ↦ (Equiv.swap (g + k') (g + k)).trans π) ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    exact S.leadingIndex_swap_trans g hk' π hπ
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hπ ⊢
    exact S.leadingIndex_swap_trans g hk π hπ
  · intro π _
    ext x
    simp only [Equiv.trans_apply]
    rw [Equiv.swap_comm (g + k') (g + k), Equiv.swap_apply_self]
  · intro π _
    ext x
    simp only [Equiv.trans_apply]
    rw [Equiv.swap_comm (g + k) (g + k'), Equiv.swap_apply_self]

/-- **Each element of `g + V` leads equally often** (write-up: proof of
`lem:halfintegral`, averaging paragraph, circulants.tex): for `k ∈ V`, exactly `t!/s`
orderings `π` have `τ_π(g) = g + k`. -/
theorem invSupportCard_mul_card_leadingIndex_eq (g k : ZMod t) (hk : k ∈ S.invSupport) :
    S.invSupportCard *
        (Finset.univ.filter fun π : ZMod t ≃ Fin t => S.leadingIndex π g = g + k).card =
      t.factorial := by
  classical
  have hfib : (Finset.univ : Finset (ZMod t ≃ Fin t)).card =
      ∑ k' ∈ S.invSupport,
        (Finset.univ.filter fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g - g = k').card :=
    Finset.card_eq_sum_card_fiberwise fun π _ ↦ Finset.mem_coe.mpr (S.leadingIndex_sub_mem π g)
  have hconst : ∀ k' ∈ S.invSupport,
      (Finset.univ.filter fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g - g = k').card =
        (Finset.univ.filter fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g = g + k).card := by
    intro k' hk'
    rw [← S.card_leadingIndex_eq g hk' hk]
    congr 1
    ext π
    simp [sub_eq_iff_eq_add']
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ,
    card_orderings] at hfib
  unfold invSupportCard
  exact hfib.symm

/-- **Average of a leading sign** (write-up: proof of `lem:halfintegral`, averaging
paragraph, circulants.tex): `∑_π σ_π(g) = t!/s`, written as `s · ∑_π σ_π(g) = t!`. -/
theorem invSupportCard_mul_sum_leadingSign (g : ZMod t) :
    (S.invSupportCard : ℤ) * ∑ π : ZMod t ≃ Fin t, S.leadingSign π g = t.factorial := by
  classical
  have hfib : ∑ π : ZMod t ≃ Fin t, S.leadingSign π g =
      ∑ k ∈ S.invSupport, ∑ π ∈ Finset.univ.filter
        (fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g - g = k), S.leadingSign π g :=
    (Finset.sum_fiberwise_of_maps_to (fun π _ ↦ S.leadingIndex_sub_mem π g) _).symm
  have hterm : ∀ k ∈ S.invSupport, ∑ π ∈ Finset.univ.filter
      (fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g - g = k), S.leadingSign π g =
      ((Finset.univ.filter fun π : ZMod t ≃ Fin t ↦ S.leadingIndex π g = g + k).card : ℤ) *
        (SignType.sign (S.alpha k) : ℤ) := by
    intro k _
    rw [Finset.sum_congr rfl fun π hπ ↦ by
      unfold leadingSign
      rw [(Finset.mem_filter.mp hπ).2], Finset.sum_const, nsmul_eq_mul]
    congr 3
    ext π
    simp [sub_eq_iff_eq_add']
  rw [hfib, Finset.sum_congr rfl hterm, Finset.mul_sum,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← mul_assoc, ← Nat.cast_mul, S.invSupportCard_mul_card_leadingIndex_eq g k hk],
    ← Finset.mul_sum, S.sum_sign_alpha, mul_one]

/-- **Averaging `eq:oddsum`** (write-up: proof of `lem:halfintegral`, averaging
paragraph, circulants.tex): `s · ∑_π ∑_{g ∈ Ω} σ_π(g) = |Ω| · t!` for every
`Ω ⊆ ℤ/tℤ`. -/
theorem invSupportCard_mul_sum_sum_leadingSign (Ω : Finset (ZMod t)) :
    (S.invSupportCard : ℤ) * ∑ π : ZMod t ≃ Fin t, ∑ g ∈ Ω, S.leadingSign π g =
      Ω.card * t.factorial := by
  rw [Finset.sum_comm, Finset.mul_sum,
    Finset.sum_congr rfl fun g _ ↦ S.invSupportCard_mul_sum_leadingSign g, Finset.sum_const,
    nsmul_eq_mul]

/-- **`Ω(Γ⁻¹ e_j) = j - V`** (write-up: proof of `lem:halfintegral`, conclusion of the
averaging paragraph, circulants.tex). -/
theorem halfIntCoords_column (j : ZMod t) :
    halfIntCoords (S.column j) = S.invSupport.image fun k => j - k := by
  have hsub : halfIntCoords (S.column j) ⊆ S.invSupport.image fun k => j - k := by
    intro g hg
    rw [mem_halfIntCoords] at hg
    rw [Finset.mem_image]
    refine ⟨j - g, S.mem_invSupport.mpr fun h0 ↦ ?_, sub_sub_cancel j g⟩
    unfold column at hg
    rw [h0] at hg
    exact not_isHalfInteger_zero hg
  have himcard : (S.invSupport.image fun k => j - k).card = S.invSupportCard :=
    Finset.card_image_of_injective _ fun a b h ↦ sub_right_inj.mp h
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [himcard]
  set Ω := halfIntCoords (S.column j)
  have hfac : 0 < t.factorial := Nat.factorial_pos t
  have h1 : (t.factorial : ℤ) ≤ ∑ π : ZMod t ≃ Fin t, ∑ g ∈ Ω, S.leadingSign π g := by
    calc (t.factorial : ℤ) = ∑ _π : ZMod t ≃ Fin t, (1 : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, card_orderings, nsmul_eq_mul, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun π _ ↦ S.one_le_sum_leadingSign_halfIntCoords π j
  have h3 : (S.invSupportCard : ℤ) * t.factorial ≤ Ω.card * t.factorial := by
    rw [← S.invSupportCard_mul_sum_sum_leadingSign Ω]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have h4 : (S.invSupportCard : ℤ) ≤ Ω.card :=
    le_of_mul_le_mul_right h3 (by exact_mod_cast hfac)
  exact_mod_cast h4

/-- **Half-integrality** (write-up: `lem:halfintegral`(a), circulants.tex): every
nonzero coefficient `α_k` lies in `ℤ + 1/2`. -/
theorem isHalfInteger_alpha (k : ZMod t) (hk : S.alpha k ≠ 0) : IsHalfInteger (S.alpha k) := by
  have hmem : (0 : ZMod t) - k ∈ halfIntCoords (S.column 0) := by
    rw [S.halfIntCoords_column 0]
    exact Finset.mem_image_of_mem _ (S.mem_invSupport.mpr hk)
  rw [mem_halfIntCoords] at hmem
  unfold column at hmem
  rwa [sub_sub_cancel] at hmem

/-- **Leading signs over `j - V`** (write-up: `lem:halfintegral`(b), circulants.tex):
`∑_{g ∈ j - V} σ_π(g) = 1` for every ordering `π` and every `j`, written as a sum over
`k ∈ V` with `g = j - k`. -/
theorem sum_leadingSign_eq_one (π : ZMod t ≃ Fin t) (j : ZMod t) :
    ∑ k ∈ S.invSupport, S.leadingSign π (j - k) = 1 := by
  set Ω := halfIntCoords (S.column j)
  have hΩ : Ω = S.invSupport.image fun k => j - k := S.halfIntCoords_column j
  have hinj : ∀ a ∈ S.invSupport, ∀ b ∈ S.invSupport, j - a = j - b → a = b :=
    fun a _ b _ h ↦ sub_right_inj.mp h
  have hsumimg : ∀ π : ZMod t ≃ Fin t,
      ∑ k ∈ S.invSupport, S.leadingSign π (j - k) = ∑ g ∈ Ω, S.leadingSign π g := by
    intro π
    rw [hΩ, Finset.sum_image hinj]
  rw [hsumimg]
  have hcardΩ : Ω.card = S.invSupportCard := by
    rw [hΩ, Finset.card_image_of_injOn hinj]
    rfl
  have h2 := S.invSupportCard_mul_sum_sum_leadingSign Ω
  rw [hcardΩ] at h2
  have hspos : (0 : ℤ) < S.invSupportCard := by
    have := S.invSupport_nonempty
    rw [← Finset.card_pos] at this
    exact_mod_cast this
  have htot : ∑ π : ZMod t ≃ Fin t, ∑ g ∈ Ω, S.leadingSign π g = t.factorial :=
    mul_left_cancel₀ hspos.ne' h2
  have hzero : ∑ π : ZMod t ≃ Fin t, (∑ g ∈ Ω, S.leadingSign π g - 1) = 0 := by
    rw [Finset.sum_sub_distrib, htot, Finset.sum_const, Finset.card_univ, card_orderings,
      nsmul_eq_mul, mul_one, sub_self]
  have := (Finset.sum_eq_zero_iff_of_nonneg fun π _ ↦
    sub_nonneg.mpr (S.one_le_sum_leadingSign_halfIntCoords π j)).mp hzero π (Finset.mem_univ _)
  linarith

end InvertibleCirculantSetting

end DembowskiOstrom
