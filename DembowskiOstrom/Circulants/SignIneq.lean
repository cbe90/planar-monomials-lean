module

public import Mathlib.Basic.Sign.Basic
public import DembowskiOstrom.Circulants.Setting
public import DembowskiOstrom.Circulants.Sawtooth

@[expose] public section

/-!
# A sign inequality

Write-up: `circulants.tex`, Section "A sign inequality", label `lem:signineq`.

For `z` with `Γ z ∈ ℤ^{ℤ/tℤ}` and `y ≥ 0` such that `Γ⁻¹ y` does not vanish on
`Ω(z) = halfIntCoords z`, the signs of `Γ⁻¹ y` on `Ω(z)` have nonnegative sum.  The
proof is split into the case `y > 0` (testing `eq:test` at
`x = 𝟏/2 ± z - ε Γ⁻¹ y`) and the perturbation `y ↦ y + η 𝟏`.
-/

namespace DembowskiOstrom

open Filter Topology

namespace InvertibleCirculantSetting

variable {t : ℕ} [NeZero t] (S : InvertibleCirculantSetting t)

/-- **Sign inequality for positive `y`** (write-up: proof of `lem:signineq`, case
"all coordinates of `y` are positive", circulants.tex). -/
theorem sum_sign_nonneg_of_pos (z : ZMod t → ℝ) (hz : ∀ g, ∃ m : ℤ, circulant S.c z g = m)
    (y : ZMod t → ℝ) (hy : ∀ g, 0 < y g)
    (hne : ∀ g ∈ halfIntCoords z, realCirculant S.alpha y g ≠ 0) :
    0 ≤ ∑ g ∈ halfIntCoords z, (SignType.sign (realCirculant S.alpha y g) : ℤ) := by
  classical
  set d := realCirculant S.alpha y with hd
  set Ω := halfIntCoords z
  have hΓd : circulant S.c d = y := S.alpha_right_inv y
  -- the limit values for `ϑ = ±1`
  set L : ℝ → ZMod t → ℝ := fun θ g ↦
    if g ∈ Ω then (if 0 < d g then 1 else 0) else Int.fract (1 / 2 + θ * z g) with hLdef
  have key : ∀ θ : ℝ, (θ = 1 ∨ θ = -1) → (t : ℝ) / 2 ≤ ∑ g, L θ g := by
    intro θ hθ
    have hhalf : ∀ g, IsHalfInteger (θ * z g) ↔ g ∈ Ω := by
      intro g
      rw [mem_halfIntCoords]
      rcases hθ with rfl | rfl
      · rw [one_mul]
      · rw [neg_one_mul, isHalfInteger_neg_iff]
    have hΓw : ∀ g, Int.fract (-(circulant S.c (fun g ↦ θ * z g) g)) = 0 := by
      intro g
      obtain ⟨m, hm⟩ := hz g
      have : circulant S.c (fun g ↦ θ * z g) g = θ * circulant S.c z g := by
        rw [circulant_apply_eq_sum, circulant_apply_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      rw [this, hm]
      rcases hθ with rfl | rfl
      · rw [one_mul, ← Int.cast_neg, Int.fract_intCast]
      · rw [neg_one_mul, neg_neg, Int.fract_intCast]
    have h := S.le_sum_of_half_add_sub_mul (fun g ↦ θ * z g) d (L θ) (fun g ↦ ?_)
      (fun g ↦ Or.inr (by rw [hΓd]; exact hy g))
    · simp only [hΓw, Finset.sum_const_zero, add_zero] at h
      exact h
    · by_cases hg : g ∈ Ω
      · have hf : Int.fract (1 / 2 + θ * z g) = 0 :=
          isHalfInteger_iff_fract_eq_zero.mp ((hhalf g).mpr hg)
        rcases lt_or_gt_of_ne (hne g hg) with hneg | hpos
        · exact Or.inr (Or.inr ⟨hf, hneg, by simp [hLdef, hg, not_lt.mpr hneg.le]⟩)
        · exact Or.inr (Or.inl ⟨hf, hpos, by simp [hLdef, hg, hpos]⟩)
      · refine Or.inl ⟨lt_of_le_of_ne (Int.fract_nonneg _) fun h ↦
          hg ((hhalf g).mp (isHalfInteger_iff_fract_eq_zero.mpr h.symm)), by simp [hLdef, hg]⟩
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  have hsum : ∀ g, L 1 g + L (-1) g =
      1 + (if g ∈ Ω then ((SignType.sign (d g) : ℤ) : ℝ) else 0) := by
    intro g
    by_cases hg : g ∈ Ω
    · simp only [hLdef, hg, ↓reduceIte]
      rcases lt_or_gt_of_ne (hne g hg) with hneg | hpos
      · rw [sign_neg hneg]
        simp [not_lt.mpr hneg.le]
      · rw [sign_pos hpos]
        simp [hpos]
    · simp only [hLdef, hg, ↓reduceIte, add_zero, one_mul, neg_one_mul]
      have hnz : Int.fract (1 / 2 + z g) ≠ 0 := fun h ↦
        hg (mem_halfIntCoords.mpr (isHalfInteger_iff_fract_eq_zero.mpr h))
      rw [show 1 / 2 + -z g = -(1 / 2 + z g) + 1 by ring, Int.fract_add_one,
        Int.fract_neg hnz]
      ring
  have htot : (t : ℝ) ≤ ∑ g, (1 + (if g ∈ Ω then ((SignType.sign (d g) : ℤ) : ℝ) else 0)) := by
    rw [← Finset.sum_congr rfl fun g _ ↦ hsum g, Finset.sum_add_distrib]
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one, Finset.sum_ite_mem, Finset.univ_inter] at htot
  have : (0 : ℝ) ≤ ∑ g ∈ Ω, ((SignType.sign (d g) : ℤ) : ℝ) := by linarith
  exact_mod_cast this

/-- **Sign inequality** (write-up: `lem:signineq`, circulants.tex).  Let `z` be a
vector with `Γ z` integral, and `y ≥ 0` with `(Γ⁻¹ y)_g ≠ 0` for all `g ∈ Ω(z)`.  Then
`∑_{g ∈ Ω(z)} sgn((Γ⁻¹ y)_g) ≥ 0`. -/
theorem sum_sign_nonneg (z : ZMod t → ℝ) (hz : ∀ g, ∃ m : ℤ, circulant S.c z g = m)
    (y : ZMod t → ℝ) (hy : ∀ g, 0 ≤ y g)
    (hne : ∀ g ∈ halfIntCoords z, realCirculant S.alpha y g ≠ 0) :
    0 ≤ ∑ g ∈ halfIntCoords z, (SignType.sign (realCirculant S.alpha y g) : ℤ) := by
  set d := realCirculant S.alpha y
  have hshift : ∀ η : ℝ, ∀ g,
      realCirculant S.alpha (fun h ↦ y h + η) g = d g + η / 2 := by
    intro η g
    have h1 := congrFun S.realCirculant_alpha_one g
    simp only [realCirculant] at h1 ⊢
    rw [show ∑ a, S.alpha a * (y (g + a) + η) =
        ∑ a, S.alpha a * y (g + a) + η * ∑ a, S.alpha a * 1 by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring, h1]
    rw [show d g = ∑ a, S.alpha a * y (g + a) from rfl]
    ring
  have hev : ∀ g ∈ halfIntCoords z, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      SignType.sign (d g + η / 2) = SignType.sign (d g) := by
    intro g hg
    have hlim : Tendsto (fun η : ℝ ↦ d g + η / 2) (𝓝[>] 0) (𝓝 (d g)) := by
      have : Tendsto (fun η : ℝ ↦ d g + η / 2) (𝓝 0) (𝓝 (d g + 0 / 2)) :=
        tendsto_const_nhds.add (tendsto_id.div_const 2)
      rw [zero_div, add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne (hne g hg) with hneg | hpos
    · filter_upwards [hlim.eventually (gt_mem_nhds hneg)] with η hη
      rw [sign_neg hη, sign_neg hneg]
    · filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with η hη
      rw [sign_pos hη, sign_pos hpos]
  obtain ⟨η, hη, hηpos⟩ := ((Filter.eventually_all_finset _).mpr hev).and
    self_mem_nhdsWithin |>.exists
  have hηpos' : 0 < η := hηpos
  have hmain := S.sum_sign_nonneg_of_pos z hz (fun h ↦ y h + η)
    (fun h ↦ by linarith [hy h]) fun g hg ↦ by
      rw [hshift]
      intro h0
      have := hη g hg
      rw [h0, sign_zero] at this
      exact hne g hg (sign_eq_zero_iff.mp this.symm)
  simp only [hshift] at hmain
  rwa [Finset.sum_congr rfl fun g hg ↦ by rw [hη g hg]] at hmain

end InvertibleCirculantSetting

end DembowskiOstrom
