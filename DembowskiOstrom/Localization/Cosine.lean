module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# A trigonometric polynomial that is negative on most of the circle

Write-up: `localization.tex`, Section "A sign test" (`sec:signtest`), `lem:cosine`.

`f(ϑ) = 3 cos ϑ + 2 cos 2ϑ + cos 3ϑ + 2 cos 4ϑ` is `cosineTest ϑ`.  Part (b) is split into
a pointwise bound on the set `𝒮` of the proof (`cosineTest_le_of_inGoodSet`) and a
counting step (`card_inGoodSet_ge`).  This file depends only on Mathlib.
-/

namespace DembowskiOstrom.Localization

open Real

/-- The function `f(ϑ) = 3 cos ϑ + 2 cos 2ϑ + cos 3ϑ + 2 cos 4ϑ` (write-up: `lem:cosine`). -/
noncomputable def cosineTest (ϑ : ℝ) : ℝ :=
  3 * cos ϑ + 2 * cos (2 * ϑ) + cos (3 * ϑ) + 2 * cos (4 * ϑ)

/-- **Factorization of `f`** (write-up: `lem:cosine`(a)):
`f(ϑ) = 4 cos²ϑ (1 + cos ϑ)(4 cos ϑ - 3)`. -/
theorem cosineTest_eq (ϑ : ℝ) :
    cosineTest ϑ = 4 * cos ϑ ^ 2 * (1 + cos ϑ) * (4 * cos ϑ - 3) := by
  have h4 : cos (4 * ϑ) = 2 * (2 * cos ϑ ^ 2 - 1) ^ 2 - 1 := by
    rw [show 4 * ϑ = 2 * (2 * ϑ) by ring, cos_two_mul, cos_two_mul]
  rw [cosineTest, cos_two_mul, cos_three_mul, h4]
  ring

/-- Jordan's inequality in the form `2|y|/π ≤ |sin y|` for `|y| ≤ π/2`. -/
theorem two_div_pi_mul_abs_le_abs_sin {y : ℝ} (hy : |y| ≤ π / 2) : 2 / π * |y| ≤ |sin y| := by
  rcases le_or_gt 0 y with h | h
  · rw [abs_of_nonneg h] at hy ⊢
    exact (mul_le_sin h hy).trans (le_abs_self _)
  · rw [abs_of_neg h] at hy ⊢
    have := mul_le_sin (by linarith : 0 ≤ -y) hy
    rw [sin_neg] at this
    exact this.trans (neg_le_abs _)

/-- `3/5 ≤ 2/π`. -/
theorem three_fifths_le_two_div_pi : (3 : ℝ) / 5 ≤ 2 / π := by
  rw [le_div_iff₀ pi_pos]
  have := pi_lt_d2
  norm_num at this ⊢
  linarith

/-- The set `𝒮` of the proof of `lem:cosine`(b), with `ϱ = 2^{-10}`:
`3/4 ≤ ϑ ≤ 2π - 3/4` and `|ϑ - lπ/2| ≥ ϱ` for `l = 1, 2, 3`. -/
def InGoodSet (ϑ : ℝ) : Prop :=
  3 / 4 ≤ ϑ ∧ ϑ ≤ 2 * π - 3 / 4 ∧
    ∀ l ∈ ({1, 2, 3} : Finset ℕ), 1 / 2 ^ 10 ≤ |ϑ - l * π / 2|

/-- **Pointwise bound on `𝒮`** (write-up: step in proof of `lem:cosine`(b)):
`f(ϑ) ≤ -2^{-47}` for `ϑ ∈ 𝒮`. -/
theorem cosineTest_le_of_inGoodSet {ϑ : ℝ} (hϑ : InGoodSet ϑ) :
    cosineTest ϑ ≤ -(1 / 2 ^ 47) := by
  obtain ⟨hlo, hhi, hl⟩ := hϑ
  have h1 : 1 / 2 ^ 10 ≤ |ϑ - π / 2| := by
    have := hl 1 (by simp)
    rwa [show ((1 : ℕ) : ℝ) * π / 2 = π / 2 by push_cast; ring] at this
  have h2 : 1 / 2 ^ 10 ≤ |ϑ - π| := by
    have := hl 2 (by simp)
    rwa [show ((2 : ℕ) : ℝ) * π / 2 = π by push_cast; ring] at this
  have h3 : 1 / 2 ^ 10 ≤ |ϑ - 3 * π / 2| := by
    have := hl 3 (by simp)
    rwa [show ((3 : ℕ) : ℝ) * π / 2 = 3 * π / 2 by push_cast; ring] at this
  have hpi1 := pi_gt_d2
  have hpi2 := pi_lt_d2
  have hρ : (0 : ℝ) < 1 / 2 ^ 10 := by positivity
  have h35 := three_fifths_le_two_div_pi
  -- `cos ϑ ≤ cos (3/4) ≤ 0.7353`
  have hc34 : cos (3 / 4 : ℝ) ≤ 1 - (3 / 4 : ℝ) ^ 2 / 2 + (3 / 4 : ℝ) ^ 4 * (5 / 96) := by
    have := cos_bound (x := 3 / 4) (by rw [abs_of_pos (by norm_num)]; norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)] at this
    linarith [(abs_le.mp this).2]
  have hcos : cos ϑ ≤ cos (3 / 4 : ℝ) := by
    rcases le_or_gt ϑ π with h | h
    · exact cos_le_cos_of_nonneg_of_le_pi (by norm_num) h hlo
    · rw [← cos_two_pi_sub]
      exact cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have hA : 1 / 20 ≤ 3 - 4 * cos ϑ := by norm_num at hc34; linarith
  -- `cos² ϑ ≥ (3ρ/5)²`
  have hB : (3 / 5 * (1 / 2 ^ 10)) ^ 2 ≤ cos ϑ ^ 2 := by
    have hab : 3 / 5 * (1 / 2 ^ 10 : ℝ) ≤ |cos ϑ| := by
      rcases le_or_gt ϑ π with h | h
      · have hy : |ϑ - π / 2| ≤ π / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have := two_div_pi_mul_abs_le_abs_sin hy
        rw [show ϑ = (ϑ - π / 2) + π / 2 by ring, cos_add_pi_div_two, abs_neg]
        calc 3 / 5 * (1 / 2 ^ 10 : ℝ) ≤ 2 / π * |ϑ - π / 2| :=
              mul_le_mul h35 h1 hρ.le (by positivity)
          _ ≤ _ := this
      · have hy : |ϑ - 3 * π / 2| ≤ π / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have := two_div_pi_mul_abs_le_abs_sin hy
        rw [show ϑ = ((ϑ - 3 * π / 2) + π) + π / 2 by ring, cos_add_pi_div_two, sin_add_pi,
          neg_neg]
        calc 3 / 5 * (1 / 2 ^ 10 : ℝ) ≤ 2 / π * |ϑ - 3 * π / 2| :=
              mul_le_mul h35 h3 hρ.le (by positivity)
          _ ≤ _ := this
    rw [← sq_abs (cos ϑ)]
    exact pow_le_pow_left₀ (by positivity) hab 2
  -- `1 + cos ϑ = 2 cos² (ϑ/2) ≥ 2 (3ρ/10)²`
  have hC : 2 * (3 / 5 * (1 / 2 ^ 10 / 2)) ^ 2 ≤ 1 + cos ϑ := by
    have hhalf : 1 + cos ϑ = 2 * sin ((ϑ - π) / 2) ^ 2 := by
      have := cos_sq (ϑ / 2)
      rw [show 2 * (ϑ / 2) = ϑ by ring] at this
      rw [show (ϑ - π) / 2 = ϑ / 2 - π / 2 by ring, sin_sub_pi_div_two, neg_sq, this]
      ring
    have hy : |(ϑ - π) / 2| ≤ π / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have := two_div_pi_mul_abs_le_abs_sin hy
    have hab : 3 / 5 * (1 / 2 ^ 10 / 2 : ℝ) ≤ |sin ((ϑ - π) / 2)| := by
      have h2' : 1 / 2 ^ 10 / 2 ≤ |(ϑ - π) / 2| := by
        rw [abs_div, abs_two]
        exact div_le_div_of_nonneg_right h2 (by norm_num)
      calc 3 / 5 * (1 / 2 ^ 10 / 2 : ℝ) ≤ 2 / π * |(ϑ - π) / 2| :=
            mul_le_mul h35 h2' (by positivity) (by positivity)
        _ ≤ _ := this
    rw [hhalf, ← sq_abs (sin _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hab 2) (by norm_num)
  -- conclusion
  rw [cosineTest_eq]
  have hprod := mul_le_mul (mul_le_mul hB hC (by positivity) (by positivity)) hA
    (by norm_num) (by positivity)
  norm_num at hprod ⊢
  nlinarith [hprod]

open Classical in
/-- **Counting the points of `𝒮`** (write-up: step in proof of `lem:cosine`(b)): for
`r ≥ 2^16`, at least `19r/25` of the integers `0 ≤ k < r` satisfy `2πk/r ∈ 𝒮`. -/
theorem card_inGoodSet_ge {r : ℕ} (hr : 2 ^ 16 ≤ r) :
    19 * r ≤ 25 * ((Finset.range r).filter fun k : ℕ => InGoodSet (2 * π * k / r)).card := by
  have hr0 : (0 : ℝ) < r := by
    have : 0 < r := lt_of_lt_of_le (by norm_num) hr
    exact_mod_cast this
  have hr' : (2 ^ 16 : ℝ) ≤ r := by exact_mod_cast hr
  have hpi1 := pi_gt_d2
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set y : ℝ := r / (2 * π) with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  -- the bad points lie in five short intervals
  let B : ℝ → ℝ → Finset ℕ := fun a b ↦
    (Finset.range r).filter fun k : ℕ => a ≤ 2 * π * k / r ∧ 2 * π * k / r ≤ b
  have hcount : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ((B a b).card : ℝ) ≤ (b - a) * y + 1 := by
    intro a b ha hab
    have hsub : B a b ⊆ Finset.Icc ⌈a * y⌉₊ ⌊b * y⌋₊ := by
      intro k hk
      simp only [B, Finset.mem_filter, Finset.mem_range] at hk
      obtain ⟨_, hk1, hk2⟩ := hk
      have e : 2 * π * (k : ℝ) / r * y = k := by
        rw [hy]
        field_simp
      rw [Finset.mem_Icc]
      constructor
      · exact Nat.ceil_le.mpr (by
          calc a * y ≤ 2 * π * k / r * y := mul_le_mul_of_nonneg_right hk1 hy0
            _ = k := e)
      · exact Nat.le_floor (by
          calc (k : ℝ) = 2 * π * k / r * y := e.symm
            _ ≤ b * y := mul_le_mul_of_nonneg_right hk2 hy0)
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    have hfl : (⌊b * y⌋₊ : ℝ) ≤ b * y := Nat.floor_le (mul_nonneg (by linarith) hy0)
    have hcl : a * y ≤ (⌈a * y⌉₊ : ℝ) := Nat.le_ceil _
    have : ((⌊b * y⌋₊ + 1 - ⌈a * y⌉₊ : ℕ) : ℝ) ≤ (b - a) * y + 1 := by
      rcases le_or_gt ⌈a * y⌉₊ (⌊b * y⌋₊ + 1) with h | h
      · rw [Nat.cast_sub h]
        push_cast
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
        have : 0 ≤ (b - a) * y := mul_nonneg (by linarith) hy0
        linarith
    exact (Nat.cast_le.mpr hcard).trans this
  have hρ : (0 : ℝ) ≤ 1 / 2 ^ 10 := by positivity
  have hbad : (Finset.range r).filter (fun k : ℕ => ¬ InGoodSet (2 * π * k / r)) ⊆
      B 0 (3 / 4) ∪ B (2 * π - 3 / 4) (2 * π) ∪ B (π / 2 - 1 / 2 ^ 10) (π / 2 + 1 / 2 ^ 10) ∪
        B (π - 1 / 2 ^ 10) (π + 1 / 2 ^ 10) ∪
        B (3 * π / 2 - 1 / 2 ^ 10) (3 * π / 2 + 1 / 2 ^ 10) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkr, hng⟩ := hk
    have hx0 : 0 ≤ 2 * π * k / r := by positivity
    have hx1 : 2 * π * k / r ≤ 2 * π := by
      rw [div_le_iff₀ hr0]
      have : (k : ℝ) ≤ r := by exact_mod_cast hkr.le
      nlinarith [pi_pos]
    simp only [B, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    unfold InGoodSet at hng
    by_cases ha : 3 / 4 ≤ 2 * π * k / r
    · by_cases hb : 2 * π * k / r ≤ 2 * π - 3 / 4
      · have : ¬ ∀ l ∈ ({1, 2, 3} : Finset ℕ), 1 / 2 ^ 10 ≤ |2 * π * k / r - l * π / 2| :=
          fun h ↦ hng ⟨ha, hb, h⟩
        simp only [not_forall, not_le] at this
        obtain ⟨l, hl, hlt⟩ := this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rw [abs_lt] at hlt
        obtain ⟨hlt1, hlt2⟩ := hlt
        rcases hl with rfl | rfl | rfl
        · push_cast at hlt1 hlt2
          left; left; right
          exact ⟨hkr, by linarith, by linarith⟩
        · push_cast at hlt1 hlt2
          left; right
          exact ⟨hkr, by linarith, by linarith⟩
        · push_cast at hlt1 hlt2
          right
          exact ⟨hkr, by linarith, by linarith⟩
      · left; left; left; right
        exact ⟨hkr, by linarith, hx1⟩
    · left; left; left; left
      exact ⟨hkr, hx0, by linarith⟩
  have hcardbad := Finset.card_le_card hbad
  have hu : (B 0 (3 / 4) ∪ B (2 * π - 3 / 4) (2 * π) ∪ B (π / 2 - 1 / 2 ^ 10) (π / 2 + 1 / 2 ^ 10) ∪
        B (π - 1 / 2 ^ 10) (π + 1 / 2 ^ 10) ∪
        B (3 * π / 2 - 1 / 2 ^ 10) (3 * π / 2 + 1 / 2 ^ 10)).card ≤
      (B 0 (3 / 4)).card + (B (2 * π - 3 / 4) (2 * π)).card +
        (B (π / 2 - 1 / 2 ^ 10) (π / 2 + 1 / 2 ^ 10)).card +
        (B (π - 1 / 2 ^ 10) (π + 1 / 2 ^ 10)).card +
        (B (3 * π / 2 - 1 / 2 ^ 10) (3 * π / 2 + 1 / 2 ^ 10)).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact Finset.card_union_le _ _
  have hb1 := hcount 0 (3 / 4) le_rfl (by norm_num)
  have hb2 := hcount (2 * π - 3 / 4) (2 * π) (by linarith) (by linarith)
  have hb3 := hcount (π / 2 - 1 / 2 ^ 10) (π / 2 + 1 / 2 ^ 10) (by norm_num; linarith)
    (by linarith)
  have hb4 := hcount (π - 1 / 2 ^ 10) (π + 1 / 2 ^ 10) (by norm_num; linarith) (by linarith)
  have hb5 := hcount (3 * π / 2 - 1 / 2 ^ 10) (3 * π / 2 + 1 / 2 ^ 10) (by norm_num; linarith)
    (by linarith)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.range r) (fun k : ℕ ↦ InGoodSet (2 * π * k / r))
  rw [Finset.card_range] at hsplit
  have hy' : y ≤ r / 6.28 := by
    rw [hy]
    exact div_le_div_of_nonneg_left hr0.le (by norm_num) (by linarith)
  have hsplitR : (((Finset.range r).filter fun k : ℕ ↦ InGoodSet (2 * π * k / r)).card : ℝ) +
      (((Finset.range r).filter fun k : ℕ ↦ ¬ InGoodSet (2 * π * k / r)).card : ℝ) = r := by
    exact_mod_cast hsplit
  have hbadR : (((Finset.range r).filter fun k : ℕ ↦ ¬ InGoodSet (2 * π * k / r)).card : ℝ) ≤
      ((B 0 (3 / 4)).card : ℝ) + (B (2 * π - 3 / 4) (2 * π)).card +
        (B (π / 2 - 1 / 2 ^ 10) (π / 2 + 1 / 2 ^ 10)).card +
        (B (π - 1 / 2 ^ 10) (π + 1 / 2 ^ 10)).card +
        (B (3 * π / 2 - 1 / 2 ^ 10) (3 * π / 2 + 1 / 2 ^ 10)).card := by
    exact_mod_cast hcardbad.trans hu
  have : (19 : ℝ) * r ≤ 25 * (((Finset.range r).filter fun k : ℕ ↦
      InGoodSet (2 * π * k / r)).card : ℝ) := by
    norm_num at hy'
    linarith
  exact_mod_cast this

/-- **`f` is negative on most of the circle** (write-up: `lem:cosine`(b)): for `r ≥ 2^16`,
`f(2πk/r) ≤ -2^{-47}` for at least `19r/25` of the integers `0 ≤ k < r`. -/
theorem card_cosineTest_le_ge {r : ℕ} (hr : 2 ^ 16 ≤ r) :
    19 * r ≤
      25 * ((Finset.range r).filter fun k : ℕ => cosineTest (2 * π * k / r) ≤ -(1 / 2 ^ 47)).card := by
  classical
  refine (card_inGoodSet_ge hr).trans (Nat.mul_le_mul_left 25 (Finset.card_le_card ?_))
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, cosineTest_le_of_inGoodSet hk.2⟩

end DembowskiOstrom.Localization
