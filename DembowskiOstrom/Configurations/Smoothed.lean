module

public import DembowskiOstrom.Configurations.Heights
public import DembowskiOstrom.Configurations.FracBasic

@[expose] public section

/-!
# The minorant and majorant of the fractional part; the height inequality

Write-up: `digits.tex`, Section "The height inequality" (`sec:heightinequality`):
`def:smoothed` (`fracLower`, `fracUpper`), `lem:smoothed`,
`def:defect` (`heightLower`, `heightUpper`, `HeightIneqWithDefect`),
`eq:heightsandwich`, `lem:defectzero`.  The definitions are in `Basic/Configurations`.

The parameter `δ` always satisfies `0 < δ < 1/2` (hypotheses `hδ0`, `hδ1`).
-/

namespace DembowskiOstrom

section Smoothed

variable {δ : ℝ}

/-- **The minorant as a minimum** (write-up: `def:smoothed`, digits.tex):
`{ξ}⁻_δ = min({ξ}, (1-δ)(1-{ξ})/δ)` for `0 < δ < 1/2`. -/
theorem fracLower_eq_min (hδ0 : 0 < δ) (ξ : UnitAddCircle) :
    fracLower δ ξ = min (frac ξ) ((1 - δ) * (1 - frac ξ) / δ) := by
  have h0 := frac_nonneg ξ
  have h1 := frac_lt_one ξ
  unfold fracLower
  split_ifs with h
  · symm
    apply min_eq_left
    rw [le_div_iff₀ hδ0]
    nlinarith
  · symm
    apply min_eq_right
    rw [div_le_iff₀ hδ0]
    have h' := not_le.mp h
    nlinarith

/-- `0 ≤ {ξ}⁻_δ` (write-up: `lem:smoothed`(a), digits.tex).  Used in
strip.tex and lifting.tex. -/
theorem fracLower_nonneg (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (ξ : UnitAddCircle) :
    0 ≤ fracLower δ ξ := by
  rw [fracLower_eq_min hδ0]
  have h0 := frac_nonneg ξ
  have h1 := frac_lt_one ξ
  apply le_min h0
  apply div_nonneg _ hδ0.le
  nlinarith

/-- `{ξ}⁻_δ ≤ {ξ}` (write-up: `lem:smoothed`(a), digits.tex). -/
theorem fracLower_le_frac (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) (ξ : UnitAddCircle) :
    fracLower δ ξ ≤ frac ξ := by
  rw [fracLower_eq_min hδ0]
  exact min_le_left _ _

/-- `{ξ} ≤ {ξ}⁺_δ` (write-up: `lem:smoothed`(a), digits.tex). -/
theorem frac_le_fracUpper (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) (ξ : UnitAddCircle) :
    frac ξ ≤ fracUpper δ ξ := by
  unfold fracUpper
  split_ifs with h
  · have h0 := frac_nonneg ξ
    have key : (1 - δ) * frac ξ / δ ≤ 1 - frac ξ := by
      rw [div_le_iff₀ hδ0]
      nlinarith
    linarith
  · exact le_rfl

/-- `{ξ}⁺_δ ≤ 1` (write-up: `lem:smoothed`(a), digits.tex). -/
theorem fracUpper_le_one (hδ0 : 0 < δ) (_hδ1 : δ < 1 / 2) (ξ : UnitAddCircle) :
    fracUpper δ ξ ≤ 1 := by
  unfold fracUpper
  split_ifs with h
  · have h0 := frac_nonneg ξ
    have : 0 ≤ (1 - δ) * frac ξ / δ := div_nonneg (by nlinarith) hδ0.le
    linarith
  · exact (frac_lt_one ξ).le

/-- `{ξ}⁻_δ = {ξ}` if `{ξ} ≤ 1 - δ` (write-up: `lem:smoothed`(a),
digits.tex).  Used in lifting.tex (`eq:nojump`, `eq:outputbound`) and strip.tex. -/
theorem fracLower_eq_frac {ξ : UnitAddCircle} (h : frac ξ ≤ 1 - δ) :
    fracLower δ ξ = frac ξ := by
  simp [fracLower, h]

/-- `{ξ}⁺_δ = {ξ}` if `{ξ} ≥ δ` (write-up: `lem:smoothed`(a),
digits.tex).  Used in lifting.tex (`eq:inputbound`, `eq:nojump`). -/
theorem fracUpper_eq_frac (hδ0 : 0 < δ) {ξ : UnitAddCircle} (h : δ ≤ frac ξ) :
    fracUpper δ ξ = frac ξ := by
  unfold fracUpper
  split_ifs with h'
  · have hξ : frac ξ = δ := le_antisymm h' h
    rw [hξ]
    field_simp
    ring
  · rfl

/-- **Majorant via minorant** (write-up: `lem:smoothed`(b), digits.tex):
`{ξ}⁺_δ = 1 - {-ξ}⁻_δ`. -/
theorem fracUpper_eq_one_sub_fracLower_neg (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ξ : UnitAddCircle) : fracUpper δ ξ = 1 - fracLower δ (-ξ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h1 : fracUpper δ 0 = 1 := by simp [fracUpper, frac_zero, hδ0.le]
    have h2 : fracLower δ 0 = 0 := by
      simp [fracLower, frac_zero, show (0 : ℝ) ≤ 1 - δ by linarith]
    rw [neg_zero, h1, h2, sub_zero]
  · have hf := frac_neg_of_ne_zero hξ
    have h0 : frac ξ ≠ 0 := fun h ↦ hξ ((frac_eq_zero_iff ξ).mp h)
    have hpos : 0 < frac ξ := lt_of_le_of_ne (frac_nonneg ξ) (Ne.symm h0)
    unfold fracUpper fracLower
    rw [hf]
    split_ifs with h1 h2 h2
    · have : frac ξ = δ := by linarith
      rw [this, mul_div_assoc, div_self hδ0.ne', mul_one]
    · ring
    · ring
    · exfalso
      linarith

/-- **The minorant is `1/δ`-Lipschitz on `ℝ`** (write-up: step in proof of
`lem:smoothed`(c), digits.tex: `τ ↦ {τ}⁻_δ` is `1`-periodic, continuous and piecewise
linear with slopes `1` and `-(1-δ)/δ`). -/
theorem abs_fracLower_coe_sub_le (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (t t' : ℝ) :
    |fracLower δ (t : UnitAddCircle) - fracLower δ (t' : UnitAddCircle)| ≤ |t - t'| / δ := by
  wlog htt : t ≤ t' generalizing t t'
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this t' t (le_of_not_ge htt)
  rw [abs_of_nonpos (by linarith : t - t' ≤ 0), neg_sub]
  have hc : (1 - δ) / δ ≤ 1 / δ := by
    apply div_le_div_of_nonneg_right _ hδ0.le
    linarith
  have h1δ : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hL := fracLower_nonneg hδ0 hδ1 (t : UnitAddCircle)
  have hL' := fracLower_nonneg hδ0 hδ1 (t' : UnitAddCircle)
  have hLe := fracLower_le_frac hδ0 hδ1 (t : UnitAddCircle)
  have hLe' := fracLower_le_frac hδ0 hδ1 (t' : UnitAddCircle)
  have hf1 := frac_lt_one (t : UnitAddCircle)
  have hf1' := frac_lt_one (t' : UnitAddCircle)
  by_cases hbig : δ ≤ t' - t
  · -- far apart: both values lie in `[0, 1)`
    have : 1 ≤ (t' - t) / δ := by rw [le_div_iff₀ hδ0]; linarith
    rw [abs_le]
    constructor <;> linarith
  replace hbig := not_le.mp hbig
  rw [fracLower_eq_min hδ0, fracLower_eq_min hδ0, frac_coe, frac_coe]
  have ht := Int.floor_le t
  have ht1 := Int.lt_floor_add_one t
  have ht' := Int.floor_le t'
  have ht1' := Int.lt_floor_add_one t'
  have hmono : ⌊t⌋ ≤ ⌊t'⌋ := Int.floor_mono htt
  have hle2 : ⌊t'⌋ < ⌊t⌋ + 2 := by
    have : (⌊t'⌋ : ℝ) < ⌊t⌋ + 2 := by linarith
    exact_mod_cast this
  have hfr : Int.fract t = t - ⌊t⌋ := rfl
  have hfr' : Int.fract t' = t' - ⌊t'⌋ := rfl
  rcases (show ⌊t'⌋ = ⌊t⌋ ∨ ⌊t'⌋ = ⌊t⌋ + 1 by omega) with heq | heq
  · -- same unit interval
    have hd : Int.fract t' - Int.fract t = t' - t := by rw [hfr, hfr', heq]; ring
    have h := abs_min_sub_min_le_max (Int.fract t) ((1 - δ) * (1 - Int.fract t) / δ)
      (Int.fract t') ((1 - δ) * (1 - Int.fract t') / δ)
    have e1 : |Int.fract t - Int.fract t'| = t' - t := by
      rw [abs_sub_comm, hd, abs_of_nonneg (by linarith)]
    have e2 : |(1 - δ) * (1 - Int.fract t) / δ - (1 - δ) * (1 - Int.fract t') / δ| =
        (1 - δ) / δ * (t' - t) := by
      have : (1 - δ) * (1 - Int.fract t) / δ - (1 - δ) * (1 - Int.fract t') / δ =
          (1 - δ) / δ * (t' - t) := by
        rw [← hd]
        field_simp
        ring
      rw [this, abs_of_nonneg (mul_nonneg (div_nonneg (by linarith) hδ0.le) (by linarith))]
    rw [e1, e2] at h
    calc _ ≤ max (t' - t) ((1 - δ) / δ * (t' - t)) := h
      _ ≤ (t' - t) / δ := by
          apply max_le
          · rw [le_div_iff₀ hδ0]; nlinarith
          · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ0]; nlinarith
  · -- across an integer: both values are at most `(t' - t)/δ`
    have hs' : Int.fract t' ≤ t' - t := by
      rw [hfr', heq]
      push_cast
      linarith
    have hs : 1 - Int.fract t ≤ t' - t := by
      rw [hfr]
      have : (⌊t'⌋ : ℝ) = ⌊t⌋ + 1 := by exact_mod_cast heq
      linarith
    have hA : min (Int.fract t) ((1 - δ) * (1 - Int.fract t) / δ) ≤ (t' - t) / δ := by
      refine le_trans (min_le_right _ _) ?_
      apply div_le_div_of_nonneg_right _ hδ0.le
      nlinarith
    have hB : min (Int.fract t') ((1 - δ) * (1 - Int.fract t') / δ) ≤ (t' - t) / δ := by
      refine le_trans (min_le_left _ _) ?_
      rw [le_div_iff₀ hδ0]
      nlinarith
    have hA0 : 0 ≤ min (Int.fract t) ((1 - δ) * (1 - Int.fract t) / δ) := by
      rw [← frac_coe, ← fracLower_eq_min hδ0]; exact hL
    have hB0 : 0 ≤ min (Int.fract t') ((1 - δ) * (1 - Int.fract t') / δ) := by
      rw [← frac_coe, ← fracLower_eq_min hδ0]; exact hL'
    rw [abs_le]
    constructor <;> linarith

/-- **Lipschitz bound for the minorant** (write-up: `lem:smoothed`(c),
digits.tex): `|{ξ}⁻_δ - {ξ'}⁻_δ| ≤ ‖ξ - ξ'‖/δ`.  Used in strip.tex and lifting.tex. -/
theorem abs_fracLower_sub_le (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (ξ ξ' : UnitAddCircle) :
    |fracLower δ ξ - fracLower δ ξ'| ≤ ‖ξ - ξ'‖ / δ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective (ξ' - (t : UnitAddCircle))
  have hu' : ((u : ℝ) : UnitAddCircle) = ξ' - (t : UnitAddCircle) := hu
  have hr : ((t + (u - round u) : ℝ) : UnitAddCircle) = ξ' := by
    rw [AddCircle.coe_add, coe_eq_coe_of_sub_eq_intCast (k := -round u)
      (by push_cast; ring : (u - round u) - u = ((-round u : ℤ) : ℝ)), hu']
    abel
  have hnorm : ‖(t : UnitAddCircle) - ξ'‖ = |u - round u| := by
    rw [norm_sub_rev, ← hu', UnitAddCircle.norm_eq]
  rw [hnorm, ← hr]
  have := abs_fracLower_coe_sub_le hδ0 hδ1 t (t + (u - round u))
  rwa [show t - (t + (u - round u)) = -(u - round u) by ring, abs_neg] at this

/-- **Lipschitz bound for the majorant** (write-up: `lem:smoothed`(c),
digits.tex): `|{ξ}⁺_δ - {ξ'}⁺_δ| ≤ ‖ξ - ξ'‖/δ`.  Used in strip.tex and lifting.tex. -/
theorem abs_fracUpper_sub_le (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (ξ ξ' : UnitAddCircle) :
    |fracUpper δ ξ - fracUpper δ ξ'| ≤ ‖ξ - ξ'‖ / δ := by
  rw [fracUpper_eq_one_sub_fracLower_neg hδ0 hδ1, fracUpper_eq_one_sub_fracLower_neg hδ0 hδ1,
    show 1 - fracLower δ (-ξ) - (1 - fracLower δ (-ξ')) =
      -(fracLower δ (-ξ) - fracLower δ (-ξ')) by ring, abs_neg]
  have := abs_fracLower_sub_le hδ0 hδ1 (-ξ) (-ξ')
  rwa [neg_sub_neg, norm_sub_rev] at this

/-- **The minorant is continuous** (write-up: `lem:smoothed`(c), "in particular",
digits.tex). -/
theorem continuous_fracLower (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Continuous (fracLower δ) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 / δ)) fun ξ ξ' ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm, one_div_mul_eq_div]
  exact abs_fracLower_sub_le hδ0 hδ1 ξ ξ'

/-- **The majorant is continuous** (write-up: `lem:smoothed`(c), "in particular",
digits.tex). -/
theorem continuous_fracUpper (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    Continuous (fracUpper δ) := by
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (1 / δ)) fun ξ ξ' ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, dist_eq_norm, one_div_mul_eq_div]
  exact abs_fracUpper_sub_le hδ0 hδ1 ξ ξ'

end Smoothed

section Sandwich

variable {G : Type*} [AddCommGroup G] [Fintype G] {δ : ℝ}

omit [AddCommGroup G] in
/-- `0 ≤ ht⁻_δ(x)` (write-up: `eq:heightsandwich`, digits.tex). -/
theorem heightLower_nonneg (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (x : G → UnitAddCircle) :
    0 ≤ heightLower δ x := by
  unfold heightLower
  exact div_nonneg (Finset.sum_nonneg fun g _ ↦ fracLower_nonneg hδ0 hδ1 (x g))
    (Nat.cast_nonneg _)

omit [AddCommGroup G] in
/-- `ht⁻_δ(x) ≤ ht(x)` (write-up: `eq:heightsandwich`, digits.tex). -/
theorem heightLower_le_familyHeight (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (x : G → UnitAddCircle) : heightLower δ x ≤ familyHeight x := by
  unfold heightLower familyHeight
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun g _ ↦ fracLower_le_frac hδ0 hδ1 (x g)) (Nat.cast_nonneg _)

omit [AddCommGroup G] in
/-- `ht(x) ≤ ht⁺_δ(x)` (write-up: `eq:heightsandwich`, digits.tex). -/
theorem familyHeight_le_heightUpper (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (x : G → UnitAddCircle) : familyHeight x ≤ heightUpper δ x := by
  unfold heightUpper familyHeight
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun g _ ↦ frac_le_fracUpper hδ0 hδ1 (x g)) (Nat.cast_nonneg _)

/-- `ht⁺_δ(x) ≤ 1` (write-up: `eq:heightsandwich`, digits.tex). -/
theorem heightUpper_le_one (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (x : G → UnitAddCircle) :
    heightUpper δ x ≤ 1 := by
  unfold heightUpper
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  calc ∑ g, fracUpper δ (x g) ≤ ∑ _g : G, (1 : ℝ) :=
        Finset.sum_le_sum fun g _ ↦ fracUpper_le_one hδ0 hδ1 (x g)
    _ = Fintype.card G := by simp

end Sandwich

section DefectZero

variable {G : Type*} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
/-- **Defect zero from the height inequality** (write-up: `lem:defectzero`(a),
digits.tex): if `ht(y) - ht(x) ≤ 1/2` for all `(x,y) ∈ U`, then `U` satisfies the height
inequality with defect `0`. -/
theorem heightIneqWithDefect_zero_of_familyHeight
    {U : Set ((G → UnitAddCircle) × (G → UnitAddCircle))}
    (hU : ∀ x y, (x, y) ∈ U → familyHeight y - familyHeight x ≤ 1 / 2) :
    HeightIneqWithDefect 0 U := by
  intro x y hxy δ hδ0 hδ1
  have h := hU x y hxy
  have hl := heightLower_le_familyHeight hδ0 hδ1 y
  have hu := familyHeight_le_heightUpper hδ0 hδ1 x
  rw [zero_div, add_zero]
  linarith

/-- **Sums of two shifts have defect zero** (write-up: `lem:defectzero`(b),
digits.tex): the set of pairs `(x, S^a x + S^b x)`, `x ∈ (ℝ/ℤ)^G`, satisfies the height
inequality with defect `0`. -/
theorem heightIneqWithDefect_zero_shift_add_shift (a b : G) :
    HeightIneqWithDefect 0
      (Set.range fun x : G → UnitAddCircle => (x, shift a x + shift b x)) := by
  apply heightIneqWithDefect_zero_of_familyHeight
  rintro x y ⟨x', hx'⟩
  simp only [Prod.mk.injEq] at hx'
  obtain ⟨rfl, rfl⟩ := hx'
  have := familyHeight_shift_add_shift_le a b x'
  linarith

/-- **Pullbacks preserve lower heights** (write-up: step in proof of `lem:defectzero`(c),
digits.tex). -/
theorem heightLower_pullback {G' : Type*} [AddCommGroup G'] [Fintype G'] {π : G' →+ G}
    (hπ : Function.Surjective π) (δ : ℝ) (y : G → UnitAddCircle) :
    heightLower δ (pullback π y) = heightLower δ y :=
  sum_comp_pullback_div_card hπ (fracLower δ) y

/-- **Pullbacks preserve upper heights** (write-up: step in proof of `lem:defectzero`(c),
digits.tex). -/
theorem heightUpper_pullback {G' : Type*} [AddCommGroup G'] [Fintype G'] {π : G' →+ G}
    (hπ : Function.Surjective π) (δ : ℝ) (x : G → UnitAddCircle) :
    heightUpper δ (pullback π x) = heightUpper δ x :=
  sum_comp_pullback_div_card hπ (fracUpper δ) x

/-- **Pullback of the height inequality** (write-up: `lem:defectzero`(c), digits.tex):
if `π : G' → G` is a surjective homomorphism of finite abelian groups and `U` satisfies
the height inequality with defect `ε`, then so does `{(π^* x, π^* y) : (x,y) ∈ U}`. -/
theorem HeightIneqWithDefect.image_pullback {G' : Type*} [AddCommGroup G'] [Fintype G']
    {π : G' →+ G} (hπ : Function.Surjective π) {ε : ℝ}
    {U : Set ((G → UnitAddCircle) × (G → UnitAddCircle))} (hU : HeightIneqWithDefect ε U) :
    HeightIneqWithDefect ε (Prod.map (pullback π) (pullback π) '' U) := by
  rintro x y ⟨⟨x₀, y₀⟩, hU₀, hxy⟩ δ hδ0 hδ1
  simp only [Prod.map_apply, Prod.mk.injEq] at hxy
  obtain ⟨rfl, rfl⟩ := hxy
  rw [heightLower_pullback hπ, heightUpper_pullback hπ]
  exact hU x₀ y₀ hU₀ δ hδ0 hδ1

end DefectZero

end DembowskiOstrom
