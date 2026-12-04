module

public import DembowskiOstrom.Configurations.Groups
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-!
# Digits, values and elementary configurations

Write-up: `digits.tex`, Section "Digits" (`sec:digits`): `lem:digits`, `lem:reading`
(with `eq:readingstep`), `lem:units`(a),(b).  Part (c) of `lem:units`, which concerns
`G = ℤ/nℤ`, is in `Configurations/DigitsCyclic`.

Definitions (in `Basic/Configurations`): `digit p x g` is `D_g(x)`, in the floor
form `⌊p {x_g}⌋` (equal to the write-up's `p{x_g} - {x_{g+σ}}` on configurations by
`digit_eq_sub`); the expansion `D(x)` is the family `digit p x`; `valueAt p σ a g` is
`λ_g(a)`, `value p σ a` is `Λ(a)`, `elementaryConfig p σ j` is `u^{(j)}`.

"`a` is a bounded family of integers" is the hypothesis `∃ B : ℤ, ∀ g, |a g| ≤ B`.
-/

namespace DembowskiOstrom

variable {G : Type*} [AddCommGroup G] {p : ℕ} {σ : G}

section Series

/-- **The geometric series `∑_k B p^{-k-1} = B/(p-1)`** (write-up: proof of
`lem:reading`(a), digits.tex). -/
theorem hasSum_mul_inv_pow_succ (hp : 2 ≤ p) (B : ℝ) :
    HasSum (fun k : ℕ ↦ B * ((p : ℝ) ^ (k + 1))⁻¹) (B / ((p : ℝ) - 1)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (B * (p : ℝ)⁻¹)
  convert h using 1
  · funext k
    rw [pow_succ, mul_inv, inv_pow]
    ring
  · field_simp

/-- **Summability for bounded families** (write-up: `def:value`, digits.tex: the series
`∑_k a_{g+kσ} p^{-k-1}` converges for bounded `a`). -/
theorem summable_valueAt (hp : 2 ≤ p) {a : G → ℤ} {B : ℤ} (hB : ∀ g, |a g| ≤ B) (g : G) :
    Summable (fun k : ℕ ↦ (a (g + k • σ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) := by
  refine Summable.of_norm_bounded (hasSum_mul_inv_pow_succ hp (B : ℝ)).summable fun k ↦ ?_
  have hpos : (0 : ℝ) < ((p : ℝ) ^ (k + 1))⁻¹ := by
    have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
  apply mul_le_mul_of_nonneg_right _ hpos.le
  exact_mod_cast hB (g + k • σ)

end Series

section Digits

/-- **Digits in the write-up's form** (write-up: `def:digit` and `lem:digits`(a),
digits.tex): for a configuration, `D_g(x) = p{x_g} - {x_{g+σ}}`. -/
theorem digit_eq_sub (_hp : 2 ≤ p) {x : G → UnitAddCircle} (hx : x ∈ configurations p σ)
    (g : G) : (digit p x g : ℝ) = p * frac (x g) - frac (x (g + σ)) := by
  have h2 : frac (x (g + σ)) = Int.fract ((p : ℝ) * frac (x g)) := by
    conv_lhs => rw [← hx g, ← coe_frac (x g)]
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, frac_coe]
  rw [h2, Int.self_sub_fract]
  rfl

omit [AddCommGroup G] in
/-- **Digits are nonnegative** (write-up: `lem:digits`(a), digits.tex).  (In
the floor form this holds for every family.)  Used in strip.tex, primefactors.tex. -/
theorem digit_nonneg (_hp : 2 ≤ p) (x : G → UnitAddCircle) (g : G) : 0 ≤ digit p x g :=
  Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg p) (frac_nonneg _))

omit [AddCommGroup G] in
/-- **Digits are at most `p - 1`** (write-up: `lem:digits`(a), digits.tex).
Used in strip.tex, primefactors.tex. -/
theorem digit_le (hp : 2 ≤ p) (x : G → UnitAddCircle) (g : G) :
    digit p x g ≤ (p : ℤ) - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have : digit p x g < (p : ℤ) := by
    apply Int.floor_lt.mpr
    push_cast
    nlinarith [frac_lt_one (x g)]
  omega

/-- **Finite expansion** (write-up: step in proof of `lem:digits`(b), digits.tex):
`{x_g} = ∑_{k<m} D_{g+kσ}(x) p^{-k-1} + p^{-m} {x_{g+mσ}}`. -/
theorem frac_eq_sum_digit_add (hp : 2 ≤ p) {x : G → UnitAddCircle}
    (hx : x ∈ configurations p σ) (g : G) (m : ℕ) :
    frac (x g) =
      ∑ k ∈ Finset.range m, (digit p x (g + k • σ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ +
        ((p : ℝ) ^ m)⁻¹ * frac (x (g + m • σ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  induction m with
  | zero => simp
  | succ m ih =>
      rw [ih, Finset.sum_range_succ]
      have hd := digit_eq_sub hp hx (g + m • σ)
      rw [show g + m • σ + σ = g + (m + 1) • σ by rw [succ_nsmul, add_assoc]] at hd
      have e : frac (x (g + m • σ)) =
          ((digit p x (g + m • σ) : ℝ) + frac (x (g + (m + 1) • σ))) / p := by
        field_simp
        linarith
      rw [e]
      field_simp
      ring

/-- **Base-`p` expansion of `{x_g}`** (write-up: `lem:digits`(b),
digits.tex): `{x_g} = ∑_{k ≥ 0} D_{g+kσ}(x) p^{-k-1}`, as a `HasSum`.  Used in
criterion.tex and strip.tex. -/
theorem hasSum_digit (hp : 2 ≤ p) {x : G → UnitAddCircle} (hx : x ∈ configurations p σ)
    (g : G) :
    HasSum (fun k : ℕ => (digit p x (g + k • σ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹)
      (frac (x g)) := by
  have hB : ∀ g, |digit p x g| ≤ (p : ℤ) - 1 :=
    fun g ↦ abs_le.mpr ⟨by linarith [digit_nonneg hp x g], digit_le hp x g⟩
  have hs := summable_valueAt (σ := σ) hp hB g
  rw [hs.hasSum_iff_tendsto_nat]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have heq : ∀ m : ℕ, frac (x g) - ((p : ℝ) ^ m)⁻¹ * frac (x (g + m • σ)) =
      ∑ k ∈ Finset.range m, (digit p x (g + k • σ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹ := by
    intro m
    rw [frac_eq_sum_digit_add hp hx g m]
    ring
  have hto : Filter.Tendsto (fun m : ℕ ↦ ((p : ℝ) ^ m)⁻¹ * frac (x (g + m • σ)))
      Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun m ↦ mul_nonneg (by positivity) (frac_nonneg _))
      (fun m ↦ ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (by linarith)))
    rw [inv_pow]
    have hq : (0 : ℝ) ≤ ((p : ℝ) ^ m)⁻¹ := by positivity
    exact mul_le_of_le_one_right hq (frac_lt_one _).le
  have := (tendsto_const_nhds (x := frac (x g))).sub hto
  rw [sub_zero] at this
  exact this.congr heq

/-- `λ_g(D(x)) = {x_g}` (write-up: `lem:digits`(b), digits.tex, in the
notation of `def:value`). -/
theorem valueAt_digit (hp : 2 ≤ p) {x : G → UnitAddCircle} (hx : x ∈ configurations p σ)
    (g : G) : valueAt p σ (digit p x) g = frac (x g) :=
  (hasSum_digit hp hx g).tsum_eq

/-- **Not all digits are `p - 1`** (write-up: `lem:digits`(b), digits.tex): the digits
`D_{g+kσ}(x)`, `k ≥ 0`, are not all equal to `p - 1`. -/
theorem exists_digit_ne (hp : 2 ≤ p) {x : G → UnitAddCircle} (hx : x ∈ configurations p σ)
    (g : G) : ∃ k : ℕ, digit p x (g + k • σ) ≠ (p : ℤ) - 1 := by
  by_contra hall
  simp only [not_exists, not_not] at hall
  have h := hasSum_digit hp hx g
  have hG := hasSum_mul_inv_pow_succ hp ((p : ℝ) - 1)
  have hfun : (fun k : ℕ ↦ (digit p x (g + k • σ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) =
      fun k ↦ ((p : ℝ) - 1) * ((p : ℝ) ^ (k + 1))⁻¹ := by
    funext k
    rw [hall k]
    push_cast
    ring
  rw [hfun] at h
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 := h.unique hG
  rw [div_self (by linarith)] at h1
  exact absurd h1 (ne_of_lt (frac_lt_one _))

end Digits

section Reading

/-- **Reading step** (write-up: `eq:readingstep`, digits.tex):
`p λ_g(a) = a_g + λ_{g+σ}(a)` for a bounded family of integers. -/
theorem valueAt_step (hp : 2 ≤ p) {a : G → ℤ} (ha : ∃ B : ℤ, ∀ g, |a g| ≤ B) (g : G) :
    (p : ℝ) * valueAt p σ a g = a g + valueAt p σ a (g + σ) := by
  obtain ⟨B, hB⟩ := ha
  have hs := summable_valueAt (σ := σ) hp hB g
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  unfold valueAt
  rw [hs.tsum_eq_zero_add]
  have e : ∀ k : ℕ, (a (g + (k + 1) • σ) : ℝ) * ((p : ℝ) ^ (k + 1 + 1))⁻¹ =
      (p : ℝ)⁻¹ * ((a (g + σ + k • σ) : ℝ) * ((p : ℝ) ^ (k + 1))⁻¹) := by
    intro k
    rw [show g + (k + 1) • σ = g + σ + k • σ by rw [succ_nsmul]; abel, pow_succ _ (k + 1),
      mul_inv]
    ring
  simp_rw [e]
  rw [tsum_mul_left]
  simp only [zero_smul, add_zero, zero_add, pow_one]
  field_simp

/-- **Values are configurations** (write-up: `lem:reading`(a), digits.tex).
Used in strip.tex and criterion.tex. -/
theorem value_mem_configurations (hp : 2 ≤ p) {a : G → ℤ} (ha : ∃ B : ℤ, ∀ g, |a g| ≤ B) :
    value p σ a ∈ configurations p σ := by
  intro g
  show p • (valueAt p σ a g : UnitAddCircle) = (valueAt p σ a (g + σ) : UnitAddCircle)
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, valueAt_step hp ha g, AddCircle.coe_add,
    coe_intCast_unitAddCircle, zero_add]

/-- **Size of `λ_g(a)`** (write-up: `lem:reading`(a), digits.tex):
`|λ_g(a)| ≤ sup |a| / (p - 1)`, stated for any bound `B` of `|a|` (equivalent).  Used in
lifting.tex (`eq:zetasmall`). -/
theorem abs_valueAt_le (hp : 2 ≤ p) {a : G → ℤ} {B : ℤ} (hB : ∀ g, |a g| ≤ B) (g : G) :
    |valueAt p σ a g| ≤ (B : ℝ) / ((p : ℝ) - 1) := by
  have hs := summable_valueAt (σ := σ) hp hB g
  have hG := hasSum_mul_inv_pow_succ hp (B : ℝ)
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((p : ℝ) ^ (k + 1))⁻¹ := by
    intro k
    have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    positivity
  have hle : ∀ k : ℕ, |(a (g + k • σ) : ℝ)| ≤ B := fun k ↦ by exact_mod_cast hB (g + k • σ)
  rw [abs_le]
  constructor
  · refine hasSum_le (fun k ↦ ?_) hG.neg hs.hasSum
    have := (abs_le.mp (hle k)).1
    have := hpos k
    nlinarith
  · refine hasSum_le (fun k ↦ ?_) hs.hasSum hG
    have := (abs_le.mp (hle k)).2
    have := hpos k
    nlinarith

/-- **`λ` is additive** (write-up: `lem:reading`(b), digits.tex, at the level of real
numbers). -/
theorem valueAt_add (hp : 2 ≤ p) {a a' : G → ℤ} (ha : ∃ B : ℤ, ∀ g, |a g| ≤ B)
    (ha' : ∃ B : ℤ, ∀ g, |a' g| ≤ B) (g : G) :
    valueAt p σ (a + a') g = valueAt p σ a g + valueAt p σ a' g := by
  obtain ⟨B, hB⟩ := ha
  obtain ⟨B', hB'⟩ := ha'
  unfold valueAt
  rw [← (summable_valueAt (σ := σ) hp hB g).tsum_add (summable_valueAt (σ := σ) hp hB' g)]
  congr 1
  funext k
  simp only [Pi.add_apply, Int.cast_add]
  ring

/-- **`Λ` is additive** (write-up: `lem:reading`(b), digits.tex):
`Λ(a + a') = Λ(a) + Λ(a')`.  Used in strip.tex. -/
theorem value_add (hp : 2 ≤ p) {a a' : G → ℤ} (ha : ∃ B : ℤ, ∀ g, |a g| ≤ B)
    (ha' : ∃ B : ℤ, ∀ g, |a' g| ≤ B) :
    value p σ (a + a') = value p σ a + value p σ a' := by
  funext g
  show (valueAt p σ (a + a') g : UnitAddCircle) =
    (valueAt p σ a g : UnitAddCircle) + (valueAt p σ a' g : UnitAddCircle)
  rw [valueAt_add hp ha ha' g, AddCircle.coe_add]

/-- **`Λ` commutes with shifts** (write-up: `lem:reading`(b), digits.tex):
`S^b Λ(a) = Λ(S^b a)`.  (No boundedness is needed in this formulation.)  Used in
strip.tex and criterion.tex. -/
theorem shift_value (a : G → ℤ) (b : G) :
    shift b (value p σ a) = value p σ (shift b a) := by
  funext g
  simp only [shift, value, valueAt]
  congr 2
  funext k
  rw [add_right_comm]

/-- **Bounds for `λ_g(a)` with digits in `[0, p-1]`** (write-up:
`lem:reading`(c), first assertion, digits.tex):
`a_g / p ≤ λ_g(a) ≤ (a_g + 1)/p`.  Used in lifting.tex (`eq:digitbounds`,
`eq:firstdigit`). -/
theorem valueAt_mem_Icc (hp : 2 ≤ p) {a : G → ℤ} (h0 : ∀ g, 0 ≤ a g)
    (h1 : ∀ g, a g ≤ (p : ℤ) - 1) (g : G) :
    valueAt p σ a g ∈ Set.Icc ((a g : ℝ) / p) (((a g : ℝ) + 1) / p) := by
  have hB : ∀ g, |a g| ≤ (p : ℤ) - 1 := fun g ↦ abs_le.mpr ⟨by linarith [h0 g], h1 g⟩
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hstep := valueAt_step (σ := σ) hp ⟨_, hB⟩ g
  have hnn : 0 ≤ valueAt p σ a (g + σ) :=
    tsum_nonneg fun k ↦ mul_nonneg (by exact_mod_cast h0 _) (by positivity)
  have hle : valueAt p σ a (g + σ) ≤ 1 := by
    have := abs_valueAt_le hp hB (g + σ) (σ := σ)
    push_cast at this
    rw [div_self (by linarith)] at this
    exact (abs_le.mp this).2
  have hval : valueAt p σ a g = ((a g : ℝ) + valueAt p σ a (g + σ)) / p := by
    field_simp
    linarith
  rw [hval]
  constructor
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith

/-- **`0 ≤ λ_g(a) < 1`** (write-up: proof of `lem:reading`(c), digits.tex): if
`0 ≤ a ≤ p - 1` and the digits `a_{g+kσ}`, `k ≥ 0`, are not all `p - 1`. -/
theorem valueAt_mem_Ico (hp : 2 ≤ p) {a : G → ℤ} (h0 : ∀ g, 0 ≤ a g)
    (h1 : ∀ g, a g ≤ (p : ℤ) - 1) {g : G} (hne : ∃ k : ℕ, a (g + k • σ) ≠ (p : ℤ) - 1) :
    0 ≤ valueAt p σ a g ∧ valueAt p σ a g < 1 := by
  have hB : ∀ g, |a g| ≤ (p : ℤ) - 1 := fun g ↦ abs_le.mpr ⟨by linarith [h0 g], h1 g⟩
  have hs := summable_valueAt (σ := σ) hp hB g
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : ∀ k : ℕ, (0 : ℝ) < ((p : ℝ) ^ (k + 1))⁻¹ := fun k ↦ by positivity
  constructor
  · exact tsum_nonneg fun k ↦ mul_nonneg (by exact_mod_cast h0 _) (hpos k).le
  · obtain ⟨k₀, hk₀⟩ := hne
    have hG := hasSum_mul_inv_pow_succ hp ((p : ℝ) - 1)
    have hlt := hasSum_lt (i := k₀) (fun k ↦ ?_) ?_ hs.hasSum hG
    · rwa [div_self (by linarith)] at hlt
    · have : (a (g + k • σ) : ℝ) ≤ (p : ℝ) - 1 := by exact_mod_cast h1 _
      exact mul_le_mul_of_nonneg_right this (hpos k).le
    · have : (a (g + k₀ • σ) : ℝ) < (p : ℝ) - 1 := by
        have := lt_of_le_of_ne (h1 (g + k₀ • σ)) hk₀
        exact_mod_cast this
      exact mul_lt_mul_of_pos_right this (hpos k₀)

/-- **`λ_g(a)` is the fractional part of `Λ(a)_g`** (write-up: step in proof of
`lem:reading`(c), digits.tex): if `0 ≤ a ≤ p - 1` and no `a_{g+kσ}`, `k ≥ 0`, are all
equal to `p - 1`, then `0 ≤ λ_g(a) < 1`, so `{Λ(a)_g} = λ_g(a)`. -/
theorem frac_value (hp : 2 ≤ p) {a : G → ℤ} (h0 : ∀ g, 0 ≤ a g)
    (h1 : ∀ g, a g ≤ (p : ℤ) - 1) (hne : ∀ g, ∃ k : ℕ, a (g + k • σ) ≠ (p : ℤ) - 1)
    (g : G) : frac (value p σ a g) = valueAt p σ a g := by
  have h := valueAt_mem_Ico hp h0 h1 (hne g)
  exact frac_eq_of_mem_Ico h.1 h.2 rfl

/-- **Expansion of a value** (write-up: `lem:reading`(c), second assertion, digits.tex):
if `0 ≤ a ≤ p - 1` and there is no `g` with `a_{g+kσ} = p - 1` for all `k ≥ 0`, then
`D(Λ(a)) = a`. -/
theorem digit_value (hp : 2 ≤ p) {a : G → ℤ} (h0 : ∀ g, 0 ≤ a g)
    (h1 : ∀ g, a g ≤ (p : ℤ) - 1) (hne : ∀ g, ∃ k : ℕ, a (g + k • σ) ≠ (p : ℤ) - 1) :
    digit p (value p σ a) = a := by
  have hB : ∀ g, |a g| ≤ (p : ℤ) - 1 := fun g ↦ abs_le.mpr ⟨by linarith [h0 g], h1 g⟩
  funext g
  unfold digit
  rw [frac_value hp h0 h1 hne g, valueAt_step hp ⟨_, hB⟩ g, Int.floor_intCast_add,
    Int.floor_eq_zero_iff.mpr (valueAt_mem_Ico hp h0 h1 (hne (g + σ))), add_zero]

/-- **Every configuration is the value of its expansion** (write-up: `lem:reading`(d),
digits.tex): `Λ(D(x)) = x`. -/
theorem value_digit (hp : 2 ≤ p) {x : G → UnitAddCircle} (hx : x ∈ configurations p σ) :
    value p σ (digit p x) = x := by
  funext g
  show (valueAt p σ (digit p x) g : UnitAddCircle) = x g
  rw [valueAt_digit hp hx g, coe_frac]

end Reading

section Units

/-- **Expansion of `u^{(j)}` at `j`** (write-up: `lem:units`(a),
`D(u^{(j)}) = δ^{(j)}`, digits.tex; needs `p - 1 ≥ 2`). -/
theorem digit_elementaryConfig_self (hp : 3 ≤ p) (j : G) :
    digit p (elementaryConfig p σ j) j = 1 := by
  unfold elementaryConfig
  rw [digit_value (by omega) ?_ ?_ ?_]
  · simp
  · intro g
    split_ifs <;> omega
  · intro g
    split_ifs <;> omega
  · intro g
    exact ⟨0, by split_ifs <;> omega⟩

/-- **Expansion of `u^{(j)}` away from `j`** (write-up: `lem:units`(a),
`D(u^{(j)}) = δ^{(j)}`, digits.tex). -/
theorem digit_elementaryConfig_of_ne (hp : 3 ≤ p) {j g : G} (hg : g ≠ j) :
    digit p (elementaryConfig p σ j) g = 0 := by
  unfold elementaryConfig
  rw [digit_value (by omega) ?_ ?_ ?_]
  · simp [hg]
  · intro g
    split_ifs <;> omega
  · intro g
    split_ifs <;> omega
  · intro g
    exact ⟨0, by split_ifs <;> omega⟩

/-- **Shifts of elementary configurations** (write-up: `lem:units`(a),
digits.tex): `S^b u^{(j)} = u^{(j-b)}`.  Used in lifting.tex. -/
theorem shift_elementaryConfig (b j : G) :
    shift b (elementaryConfig p σ j) = elementaryConfig p σ (j - b) := by
  unfold elementaryConfig
  rw [shift_value]
  congr 1
  funext g
  simp only [shift]
  by_cases h : g + b = j
  · have h' : g = j - b := by rw [← h]; abel
    simp [h']
  · have h' : ¬ g = j - b := fun h' ↦ h (by rw [h']; abel)
    simp [h, h']

/-- `p u^{(j)} = u^{(j-σ)}` (write-up: `lem:units`(a), digits.tex).  Used
in lifting.tex. -/
theorem nsmul_elementaryConfig (hp : 2 ≤ p) (j : G) :
    p • elementaryConfig p σ j = elementaryConfig p σ (j - σ) := by
  have hmem : elementaryConfig p σ j ∈ configurations p σ := by
    unfold elementaryConfig
    exact value_mem_configurations hp ⟨1, fun g ↦ by split_ifs <;> simp⟩
  rw [← shift_eq_nsmul_of_mem_configurations hmem, shift_elementaryConfig]

/-- **Values as combinations of elementary configurations** (write-up:
`lem:units`(b), digits.tex): for finite `G`, `Λ(a) = ∑_j a_j u^{(j)}`.  Used in
lifting.tex. -/
theorem value_eq_sum_elementaryConfig [Fintype G] (hp : 2 ≤ p) (a : G → ℤ) :
    value p σ a = ∑ j, a j • elementaryConfig p σ j := by
  classical
  have hbdd : ∀ b : G → ℤ, ∃ B : ℤ, ∀ g, |b g| ≤ B := fun b ↦
    ⟨∑ g, |b g|, fun g ↦ Finset.single_le_sum (fun i _ ↦ abs_nonneg (b i)) (Finset.mem_univ g)⟩
  have hsmul : ∀ (c : ℤ) (b : G → ℤ), value p σ (c • b) = c • value p σ b := by
    intro c b
    funext g
    have hv : valueAt p σ (c • b) g = (c : ℝ) * valueAt p σ b g := by
      unfold valueAt
      rw [← tsum_mul_left]
      congr 1
      funext k
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul]
      ring
    show (valueAt p σ (c • b) g : UnitAddCircle) = c • (valueAt p σ b g : UnitAddCircle)
    rw [hv, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  have hzero : value p σ (0 : G → ℤ) = 0 := by
    funext g
    simp [value, valueAt]
  have hsum : ∀ (s : Finset G) (f : G → G → ℤ),
      value p σ (∑ j ∈ s, f j) = ∑ j ∈ s, value p σ (f j) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, value_add hp (hbdd _) (hbdd _), ih]
  have ha : a = ∑ j, a j • (fun g : G ↦ if g = j then (1 : ℤ) else 0) := by
    funext g
    simp [Finset.sum_apply]
  conv_lhs => rw [ha, hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hsmul]
  rfl

/-- **Expansion in elementary configurations** (write-up: `lem:units`(b),
digits.tex): for finite `G`, `x = ∑_j D_j(x) u^{(j)}` for every configuration `x`.  Used
in lifting.tex. -/
theorem eq_sum_digit_smul_elementaryConfig [Fintype G] (hp : 2 ≤ p)
    {x : G → UnitAddCircle} (hx : x ∈ configurations p σ) :
    x = ∑ j, digit p x j • elementaryConfig p σ j := by
  conv_lhs => rw [← value_digit hp hx]
  exact value_eq_sum_elementaryConfig hp _

end Units

end DembowskiOstrom
