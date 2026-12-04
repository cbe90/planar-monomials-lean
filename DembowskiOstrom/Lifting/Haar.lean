module

public import Mathlib.Probability.UniformOn
public import Mathlib.Analysis.Fourier.AddCircle
public import DembowskiOstrom.Lifting.Measures

@[expose] public section

/-!
# Haar measures of closed subgroups of `ℝ/ℤ`

Write-up: `lifting.tex`, Section "Probability measures on tori", `eq:haar`, `lem:haar`.

The closed subgroups of `ℝ/ℤ` are `L_h = {u | h u = 0}` for `h ∈ ℕ`: `L_0 = ℝ/ℤ`,
`L_1 = {0}`, and `L_h` is cyclic of order `h` for `h ≥ 1`.  We therefore parametrise
`λ_L` by `h`: `circleHaar 0` is the Lebesgue (= Haar) probability measure on `ℝ/ℤ` and
`circleHaar h`, `h ≥ 1`, is the uniform distribution on `{0, 1/h, …, (h-1)/h}`.
"`L ≠ {0}`" becomes "`h ≠ 1`".
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology ComplexConjugate

/-- The Haar probability measure `λ_{L_h}` of the closed subgroup
`L_h = {u ∈ ℝ/ℤ | h u = 0}` (write-up: Section "Probability measures on tori").
For `h = 0` (so `L_0 = ℝ/ℤ`) it is the Haar measure `AddCircle.haarAddCircle` (Lebesgue
measure); for `h ≥ 1` it is the uniform distribution on the `h` points `l/h`,
`0 ≤ l < h`. -/
noncomputable def circleHaar : ℕ → ProbabilityMeasure UnitAddCircle
  | 0 => ⟨AddCircle.haarAddCircle, inferInstance⟩
  | k + 1 => ⟨(ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1)))).map
      (fun l : Fin (k + 1) => ((((l : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)),
      inferInstance⟩

/-! ### Helpers -/

/-- The integral against the uniform distribution on a finite type is the average. -/
theorem integral_uniformOn_univ {Ω E : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Ω → E) :
    ∫ x, f x ∂(ProbabilityTheory.uniformOn (Set.univ : Set Ω)) =
      ((Fintype.card Ω : ℝ)⁻¹) • ∑ x, f x := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [measureReal_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
    ENNReal.toReal_div]
  simp

/-- The points `l/h` of `L_h`. -/
theorem nsmul_coe_div_eq_zero (h l : ℕ) (hh : 0 < h) :
    h • (((l : ℝ) / (h : ℝ) : ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity : (h : ℝ) ≠ 0)]
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨l, by simp⟩

/-- The Fourier coefficients of the uniform distribution on `{0, 1/h, …, (h-1)/h}`. -/
theorem sum_fourier_div_eq (h : ℕ) (hh : 0 < h) (b : ℤ) :
    ∑ l : Fin h, fourier b ((((l : ℕ) : ℝ) / (h : ℝ) : ℝ) : UnitAddCircle) =
      if (h : ℤ) ∣ b then (h : ℂ) else 0 := by
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * b / h) with hζ
  have hterm : ∀ l : ℕ, fourier b ((((l : ℝ) / (h : ℝ) : ℝ) : UnitAddCircle)) = ζ ^ l := by
    intro l
    rw [fourier_coe_apply, hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun l => ζ ^ l) h]
  have hζn : ζ ^ h = 1 := by
    rw [hζ, ← Complex.exp_nat_mul]
    have : (h : ℂ) * (2 * Real.pi * Complex.I * b / h) = b * (2 * Real.pi * Complex.I) := by
      field_simp
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  split_ifs with hdvd
  · obtain ⟨c, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      rw [hζ]
      have : 2 * Real.pi * Complex.I * ((((h : ℤ) * c : ℤ)) : ℂ) / h =
          c * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      apply hdvd
      refine ⟨m, ?_⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      have : (b : ℂ) = h * m := by
        have e1 : (2 * Real.pi * Complex.I * b / h : ℂ) * h =
            (m * (2 * Real.pi * Complex.I)) * h := by rw [hm]
        rw [div_mul_cancel₀ _ hh'] at e1
        have := mul_left_cancel₀ hpi (e1.trans (by ring :
          (m : ℂ) * (2 * Real.pi * Complex.I) * h = 2 * Real.pi * Complex.I * (m * h)))
        linear_combination this
      exact_mod_cast this
    rw [geom_sum_eq hζ1, hζn, sub_self, zero_div]

/-- `|μ̂(b)| ≤ 1`. -/
theorem norm_circleFourierCoeff_le (μ : ProbabilityMeasure UnitAddCircle) (b : ℤ) :
    ‖circleFourierCoeff μ b‖ ≤ 1 := by
  unfold circleFourierCoeff
  refine (norm_integral_le_of_norm_le_const (μ := (μ : Measure UnitAddCircle)) (C := 1)
    (f := fun u => fourier b u) (Eventually.of_forall fun u => by
      rw [fourier_apply]; exact (Circle.norm_coe _).le)).trans ?_
  simp

/-- The Fourier coefficients of a one-dimensional marginal. -/
theorem circleFourierCoeff_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ϱ : ProbabilityMeasure (ι → UnitAddCircle)) (i : ι) (b : ℤ) :
    circleFourierCoeff (ϱ.map (fun u => u i)) b = torusFourierCoeff ϱ (Pi.single i b) := by
  unfold circleFourierCoeff torusFourierCoeff
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_pi_apply i).aemeasurable
    (fourier b).continuous.aestronglyMeasurable]
  congr 1
  funext u
  rw [mFourier_apply_eq_toCircle, fourier_apply]
  congr 3
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]
  simp

/-! ### `eq:haar`, `lem:haar` -/

/-- **Fourier coefficients of Haar measures** (write-up: `eq:haar`).
`λ̂_{L_h}(b) = 1` if `b u = 0` for all `u ∈ L_h`, i.e. if `h ∣ b`, and `0` otherwise.
(For `h = 0`: `0 ∣ b ↔ b = 0`.) -/
theorem circleFourierCoeff_circleHaar (h : ℕ) (b : ℤ) :
    circleFourierCoeff (circleHaar h) b = if (h : ℤ) ∣ b then 1 else 0 := by
  cases h with
  | zero =>
    have := congrFun (fourierCoeff_const (T := 1) (1 : ℂ)) (-b)
    simp only [fourierCoeff, neg_neg, smul_eq_mul, mul_one] at this
    rw [circleFourierCoeff, circleHaar]
    change ∫ u, fourier b u ∂(AddCircle.haarAddCircle) = _
    rw [this, Pi.single_apply]
    simp [zero_dvd_iff]
  | succ k =>
    rw [circleFourierCoeff, circleHaar]
    change ∫ u, fourier b u ∂((ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1)))).map
      _) = _
    rw [integral_map (Measurable.of_discrete).aemeasurable
      (fourier b).continuous.aestronglyMeasurable, integral_uniformOn_univ,
      sum_fourier_div_eq (k + 1) (Nat.succ_pos k) b]
    simp only [Fintype.card_fin]
    split_ifs
    · rw [Complex.real_smul]
      push_cast
      field_simp
    · simp

/-- The Haar measure of `L_h` is supported on `L_h` (write-up: Section "Probability
measures on tori"; used in the proof of `lem:main`, case `L = L_h`). -/
theorem circleHaar_ae_nsmul_eq_zero (h : ℕ) :
    ∀ᵐ u ∂(circleHaar h : Measure UnitAddCircle), h • u = 0 := by
  cases h with
  | zero => exact Eventually.of_forall fun u => by simp
  | succ k =>
    change ∀ᵐ u ∂((ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1)))).map _), _
    have hms : MeasurableSet {u : UnitAddCircle | (k + 1) • u = 0} :=
      (isClosed_singleton.preimage (continuous_id.nsmul (k + 1))).measurableSet
    rw [ae_map_iff (Measurable.of_discrete).aemeasurable hms]
    exact Eventually.of_forall fun l => nsmul_coe_div_eq_zero (k + 1) l (Nat.succ_pos k)

/-- Points outside `L_h`, and all points if `h = 0`, are null sets for `λ_{L_h}`
(write-up: proof of `lem:main`, step "Passage to the limit": the condition
`λ_L({-2α}) = 0`). -/
theorem circleHaar_singleton_eq_zero (h : ℕ) (u : UnitAddCircle) (hu : h = 0 ∨ h • u ≠ 0) :
    (circleHaar h : Measure UnitAddCircle) {u} = 0 := by
  cases h with
  | zero =>
    change AddCircle.haarAddCircle {u} = 0
    exact measure_singleton u
  | succ k =>
    have hu' : (k + 1) • u ≠ 0 := by
      rcases hu with h | h
      · exact absurd h (Nat.succ_ne_zero k)
      · exact h
    change ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1)))).map _) {u} = 0
    rw [Measure.map_apply (Measurable.of_discrete) (measurableSet_singleton u)]
    convert measure_empty (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1))))
    ext l
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hl
    apply hu'
    rw [← hl]
    exact nsmul_coe_div_eq_zero (k + 1) l (Nat.succ_pos k)

/-- **Haar measures of large cyclic subgroups** (write-up: `lem:haar`(a)).  If
`h_ν → ∞`, then `λ_{L_{h_ν}} → λ_{ℝ/ℤ}` weakly. -/
theorem tendsto_circleHaar_of_tendsto_atTop {h : ℕ → ℕ} (hh : Tendsto h atTop atTop) :
    Tendsto (fun ν => circleHaar (h ν)) atTop (𝓝 (circleHaar 0)) := by
  rw [tendsto_iff_forall_circleFourierCoeff_tendsto]
  intro b
  simp only [circleFourierCoeff_circleHaar, Nat.cast_zero, zero_dvd_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hh.eventually_gt_atTop b.natAbs] with ν hν
  by_cases hb : b = 0
  · simp [hb]
  · have : ¬ ((h ν : ℤ) ∣ b) := by
      intro hd
      have := Int.natAbs_le_of_dvd_ne_zero hd hb
      simp at this
      omega
    simp [hb, this]

/-- **Powers of Fourier coefficients** (write-up: `lem:haar`(b), a simple case of the
Kawada–Itô theorem).  Let `μ` be a probability measure on `ℝ/ℤ` whose Fourier
coefficients are real numbers in `[0,1]` and with `μ̂(1) ≠ 1`.  Then there is `h ≠ 1`
(i.e. a closed subgroup `L = L_h ≠ {0}`) such that `μ̂(b) = 1 ↔ h ∣ b` and
`μ̂(b)^k → λ̂_{L_h}(b)` as `k → ∞`, for every `b ∈ ℤ`.

Deviation: the write-up takes for `L` the closed subgroup generated by `supp μ`; by
`lem:weak`(d) and `eq:haar` this is the `L_h` characterised by `μ̂(b) = 1 ↔ h ∣ b`, which
is the form stated here (only `L ≠ {0}` and the convergence are used later). -/
theorem exists_tendsto_pow_circleFourierCoeff (μ : ProbabilityMeasure UnitAddCircle)
    (hreal : ∀ b : ℤ, ∃ a : ℝ, 0 ≤ a ∧ circleFourierCoeff μ b = a)
    (hone : circleFourierCoeff μ 1 ≠ 1) :
    ∃ h : ℕ, h ≠ 1 ∧ (∀ b : ℤ, circleFourierCoeff μ b = 1 ↔ (h : ℤ) ∣ b) ∧
      ∀ b : ℤ, Tendsto (fun k : ℕ => circleFourierCoeff μ b ^ k) atTop
        (𝓝 (circleFourierCoeff (circleHaar h) b)) := by
  -- the ideal `R = {b | μ̂(b) = 1}` of `ℤ`
  let I : Ideal ℤ :=
    { carrier := {b | ∀ u ∈ (μ : Measure UnitAddCircle).support, b • u = 0}
      add_mem' := fun {a b} ha hb u hu => by
        simp only [Set.mem_ofPred_eq] at ha hb
        rw [add_zsmul, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => zero_zsmul u
      smul_mem' := fun c b hb u hu => by
        simp only [Set.mem_ofPred_eq] at hb
        rw [smul_eq_mul, ← smul_smul, hb u hu, smul_zero] }
  have hI : ∀ b : ℤ, circleFourierCoeff μ b = 1 ↔ b ∈ I := fun b =>
    circleFourierCoeff_eq_one_iff μ b
  set g := Submodule.IsPrincipal.generator I with hg
  refine ⟨g.natAbs, ?_, ?_, ?_⟩
  · intro h1
    apply hone
    rw [hI, Submodule.IsPrincipal.mem_iff_generator_dvd]
    rw [← hg, ← Int.natAbs_dvd_natAbs, h1]
    exact one_dvd _
  · intro b
    rw [hI, Submodule.IsPrincipal.mem_iff_generator_dvd, ← hg, Int.natAbs_dvd]
  · intro b
    have hchar : circleFourierCoeff μ b = 1 ↔ (g.natAbs : ℤ) ∣ b := by
      rw [hI, Submodule.IsPrincipal.mem_iff_generator_dvd, ← hg, Int.natAbs_dvd]
    rw [circleFourierCoeff_circleHaar]
    split_ifs with hd
    · rw [hchar.mpr hd]
      simp
    · obtain ⟨a, ha0, ha⟩ := hreal b
      have hne : a ≠ 1 := fun h1 => hd (hchar.mp (by rw [ha, h1]; simp))
      have hle : a ≤ 1 := by
        have := norm_circleFourierCoeff_le μ b
        rwa [ha, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0] at this
      have hlt : a < 1 := lt_of_le_of_ne hle hne
      rw [ha]
      have := tendsto_pow_atTop_nhds_zero_of_lt_one ha0 hlt
      have := (Complex.continuous_ofReal.tendsto 0).comp this
      simpa [Function.comp_def] using this

/-- **The marginals of `X - X'`** (write-up: proof of `lem:main`, `eq:Wmarginal`).  If a
coordinate of `X` has distribution `λ_{L_h}`, then the same coordinate of `X - X'`
(independent copies) has distribution `λ_{L_h}`, because `|λ̂_{L_h}(b)|² = λ̂_{L_h}(b)`. -/
theorem map_eval_diffLaw_eq_circleHaar {ι : Type*} [Fintype ι]
    (ϱ : ProbabilityMeasure (ι → UnitAddCircle)) (i : ι) (h : ℕ)
    (hϱ : ϱ.map (fun u => u i) = circleHaar h) :
    (diffLaw ϱ).map (fun u => u i) = circleHaar h := by
  classical
  apply eq_of_forall_circleFourierCoeff_eq
  intro b
  rw [circleFourierCoeff_map_eval, torusFourierCoeff_diffLaw, ← circleFourierCoeff_map_eval,
    hϱ, circleFourierCoeff_circleHaar]
  split_ifs <;> simp

end DembowskiOstrom
