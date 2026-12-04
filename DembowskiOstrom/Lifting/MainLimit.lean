module

public import DembowskiOstrom.Lifting.Portmanteau
public import DembowskiOstrom.Lifting.Haar
public import DembowskiOstrom.Configurations.FracBasic
public import DembowskiOstrom.Configurations.FracIneq
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# The main lemma: passage to the limit

Write-up: `lifting.tex`, Section "The main lemma", proof of `lem:main`, steps "Passage to
the limit" (`eq:limitineq`), "The case `L = ℝ/ℤ`" and "The case `L = L_h` with `h ≥ 2`".

These statements only involve probability measures on the torus `(ℝ/ℤ)^m` (the
distributions of the panel `(w_{g_1}, …, w_{g_m})` and of `W = X - X'`), not lifting data.
`λ_L` is `circleHaar h` (see `Haar.lean`).
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-- `ψ_α(u) = min_i (1 - {u_i + 2α})` for `u ∈ (ℝ/ℤ)^m` (write-up: proof of `lem:main`,
step "Passage to the limit"). -/
noncomputable def psiMain {m : ℕ} (α : ℝ) (u : Fin m → UnitAddCircle) : ℝ :=
  ⨅ i, (1 - frac (u i + ((2 * α : ℝ) : UnitAddCircle)))

/-- The left side of `eq:expect`, as a functional of the distribution `π` of the panel
`(w_{g_1}, …, w_{g_m})`: `𝔼 v_{g_1} + 𝔼 t_0 - ℙ(v_{g_1} > 1 - 2δ)`, where
`v_{g_1} = {u_0 + 2α}` and `t_0 = ¼ ψ_α(u)` (write-up: proof of `lem:main`, `eq:expect`). -/
noncomputable def mainFunctional {m : ℕ} [NeZero m] (α δ : ℝ)
    (π : ProbabilityMeasure (Fin m → UnitAddCircle)) : ℝ :=
  (∫ u, frac (u 0 + ((2 * α : ℝ) : UnitAddCircle)) ∂(π : Measure (Fin m → UnitAddCircle))) +
    (1 / 4) * (∫ u, psiMain α u ∂(π : Measure (Fin m → UnitAddCircle))) -
    (π : Measure (Fin m → UnitAddCircle)).real
      {u | 1 - 2 * δ < frac (u 0 + ((2 * α : ℝ) : UnitAddCircle))}

/-- The left side of `eq:limitineq`: `𝔼 {W_1 + 2α} + ¼ 𝔼 ψ_α(W)` for `W` with distribution
`ω` (write-up: proof of `lem:main`). -/
noncomputable def mainLimitFunctional {m : ℕ} [NeZero m] (α : ℝ)
    (ω : ProbabilityMeasure (Fin m → UnitAddCircle)) : ℝ :=
  (∫ u, frac (u 0 + ((2 * α : ℝ) : UnitAddCircle)) ∂(ω : Measure (Fin m → UnitAddCircle))) +
    (1 / 4) * (∫ u, psiMain α u ∂(ω : Measure (Fin m → UnitAddCircle)))

/-! ### Helpers: `{·}`, `ψ_α` -/

section FracFacts

/-- The fractional part `{ξ}` is a measurable function on `ℝ/ℤ`. -/
theorem measurable_frac : Measurable frac :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

/-- The fractional part `{ξ}` is continuous at every `ξ ≠ 0`. -/
theorem continuousAt_frac_of_ne_zero {ξ : UnitAddCircle} (hξ : ξ ≠ 0) : ContinuousAt frac ξ := by
  have : ξ ≠ ((0 : ℝ) : UnitAddCircle) := by simpa using hξ
  exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 this)

/-- `‖ξ‖ ≤ 1 - {ξ}`. -/
theorem norm_le_one_sub_frac (ξ : UnitAddCircle) : ‖ξ‖ ≤ 1 - frac ξ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  change ‖(x : UnitAddCircle)‖ ≤ 1 - frac (x : UnitAddCircle)
  rw [frac_coe, UnitAddCircle.norm_eq]
  calc |x - round x| ≤ |x - ((⌊x⌋ + 1 : ℤ) : ℝ)| := round_le x _
    _ = 1 - Int.fract x := by
      rw [Int.fract]
      push_cast
      rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one x])]
      ring

/-- `{x} = x` for `x ∈ [0, 1)`. -/
theorem frac_coe_of_mem_Ico {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : frac (x : UnitAddCircle) = x :=
  frac_eq_of_mem_Ico h0 h1 rfl

/-- `∫ {u + c} dλ = 1/2` for the Lebesgue measure `λ` on `ℝ/ℤ`. -/
theorem integral_frac_add_haarAddCircle (s : ℝ) :
    ∫ u, frac (u + (s : UnitAddCircle)) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      1 / 2 := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← UnitAddCircle.intervalIntegral_preimage (-s)]
  have h1 : ∀ a : ℝ, frac ((a : UnitAddCircle) + (s : UnitAddCircle)) = Int.fract (a + s) := by
    intro a; rw [← AddCircle.coe_add, frac_coe]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_add_right (fun x => Int.fract x) s]
  simp only [neg_add_cancel, neg_add_cancel_comm]
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Set.uIoc (0 : ℝ) 1 → Int.fract x = x := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with x hx hxI
    rw [Set.uIoc_of_le zero_le_one] at hxI
    have hx1 : x ≠ 1 := hx
    exact Int.fract_eq_self.mpr ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx1⟩
  rw [intervalIntegral.integral_congr_ae hae, integral_id]
  norm_num

end FracFacts

section Psi

variable {m : ℕ}

/-- `ψ_α(u) ≤ 1 - {u_i + 2α}`. -/
theorem psiMain_le (α : ℝ) (u : Fin m → UnitAddCircle) (i : Fin m) :
    psiMain α u ≤ 1 - frac (u i + ((2 * α : ℝ) : UnitAddCircle)) :=
  ciInf_le (Set.finite_range _).bddBelow i

/-- `ψ_α ≥ 0`. -/
theorem psiMain_nonneg [NeZero m] (α : ℝ) (u : Fin m → UnitAddCircle) : 0 ≤ psiMain α u :=
  le_ciInf fun i => by linarith [frac_lt_one (u i + ((2 * α : ℝ) : UnitAddCircle))]

/-- `|ψ_α| ≤ 1`. -/
theorem abs_psiMain_le [NeZero m] (α : ℝ) (u : Fin m → UnitAddCircle) : |psiMain α u| ≤ 1 := by
  rw [abs_of_nonneg (psiMain_nonneg α u)]
  exact (psiMain_le α u 0).trans (by linarith [frac_nonneg (u 0 + ((2 * α : ℝ) : UnitAddCircle))])

/-- `ψ_α` is measurable. -/
theorem measurable_psiMain (α : ℝ) : Measurable (psiMain (m := m) α) :=
  Measurable.iInf fun i => measurable_const.sub
    (measurable_frac.comp ((measurable_pi_apply i).add_const _))

/-- `ψ_α` as a finite infimum. -/
theorem psiMain_eq_inf' [NeZero m] (α : ℝ) (u : Fin m → UnitAddCircle) :
    psiMain α u = Finset.univ.inf' Finset.univ_nonempty
      (fun i => 1 - frac (u i + ((2 * α : ℝ) : UnitAddCircle))) := by
  rw [Finset.inf'_eq_csInf_image, Finset.coe_univ, Set.image_univ]
  rfl

/-- `ψ_α` is continuous at every `u` with `u_i ≠ -2α` for all `i`. -/
theorem continuousAt_psiMain [NeZero m] (α : ℝ) {u : Fin m → UnitAddCircle}
    (hu : ∀ i, u i + ((2 * α : ℝ) : UnitAddCircle) ≠ 0) : ContinuousAt (psiMain α) u := by
  have heq : psiMain (m := m) α = fun v => Finset.univ.inf' Finset.univ_nonempty
      (fun i => 1 - frac (v i + ((2 * α : ℝ) : UnitAddCircle))) := by
    funext v; exact psiMain_eq_inf' α v
  rw [heq]
  refine ContinuousAt.finset_inf'_apply Finset.univ_nonempty fun i _ => ?_
  exact continuousAt_const.sub (ContinuousAt.comp
    (f := fun v : Fin m → UnitAddCircle => v i + ((2 * α : ℝ) : UnitAddCircle))
    (continuousAt_frac_of_ne_zero (hu i))
    ((continuous_apply i).add continuous_const : Continuous fun v : Fin m → UnitAddCircle =>
      v i + ((2 * α : ℝ) : UnitAddCircle)).continuousAt)

/-- `ψ_α(u) ≥ ψ_0(u) - 2α` for `α ≥ 0`, `2α < 1`. -/
theorem psiMain_ge_sub [NeZero m] {α : ℝ} (hα : 0 ≤ α) (hα1 : 2 * α < 1)
    (u : Fin m → UnitAddCircle) : psiMain 0 u - 2 * α ≤ psiMain α u := by
  refine le_ciInf fun i => ?_
  have h1 := psiMain_le 0 u i
  have h2 := frac_add_le (u i) ((2 * α : ℝ) : UnitAddCircle)
  rw [frac_coe_of_mem_Ico (by linarith) hα1] at h2
  simp only [mul_zero, QuotientAddGroup.mk_zero, add_zero] at h1
  linarith

end Psi

/-- `ψ_α` is integrable for every probability measure. -/
theorem integrable_psiMain {m : ℕ} [NeZero m] (α : ℝ)
    (ω : ProbabilityMeasure (Fin m → UnitAddCircle)) :
    Integrable (psiMain (m := m) α) (ω : Measure (Fin m → UnitAddCircle)) :=
  Integrable.of_bound (measurable_psiMain α).aestronglyMeasurable 1
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact abs_psiMain_le α u)

/-- `𝔼 {W_1 + c} = ∫ {x + c} dμ₀` if `μ₀` is the distribution of `W_1`. -/
theorem integral_frac_add_eq_of_map {m : ℕ} (ω : ProbabilityMeasure (Fin m → UnitAddCircle))
    (i : Fin m) (c : UnitAddCircle) :
    ∫ u, frac (u i + c) ∂(ω : Measure (Fin m → UnitAddCircle)) =
      ∫ x, frac (x + c) ∂(ω.map (fun u => u i) : Measure UnitAddCircle) := by
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_pi_apply i).aemeasurable
    (measurable_frac.comp (measurable_add_const c)).aestronglyMeasurable]

/-! ### Passage to the limit and the two cases -/

/-- **Passage to the limit** (write-up: proof of `lem:main`, step "Passage to the limit",
`eq:limitineq`).  Let the panel distributions `π_ν` converge weakly to `ω`, let `α ∈ (0,1/2)`
be such that no coordinate of `ω` has an atom at `-2α`, and suppose that for every
`δ ∈ (0, α/2]` the inequality `eq:expect` holds for all large `ν` with an error `e_ν → 0`.
Then `𝔼 {W_1 + 2α} + ¼ 𝔼 ψ_α(W) ≤ 1/2 + α` for `W ∼ ω`.  (Uses `lem:weak`(c) for the
a.e.-continuous functions `{u_1 + 2α}`, `ψ_α` and the closed sets
`{‖u_1 + 2α‖ ≤ 2δ}`, then `δ → 0`.) -/
theorem main_limitIneq_of_tendsto {m : ℕ} [NeZero m]
    {π : ℕ → ProbabilityMeasure (Fin m → UnitAddCircle)}
    {ω : ProbabilityMeasure (Fin m → UnitAddCircle)} (hπ : Tendsto π atTop (𝓝 ω))
    {α : ℝ} (hα : 0 < α) (_hα' : α < 1 / 2)
    (hatom : ∀ i, (ω : Measure (Fin m → UnitAddCircle))
      {u | u i = ((-(2 * α) : ℝ) : UnitAddCircle)} = 0)
    (hexp : ∀ δ : ℝ, 0 < δ → δ ≤ α / 2 → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ ν in atTop, mainFunctional α δ (π ν) ≤ 1 / 2 + α + e ν) :
    mainLimitFunctional α ω ≤ 1 / 2 + α := by
  set c : UnitAddCircle := ((2 * α : ℝ) : UnitAddCircle) with hc
  have hnull : ∀ i, (ω : Measure (Fin m → UnitAddCircle)) {u | u i + c = 0} = 0 := by
    intro i
    refine measure_mono_null (fun u hu => ?_) (hatom i)
    simp only [Set.mem_ofPred_eq] at hu ⊢
    rw [AddCircle.coe_neg, ← hc]
    exact eq_neg_of_add_eq_zero_left hu
  have hae : ∀ᵐ u ∂(ω : Measure (Fin m → UnitAddCircle)), ∀ i, u i + c ≠ 0 := by
    rw [ae_all_iff]
    intro i
    exact measure_mono_null (fun u hu => by simpa using hu) (hnull i)
  -- the two integrals converge (`lem:weak`(c))
  have hmeas1 : Measurable fun u : Fin m → UnitAddCircle => frac (u 0 + c) :=
    measurable_frac.comp ((measurable_pi_apply 0).add_const _)
  have hT1 := tendsto_integral_of_tendsto_of_ae_continuousAt hπ hmeas1 (C := 1)
    (fun u => by
      rw [abs_of_nonneg (frac_nonneg _)]; exact (frac_lt_one _).le)
    (hae.mono fun u hu => ContinuousAt.comp
      (f := fun v : Fin m → UnitAddCircle => v 0 + c)
      (continuousAt_frac_of_ne_zero (hu 0))
      ((continuous_apply 0).add continuous_const : Continuous fun v : Fin m → UnitAddCircle =>
        v 0 + c).continuousAt)
  have hT2 := tendsto_integral_of_tendsto_of_ae_continuousAt hπ (measurable_psiMain α) (C := 1)
    (abs_psiMain_le α) (hae.mono fun u hu => continuousAt_psiMain α hu)
  -- the inequality for fixed `δ`
  have hδ : ∀ δ : ℝ, 0 < δ → δ ≤ α / 2 →
      mainLimitFunctional α ω -
        (ω : Measure (Fin m → UnitAddCircle)).real {u | ‖u 0 + c‖ ≤ 2 * δ} ≤ 1 / 2 + α := by
    intro δ hδ0 hδα
    obtain ⟨e, he, hev⟩ := hexp δ hδ0 hδα
    set A : Set (Fin m → UnitAddCircle) := {u | ‖u 0 + c‖ ≤ 2 * δ} with hA
    have hAc : IsClosed A :=
      isClosed_le (continuous_norm.comp ((continuous_apply 0).add continuous_const))
        continuous_const
    have hsub : {u : Fin m → UnitAddCircle | 1 - 2 * δ < frac (u 0 + c)} ⊆ A := by
      intro u hu
      simp only [Set.mem_ofPred_eq, hA] at hu ⊢
      have := norm_le_one_sub_frac (u 0 + c)
      linarith
    refine le_of_forall_pos_lt_add fun η' hη' => ?_
    set η := η' / 4 with hηdef
    have hη : 0 < η := by positivity
    have h1 := hT1.eventually (lt_mem_nhds (sub_lt_self _ hη))
    have h2 := hT2.eventually (lt_mem_nhds (sub_lt_self _ hη))
    have h3 : ∀ᶠ ν in atTop, (π ν : Measure (Fin m → UnitAddCircle)) A <
        (ω : Measure (Fin m → UnitAddCircle)) A + ENNReal.ofReal η :=
      eventually_lt_of_limsup_lt (lt_of_le_of_lt
        (limsup_measure_le_of_tendsto_of_isClosed hπ hAc)
        (ENNReal.lt_add_right (measure_ne_top _ _) (by simpa using hη)))
    have h4 : ∀ᶠ ν in atTop, e ν < η := he.eventually (gt_mem_nhds hη)
    obtain ⟨ν, h1ν, h2ν, h3ν, h4ν, h5ν⟩ := (h1.and (h2.and (h3.and (h4.and hev)))).exists
    have h3ν' : (π ν : Measure (Fin m → UnitAddCircle)).real A <
        (ω : Measure (Fin m → UnitAddCircle)).real A + η := by
      have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _)
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)).mpr h3ν
      rwa [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hη.le] at this
    have hB : (π ν : Measure (Fin m → UnitAddCircle)).real
        {u | 1 - 2 * δ < frac (u 0 + c)} ≤ (π ν : Measure (Fin m → UnitAddCircle)).real A :=
      measureReal_mono hsub
    simp only [mainFunctional, mainLimitFunctional] at h5ν ⊢
    rw [← hc] at h5ν
    nlinarith
  -- `δ → 0`
  refine le_of_forall_pos_lt_add fun η hη => ?_
  set s : ℕ → Set (Fin m → UnitAddCircle) :=
    fun n => {u | ‖u 0 + c‖ ≤ 2 * (α / 2 / (n + 1))} with hs
  have hsm : ∀ n, NullMeasurableSet (s n) (ω : Measure (Fin m → UnitAddCircle)) := fun n =>
    (isClosed_le (continuous_norm.comp ((continuous_apply 0).add continuous_const))
      continuous_const).measurableSet.nullMeasurableSet
  have hanti : Antitone s := by
    intro n n' hnn' u hu
    simp only [hs, Set.mem_ofPred_eq] at hu ⊢
    refine hu.trans ?_
    gcongr
  have hinter : (⋂ n, s n) ⊆ {u | u 0 + c = 0} := by
    intro u hu
    simp only [Set.mem_iInter, hs, Set.mem_ofPred_eq] at hu
    simp only [Set.mem_ofPred_eq]
    refine norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _))
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (α / ε)
    refine (hu n).trans ?_
    have h2 : 2 * (α / 2 / (n + 1)) = α / (n + 1) := by ring
    have : α / (n + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hn
      nlinarith
    linarith
  have hlim := tendsto_measure_iInter_atTop hsm hanti ⟨0, measure_ne_top _ _⟩
  rw [measure_mono_null hinter (hnull 0)] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))).exists
  have hn' : (ω : Measure (Fin m → UnitAddCircle)).real (s n) < η := by
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hn
    rwa [ENNReal.toReal_ofReal hη.le] at this
  have := hδ (α / 2 / (n + 1)) (by positivity)
    (div_le_self (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
  simp only [hs] at hn'
  linarith

/-- **The case `L = ℝ/ℤ`** (write-up: proof of `lem:main`).  If the first coordinate of
`W ∼ ω` is uniformly distributed on `ℝ/ℤ`, then `eq:limitineq` cannot hold for all
`α ∈ (0, 1/2)`: it would give `𝔼 ψ_α(W) ≤ 4α`, and by dominated convergence
`𝔼 ψ_0(W) = 0`, whereas `ψ_0 > 0`. -/
theorem main_false_of_limitIneq_circle {m : ℕ} [NeZero m]
    (ω : ProbabilityMeasure (Fin m → UnitAddCircle))
    (hmarg : ω.map (fun u => u 0) = circleHaar 0)
    (hineq : ∀ α : ℝ, 0 < α → α < 1 / 2 → mainLimitFunctional α ω ≤ 1 / 2 + α) : False := by
  have hfrac : ∀ α : ℝ,
      ∫ u, frac (u 0 + ((2 * α : ℝ) : UnitAddCircle)) ∂(ω : Measure (Fin m → UnitAddCircle)) =
        1 / 2 := by
    intro α
    rw [integral_frac_add_eq_of_map, hmarg]
    exact integral_frac_add_haarAddCircle (2 * α)
  have hpos : 0 < ∫ u, psiMain 0 u ∂(ω : Measure (Fin m → UnitAddCircle)) := by
    rw [integral_pos_iff_support_of_nonneg (psiMain_nonneg 0) (integrable_psiMain 0 ω)]
    have : Function.support (psiMain (m := m) 0) = Set.univ := by
      ext u
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      rw [psiMain_eq_inf']
      refine ((Finset.lt_inf'_iff _).mpr fun i _ => ?_).ne'
      linarith [frac_lt_one (u i + ((2 * (0 : ℝ) : ℝ) : UnitAddCircle))]
    rw [this]
    simp
  have hle : ∀ α : ℝ, 0 < α → α < 1 / 4 →
      ∫ u, psiMain 0 u ∂(ω : Measure (Fin m → UnitAddCircle)) ≤ 6 * α := by
    intro α h0 h1
    have h := hineq α h0 (by linarith)
    simp only [mainLimitFunctional] at h
    rw [hfrac] at h
    have hge : ∫ u, (psiMain 0 u - 2 * α) ∂(ω : Measure (Fin m → UnitAddCircle)) ≤
        ∫ u, psiMain α u ∂(ω : Measure (Fin m → UnitAddCircle)) :=
      integral_mono ((integrable_psiMain 0 ω).sub (integrable_const (2 * α)))
        (integrable_psiMain α ω) (fun u => psiMain_ge_sub h0.le (by linarith) u)
    rw [integral_sub (integrable_psiMain 0 ω) (integrable_const _)] at hge
    simp only [integral_const, probReal_univ, one_smul] at hge
    linarith
  set I := ∫ u, psiMain 0 u ∂(ω : Measure (Fin m → UnitAddCircle))
  have := hle (min (1 / 8) (I / 12)) (lt_min (by norm_num) (by positivity))
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have := min_le_right (1 / 8) (I / 12)
  linarith

/-- **The case `L = L_h`, `h ≥ 2`** (write-up: proof of `lem:main`).  Let `X, X'` be
independent with distribution `ϱ`, all of whose coordinates are uniform on `L_h`, and
`W = X - X'`.  Then `eq:limitineq` cannot hold for all `α ∈ (0, 1/(2h))`: it would give
`ℙ(W = 0) = 0`, whereas `ℙ(W = 0) = ∑_u ϱ({u})² > 0` as `ϱ` lives on the finite set
`L_h^m`. -/
theorem main_false_of_limitIneq_cyclic {m : ℕ} [NeZero m] {h : ℕ} (hh : 2 ≤ h)
    (ϱ : ProbabilityMeasure (Fin m → UnitAddCircle))
    (hmarg : ∀ i, ϱ.map (fun u => u i) = circleHaar h)
    (hineq : ∀ α : ℝ, 0 < α → α < 1 / (2 * h) →
      mainLimitFunctional α (diffLaw ϱ) ≤ 1 / 2 + α) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  set W := diffLaw ϱ with hW
  set f : Fin (k + 1) → UnitAddCircle :=
    fun l => ((((l : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle) with hf
  -- `𝔼 {W_1 + 2α}`
  have hfrac : ∀ α : ℝ, 0 ≤ α → α < 1 / (2 * ((k : ℝ) + 1)) →
      ∫ u, frac (u 0 + ((2 * α : ℝ) : UnitAddCircle)) ∂(W : Measure (Fin m → UnitAddCircle)) =
        k / (2 * ((k : ℝ) + 1)) + 2 * α := by
    intro α h0 h1
    rw [integral_frac_add_eq_of_map, hW, map_eval_diffLaw_eq_circleHaar ϱ 0 (k + 1) (hmarg 0)]
    change ∫ x, frac (x + _) ∂((ProbabilityTheory.uniformOn
      (Set.univ : Set (Fin (k + 1)))).map f) = _
    have hmap := integral_map (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1))))
      (φ := f) (Measurable.of_discrete).aemeasurable
      (f := fun x => frac (x + ((2 * α : ℝ) : UnitAddCircle)))
      (measurable_frac.comp (measurable_add_const _)).aestronglyMeasurable
    erw [hmap, integral_uniformOn_univ]
    have hterm : ∀ l : Fin (k + 1), frac (f l + ((2 * α : ℝ) : UnitAddCircle)) =
        (l : ℕ) / ((k : ℝ) + 1) + 2 * α := by
      intro l
      rw [hf]
      simp only
      rw [← AddCircle.coe_add]
      have hl : ((l : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp l.isLt
      have hk0 : (0 : ℝ) < k + 1 := by positivity
      have hx0 : (0 : ℝ) ≤ ((l : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) + 2 * α := by positivity
      have hx1 : ((l : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) + 2 * α < 1 := by
        push_cast
        have : ((l : ℕ) : ℝ) / ((k : ℝ) + 1) ≤ k / (k + 1) := by gcongr
        have : (k : ℝ) / (k + 1) + 1 / (k + 1) = 1 := by field_simp
        have : 2 * α < 1 / (k + 1) := by
          have := h1
          rw [lt_div_iff₀ (by positivity)] at this ⊢
          linarith
        linarith
      rw [frac_coe_of_mem_Ico hx0 hx1]
      push_cast
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun l => (l : ℝ)) (k + 1)]
    have hN : (∑ i ∈ Finset.range (k + 1), (i : ℝ)) * 2 = ((k : ℝ) + 1) * k := by
      have := Finset.sum_range_id_mul_two (k + 1)
      rw [Nat.add_sub_cancel] at this
      rw [← Nat.cast_sum]
      exact_mod_cast this
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    linarith
  -- `ℙ(W = 0) > 0`
  have hP : 0 < (W : Measure (Fin m → UnitAddCircle)).real {0} := by
    set S : Set (Fin m → UnitAddCircle) := Set.pi Set.univ fun _ => Set.range f with hS
    have hSfin : S.Finite := Set.Finite.pi fun _ => Set.finite_range f
    have hSc : (ϱ : Measure (Fin m → UnitAddCircle)) Sᶜ = 0 := by
      have : Sᶜ ⊆ ⋃ i, (fun u : Fin m → UnitAddCircle => u i) ⁻¹' (Set.range f)ᶜ := by
        intro u hu
        simp only [hS, Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies,
          not_forall] at hu
        obtain ⟨i, hi⟩ := hu
        exact Set.mem_iUnion.mpr ⟨i, hi⟩
      refine measure_mono_null this (measure_iUnion_null fun i => ?_)
      have hmeas : MeasurableSet (Set.range f)ᶜ := (Set.finite_range f).measurableSet.compl
      rw [← Measure.map_apply (measurable_pi_apply i) hmeas]
      change ((ϱ.map fun u => u i : ProbabilityMeasure UnitAddCircle) :
        Measure UnitAddCircle) (Set.range f)ᶜ = 0
      rw [hmarg i]
      change ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1)))).map f)
        (Set.range f)ᶜ = 0
      rw [Measure.map_apply (Measurable.of_discrete) hmeas]
      convert measure_empty (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin (k + 1))))
      ext l
      simp
    have hS1 : (ϱ : Measure (Fin m → UnitAddCircle)) S ≠ 0 := by
      intro h0
      have := measure_union_le (μ := (ϱ : Measure (Fin m → UnitAddCircle))) S Sᶜ
      rw [Set.union_compl_self, measure_univ, h0, hSc, add_zero] at this
      exact absurd this (by norm_num)
    obtain ⟨u₀, -, hu₀⟩ : ∃ u ∈ S, (ϱ : Measure (Fin m → UnitAddCircle)) {u} ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hS1
      rw [← Set.biUnion_of_singleton S]
      exact (measure_biUnion_null_iff hSfin.countable).mpr hcon
    have hW0 : (W : Measure (Fin m → UnitAddCircle)) {0} ≠ 0 := by
      rw [hW, diffLaw, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (by fun_prop) (measurableSet_singleton 0),
        ProbabilityMeasure.toMeasure_prod]
      refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (s := {u₀} ×ˢ {u₀}) ?_))
      · rw [Measure.prod_prod]
        exact ENNReal.mul_pos hu₀ hu₀
      · rintro ⟨a, b⟩ ⟨ha, hb⟩
        simp only [Set.mem_singleton_iff] at ha hb
        simp [ha, hb]
    exact ENNReal.toReal_pos hW0 (measure_ne_top _ _)
  -- `𝔼 ψ_α(W) ≥ ℙ(W = 0)/2`
  have hψ : ∀ α : ℝ, 0 < α → α ≤ 1 / 4 →
      (W : Measure (Fin m → UnitAddCircle)).real {0} * (1 / 2) ≤
        ∫ u, psiMain α u ∂(W : Measure (Fin m → UnitAddCircle)) := by
    intro α h0 h1
    rw [← smul_eq_mul, ← integral_indicator_const _ (measurableSet_singleton 0)]
    refine integral_mono ((integrable_const _).indicator (measurableSet_singleton 0))
      (integrable_psiMain α W) fun u => ?_
    by_cases hu : u = 0
    · subst hu
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
      refine le_ciInf fun i => ?_
      simp only [Pi.zero_apply, zero_add]
      rw [frac_coe_of_mem_Ico (by linarith) (by linarith)]
      linarith
    · rw [Set.indicator_of_notMem (by simpa using hu)]
      exact psiMain_nonneg α u
  -- conclusion
  set P := (W : Measure (Fin m → UnitAddCircle)).real {0}
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  set η := min (1 / (4 * ((k : ℝ) + 1))) (P / 16) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  have hη1 : η ≤ 1 / (4 * ((k : ℝ) + 1)) := min_le_left _ _
  have hη2 : η ≤ P / 16 := min_le_right _ _
  set α := 1 / (2 * ((k : ℝ) + 1)) - η with hα
  have hq : 1 / (4 * ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) / 2 := by field_simp; ring
  have hα0 : 0 < α := by rw [hq] at hη1; linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity]
  have hα1 : α < 1 / (2 * ((k : ℝ) + 1)) := by linarith
  have hhalf : 1 / (2 * ((k : ℝ) + 1)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hineqα := hineq α hα0 (by push_cast; exact hα1)
  simp only [mainLimitFunctional] at hineqα
  rw [hfrac α hα0.le hα1] at hineqα
  have hψα := hψ α hα0 (by linarith)
  have hid : (1 : ℝ) / 2 - k / (2 * ((k : ℝ) + 1)) = 1 / (2 * ((k : ℝ) + 1)) := by
    field_simp; ring
  nlinarith

end DembowskiOstrom
