module

public import DembowskiOstrom.Lifting.Portmanteau
public import DembowskiOstrom.Lifting.Haar

@[expose] public section

/-!
# The inequality for the circulant: the limit measure and the approximation of `ϑ_*`

Write-up: `lifting.tex`, Section "The inequality for the circulant", proof of
`prop:transfer`, steps "A limit measure" (`eq:char`, `eq:eventually`, `eq:annihilate`),
"Invariance of `μ`" and "Approximation of `ϑ_*`" (`eq:approx`).

For `h_ν ∈ (ℤ/t_νℤ)^s` let `ϑ_ν = (h_{1,ν}/t_ν, …, h_{s,ν}/t_ν) ∈ (ℝ/ℤ)^s` and
`μ_ν = transferOrbitLaw (h_ν)` the uniform distribution on the multiples of `ϑ_ν`.  The
three steps are stated for a sequence along which `μ_ν → μ`; they are assembled into
`exists_subseq_approx` in `Transfer.lean`.
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-- The uniform distribution `μ_ν` on the finite subgroup `{q ϑ : q ∈ ℤ}` of `(ℝ/ℤ)^s`,
`ϑ = (h_1/t, …, h_s/t)`, realised as the law of `q ϑ` for `q` uniform on
`{0, …, t-1}` (write-up: proof of `prop:transfer`, step "A limit measure"; since
`t ϑ = 0`, every element of the subgroup is hit equally often). -/
noncomputable def transferOrbitLaw {t : ℕ} [NeZero t] {s : ℕ} (hs : Fin s → ZMod t) :
    ProbabilityMeasure (Fin s → UnitAddCircle) :=
  ProbabilityMeasure.map
    ⟨ProbabilityTheory.uniformOn (Set.univ : Set (Fin t)), inferInstance⟩
    fun q i => ((((q : ℕ) : ℝ) * ((hs i).val : ℝ) / t : ℝ) : UnitAddCircle)

/-! ### Helpers -/

/-- The points `q ϑ` of the orbit: `(q h_i / t) = q • (h_i / t)` in `ℝ/ℤ`. -/
theorem coe_mul_div_eq_nsmul (q : ℕ) (h t : ℝ) :
    ((q * h / t : ℝ) : UnitAddCircle) = q • ((h / t : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_assoc]

/-- `t • (h / t) = 0` in `ℝ/ℤ` for natural `h`, `t ≠ 0`. -/
theorem nsmul_coe_val_div_eq_zero (h t : ℕ) (ht : t ≠ 0) :
    t • (((h : ℝ) / t : ℝ) : UnitAddCircle) = 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast ht)]
  rw [AddCircle.coe_eq_zero_iff]
  exact ⟨h, by simp⟩

/-- `∑_{q < t} ζ^q = t` if `ζ = 1` and `0` if `ζ^t = 1 ≠ ζ`. -/
theorem sum_pow_eq_ite {t : ℕ} (ζ : ℂ) (ht : ζ ^ t = 1) :
    ∑ q ∈ Finset.range t, ζ ^ q = if ζ = 1 then (t : ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · rw [geom_sum_eq h, ht, sub_self, zero_div]

/-- A point of the orbit of `ϑ_ν` lies in every open set of positive `μ_ν`-measure. -/
theorem exists_mem_of_transferOrbitLaw_pos {t : ℕ} [NeZero t] {s : ℕ} (hs : Fin s → ZMod t)
    {O : Set (Fin s → UnitAddCircle)} (hO : MeasurableSet O)
    (hpos : 0 < (transferOrbitLaw hs : Measure (Fin s → UnitAddCircle)) O) :
    ∃ q : Fin t, (fun i => ((((q : ℕ) : ℝ) * ((hs i).val : ℝ) / t : ℝ) : UnitAddCircle)) ∈ O := by
  by_contra hcon
  push Not at hcon
  apply hpos.ne'
  change ((ProbabilityTheory.uniformOn (Set.univ : Set (Fin t))).map _) O = 0
  rw [Measure.map_apply Measurable.of_discrete hO]
  convert measure_empty (μ := ProbabilityTheory.uniformOn (Set.univ : Set (Fin t)))
  ext q
  simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
  exact hcon q

/-! ### The limit measure and the approximation of `ϑ_*` -/

/-- **Fourier coefficients of `μ_ν`** (write-up: `eq:char`).  `μ̂_ν(m) = 1` if
`m · ϑ_ν = 0` in `ℝ/ℤ` and `0` otherwise. -/
theorem torusFourierCoeff_transferOrbitLaw {t : ℕ} [NeZero t] {s : ℕ} (hs : Fin s → ZMod t)
    (m : Fin s → ℤ) :
    torusFourierCoeff (transferOrbitLaw hs) m =
      if (∑ i, m i • ((((hs i).val : ℝ) / t : ℝ) : UnitAddCircle)) = 0 then 1 else 0 := by
  set A : UnitAddCircle := ∑ i, m i • ((((hs i).val : ℝ) / t : ℝ) : UnitAddCircle) with hA
  have ht0 : t ≠ 0 := NeZero.ne t
  unfold torusFourierCoeff transferOrbitLaw
  change ∫ u, UnitAddTorus.mFourier m u ∂((ProbabilityTheory.uniformOn
    (Set.univ : Set (Fin t))).map _) = _
  rw [integral_map (Measurable.of_discrete).aemeasurable
    (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable, integral_uniformOn_univ]
  have hterm : ∀ q : Fin t, UnitAddTorus.mFourier m
      (fun i => ((((q : ℕ) : ℝ) * ((hs i).val : ℝ) / t : ℝ) : UnitAddCircle)) =
        (AddCircle.toCircle A : ℂ) ^ (q : ℕ) := by
    intro q
    rw [mFourier_apply_eq_toCircle]
    simp_rw [coe_mul_div_eq_nsmul]
    rw [show ∑ i, m i • (q : ℕ) • ((((hs i).val : ℝ) / t : ℝ) : UnitAddCircle) =
        (q : ℕ) • A by rw [hA, Finset.smul_sum]; congr 1; funext i; rw [smul_comm]]
    rw [AddCircle.toCircle_nsmul, Circle.coe_pow]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun q => (AddCircle.toCircle A : ℂ) ^ q) t]
  have htA : (AddCircle.toCircle A : ℂ) ^ t = 1 := by
    rw [← Circle.coe_pow, ← AddCircle.toCircle_nsmul, hA, Finset.smul_sum]
    have : ∀ i, t • m i • ((((hs i).val : ℝ) / t : ℝ) : UnitAddCircle) = 0 := by
      intro i; rw [smul_comm, nsmul_coe_val_div_eq_zero _ _ ht0, smul_zero]
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_const_zero, AddCircle.toCircle_zero,
      Circle.coe_one]
  rw [sum_pow_eq_ite _ htA, Fintype.card_fin]
  by_cases h0 : A = 0
  · have h1 : (AddCircle.toCircle A : ℂ) = 1 := by
      rw [h0, AddCircle.toCircle_zero, Circle.coe_one]
    simp only [h1, ↓reduceIte]
    simp only [h0, ↓reduceIte]
    rw [Complex.real_smul]
    push_cast
    field_simp
  · have h1 : (AddCircle.toCircle A : ℂ) ≠ 1 := by rwa [Ne, toCircle_eq_one_iff]
    simp only [h1, h0, ↓reduceIte, smul_zero]

/-- **The limit measure and the annihilator** (write-up: proof of `prop:transfer`, step
"A limit measure", `eq:eventually` and `eq:annihilate`).  If `μ_ν → μ`, then every Fourier
coefficient of `μ` is `0` or `1`, and there is `ν₀` such that `m · ϑ_ν = 0` for all
`ν ≥ ν₀` and all `m` in `R = {m | μ̂(m) = 1}`.  (`lem:weak`(b), `eq:char`; `R` is a subgroup
of `ℤ^s` by `lem:weak`(d), hence finitely generated; apply `eq:eventually` to
generators.) -/
theorem exists_annihilate_of_tendsto_transferOrbitLaw {s : ℕ} (t : ℕ → ℕ)
    [∀ ν, NeZero (t ν)] (hs : ∀ ν, Fin s → ZMod (t ν))
    {μ : ProbabilityMeasure (Fin s → UnitAddCircle)}
    (hμ : Tendsto (fun ν => transferOrbitLaw (hs ν)) atTop (𝓝 μ)) :
    (∀ m : Fin s → ℤ, torusFourierCoeff μ m = 0 ∨ torusFourierCoeff μ m = 1) ∧
      ∃ ν₀ : ℕ, ∀ ν ≥ ν₀, ∀ m : Fin s → ℤ, torusFourierCoeff μ m = 1 →
        (∑ i, m i • ((((hs ν i).val : ℝ) / t ν : ℝ) : UnitAddCircle)) = 0 := by
  have hconv := tendsto_iff_forall_torusFourierCoeff_tendsto.mp hμ
  have hval : ∀ ν m, torusFourierCoeff (transferOrbitLaw (hs ν)) m ∈ ({0, 1} : Set ℂ) := by
    intro ν m
    rw [torusFourierCoeff_transferOrbitLaw]
    split_ifs <;> simp
  have h01 : ∀ m, torusFourierCoeff μ m = 0 ∨ torusFourierCoeff μ m = 1 := by
    intro m
    have hclosed : IsClosed ({0, 1} : Set ℂ) := (Set.toFinite _).isClosed
    have := hclosed.mem_of_tendsto (hconv m) (Eventually.of_forall fun ν => hval ν m)
    simpa using this
  have hev : ∀ m, torusFourierCoeff μ m = 1 → ∀ᶠ ν in atTop,
      ∑ i, m i • ((((hs ν i).val : ℝ) / t ν : ℝ) : UnitAddCircle) = 0 := by
    intro m hm
    have h := hconv m
    rw [hm] at h
    filter_upwards [h.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with ν hν
    by_contra hne
    rw [torusFourierCoeff_transferOrbitLaw] at hν
    simp only [hne, ↓reduceIte, dist_zero_left, norm_one] at hν
    norm_num at hν
  -- `R = {m | μ̂(m) = 1}` is a submodule of `ℤ^s`, hence finitely generated
  let R : Submodule ℤ (Fin s → ℤ) :=
    { carrier := {m | ∀ u ∈ (μ : Measure (Fin s → UnitAddCircle)).support, ∑ i, m i • u i = 0}
      add_mem' := fun {a b} ha hb u hu => by
        simp only [Set.mem_ofPred_eq] at ha hb
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ha u hu, hb u hu, add_zero]
      zero_mem' := fun u _ => by simp
      smul_mem' := fun c a ha u hu => by
        simp only [Set.mem_ofPred_eq] at ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, ha u hu,
          smul_zero] }
  have hR : ∀ m, torusFourierCoeff μ m = 1 ↔ m ∈ R := fun m => torusFourierCoeff_eq_one_iff μ m
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian R : R.FG)
  have hSev : ∀ᶠ ν in atTop, ∀ g ∈ S,
      ∑ i, g i • ((((hs ν i).val : ℝ) / t ν : ℝ) : UnitAddCircle) = 0 :=
    (Filter.eventually_all_finset S).mpr fun g hg =>
      hev g ((hR g).mpr (hS ▸ Submodule.subset_span hg))
  obtain ⟨ν₀, hν₀⟩ := eventually_atTop.mp hSev
  refine ⟨h01, ν₀, fun ν hν m hm => ?_⟩
  have hmR : m ∈ Submodule.span ℤ (S : Set (Fin s → ℤ)) := hS ▸ (hR m).mp hm
  clear hm
  induction hmR using Submodule.span_induction with
  | mem g hg => exact hν₀ ν hν g hg
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [ha, hb, add_zero]
  | smul c a _ ha =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [ha, smul_zero]

/-- **Invariance of `μ`** (write-up: proof of `prop:transfer`, step "Invariance of `μ`").
If all Fourier coefficients of `μ` are `0` or `1` and `m · ϑ = 0` whenever `μ̂(m) = 1`, then
`μ` is invariant under the translation `u ↦ u + ϑ` (`lem:weak`(b)). -/
theorem map_add_eq_self_of_torusFourierCoeff {s : ℕ}
    (μ : ProbabilityMeasure (Fin s → UnitAddCircle))
    (hμ : ∀ m : Fin s → ℤ, torusFourierCoeff μ m = 0 ∨ torusFourierCoeff μ m = 1)
    (ϑ : Fin s → UnitAddCircle) (hϑ : ∀ m : Fin s → ℤ, torusFourierCoeff μ m = 1 →
      (∑ i, m i • ϑ i) = 0) :
    μ.map (fun u => u + ϑ) = μ := by
  have hcont : Continuous fun u : Fin s → UnitAddCircle => u + ϑ :=
    continuous_id.add continuous_const
  apply eq_of_forall_torusFourierCoeff_eq
  intro m
  have hshift : torusFourierCoeff (μ.map (fun u => u + ϑ)) m =
      UnitAddTorus.mFourier m ϑ * torusFourierCoeff μ m := by
    unfold torusFourierCoeff
    rw [ProbabilityMeasure.toMeasure_map, integral_map hcont.measurable.aemeasurable
      (UnitAddTorus.mFourier m).continuous.aestronglyMeasurable, ← integral_const_mul]
    congr 1
    funext u
    rw [mFourier_apply_eq_toCircle, mFourier_apply_eq_toCircle, mFourier_apply_eq_toCircle,
      show ∑ i, m i • (u + ϑ) i = ∑ i, m i • ϑ i + ∑ i, m i • u i by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, add_comm],
      AddCircle.toCircle_add, Circle.coe_mul]
  rw [hshift]
  rcases hμ m with h | h
  · rw [h, mul_zero]
  · rw [h, mul_one, mFourier_apply_eq_toCircle, hϑ m h, AddCircle.toCircle_zero, Circle.coe_one]

/-- **Approximation of `ϑ_*`** (write-up: proof of `prop:transfer`, step "Approximation of
`ϑ_*`", `eq:approx`).  If `μ_ν → μ` and `μ` is invariant under translation by `ϑ`, then
for every `ε' > 0` and all large `ν` there is `q ∈ ℤ` with `‖q ϑ_{ν,i} - ϑ_i‖ < ε'` for all
`i`.  (Take `u₀ ∈ supp μ`; then `u₀ + ϑ ∈ supp μ`; the balls of radius `ε'/2` around both
have positive `μ`-measure, hence positive `μ_ν`-measure for large `ν` (`lem:weak`(c)), so
they contain multiples `q' ϑ_ν`, `q'' ϑ_ν`; take `q = q'' - q'`.)  In the application
`ϑ = ϑ_*` and `ε' = η/t_*`. -/
theorem eventually_exists_approx_of_tendsto_transferOrbitLaw {s : ℕ} (t : ℕ → ℕ)
    [∀ ν, NeZero (t ν)] (hs : ∀ ν, Fin s → ZMod (t ν))
    {μ : ProbabilityMeasure (Fin s → UnitAddCircle)}
    (hμ : Tendsto (fun ν => transferOrbitLaw (hs ν)) atTop (𝓝 μ))
    (ϑ : Fin s → UnitAddCircle) (hinv : μ.map (fun u => u + ϑ) = μ) {ε' : ℝ} (hε' : 0 < ε') :
    ∀ᶠ ν in atTop, ∃ q : ℤ, ∀ i,
      ‖(((q : ℝ) * ((hs ν i).val : ℝ) / t ν : ℝ) : UnitAddCircle) - ϑ i‖ < ε' := by
  have hcont : Continuous fun u : Fin s → UnitAddCircle => u + ϑ :=
    continuous_id.add continuous_const
  obtain ⟨u₀, hu₀⟩ := Measure.nonempty_support (μ := (μ : Measure (Fin s → UnitAddCircle)))
    (IsProbabilityMeasure.ne_zero _)
  have hu₁ : u₀ + ϑ ∈ (μ : Measure (Fin s → UnitAddCircle)).support := by
    rw [Measure.mem_support_iff_forall] at hu₀ ⊢
    intro U hU
    obtain ⟨V, hVU, hVo, hV⟩ := mem_nhds_iff.mp hU
    have hpre : (fun u => u + ϑ) ⁻¹' V ∈ 𝓝 u₀ :=
      hcont.continuousAt.preimage_mem_nhds (hVo.mem_nhds hV)
    have h1 := hu₀ _ hpre
    have h2 : (μ : Measure (Fin s → UnitAddCircle)) V =
        (μ : Measure (Fin s → UnitAddCircle)) ((fun u => u + ϑ) ⁻¹' V) := by
      conv_lhs => rw [← hinv]
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hcont.measurable hVo.measurableSet]
    exact lt_of_lt_of_le (h2 ▸ h1) (measure_mono hVU)
  have hball : ∀ u ∈ (μ : Measure (Fin s → UnitAddCircle)).support, ∀ᶠ ν in atTop,
      0 < (transferOrbitLaw (hs ν) : Measure (Fin s → UnitAddCircle)) (Metric.ball u (ε' / 2)) := by
    intro u hu
    have hpos := (Measure.mem_support_iff_forall u).mp hu _
      (Metric.ball_mem_nhds u (by positivity : 0 < ε' / 2))
    exact eventually_lt_of_lt_liminf (lt_of_lt_of_le hpos
      (le_liminf_measure_of_tendsto_of_isOpen hμ Metric.isOpen_ball))
  filter_upwards [hball u₀ hu₀, hball (u₀ + ϑ) hu₁] with ν h1 h2
  obtain ⟨q', hq'⟩ := exists_mem_of_transferOrbitLaw_pos (hs ν)
    Metric.isOpen_ball.measurableSet h1
  obtain ⟨q'', hq''⟩ := exists_mem_of_transferOrbitLaw_pos (hs ν)
    Metric.isOpen_ball.measurableSet h2
  refine ⟨((q'' : ℕ) : ℤ) - ((q' : ℕ) : ℤ), fun i => ?_⟩
  set P : ℕ → UnitAddCircle := fun q => ((((q : ℝ)) * ((hs ν i).val : ℝ) / t ν : ℝ) :
    UnitAddCircle) with hP
  have e : ((((((q'' : ℕ) : ℤ) - ((q' : ℕ) : ℤ) : ℤ) : ℝ) * ((hs ν i).val : ℝ) / t ν : ℝ) :
      UnitAddCircle) = P q'' - P q' := by
    rw [hP, ← AddCircle.coe_sub]
    congr 1
    push_cast
    ring
  rw [e]
  have d1 : ‖P q' - u₀ i‖ < ε' / 2 := by
    have := (dist_le_pi_dist _ u₀ i).trans_lt (Metric.mem_ball.mp hq')
    rwa [dist_eq_norm] at this
  have d2 : ‖P q'' - (u₀ i + ϑ i)‖ < ε' / 2 := by
    have := (dist_le_pi_dist _ (u₀ + ϑ) i).trans_lt (Metric.mem_ball.mp hq'')
    rwa [dist_eq_norm] at this
  calc ‖P q'' - P q' - ϑ i‖ = ‖(P q'' - (u₀ i + ϑ i)) - (P q' - u₀ i)‖ := by congr 1; abel
    _ ≤ ‖P q'' - (u₀ i + ϑ i)‖ + ‖P q' - u₀ i‖ := norm_sub_le _ _
    _ < ε' / 2 + ε' / 2 := add_lt_add d2 d1
    _ = ε' := by ring

end DembowskiOstrom
