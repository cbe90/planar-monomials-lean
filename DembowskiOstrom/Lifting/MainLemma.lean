module

public import DembowskiOstrom.Lifting.MainConstruction
public import DembowskiOstrom.Lifting.MainLimit
public import DembowskiOstrom.Lifting.RandomElements

@[expose] public section

/-!
# The main lemma

Write-up: `lifting.tex`, Section "The main lemma", `lem:main` and its proof.

The proof of `lem:main` is split as follows.
1. `exists_enum_cosetPair`, `mainT_zero_eq_psiMain`: the panel `g_1, …, g_{2r}` of the
   coset pair `K_0` and `t_0 = ¼ ψ_α(w_{g_1}, …, w_{g_{2r}})`.
2. Step "Differences": `IsShiftInvariantRandomElement.diffMeasure`, `panelLaw_diffMeasure`,
   `map_eval_panelLaw` (`RandomElements.lean`), `tendsto_diffLaw` (`Portmanteau.lean`),
   `map_eval_diffLaw_eq_circleHaar` (`Haar.lean`), `exists_subseq_tendsto_probabilityMeasure`.
3. Step "Expectations" (`eq:expect`): `main_expect_ineq`, from `main_pointwise_ineq`
   (`MainConstruction.lean`).
4. Steps "Passage to the limit" and the two cases (`MainLimit.lean`):
   `main_limitIneq_of_tendsto`, `main_false_of_limitIneq_circle`,
   `main_false_of_limitIneq_cyclic`.
5. Assembly: `main_lemma`.
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

section OneDatum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **An enumeration of the coset pair** (write-up: proof of `lem:main`, step
"Differences").  For a lifting datum of index `r ≥ 1` there are `g_1, …, g_{2r}` such that
`g_1, …, g_r` are the elements of `-i₀ + K` and `g_{r+1}, …, g_{2r}` those of `-j₀ + K`;
only `{g_1, …, g_{2r}} = K_0` is recorded.  (Uses that `K = {b | r b = 0}` has `r`
elements, since `G` is cyclic and `r ∣ |G|`.) -/
theorem exists_enum_cosetPair {r : ℕ} (hr : 1 ≤ r) {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U) (i₀ j₀ : G) :
    ∃ g : Fin (2 * r) → G, ∀ g' : G, (∃ i, g i = g') ↔ IsInCosetPair r i₀ j₀ 0 g' := by
  classical
  have := hD.cyclic
  set S : Finset G := Finset.univ.filter (fun g' => IsInCosetPair r i₀ j₀ 0 g') with hS
  have hK : (Finset.univ.filter fun b : G => r • b = 0).card ≤ r := by
    have := IsAddCyclic.card_nsmul_eq_zero_le (α := G) (n := r) (by omega)
    convert this
  have hcos : ∀ a : G, (Finset.univ.filter fun g' : G => r • (g' - 0 + a) = 0).card ≤ r := by
    intro a
    refine le_trans (Finset.card_le_card_of_injOn (fun g' => g' + a) ?_ ?_) hK
    · intro g' hg'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        sub_zero] at hg' ⊢
      exact hg'
    · intro x _ y _ hxy
      simpa using hxy
  have hScard : S.card ≤ 2 * r := by
    have hsub : S ⊆ (Finset.univ.filter fun g' : G => r • (g' - 0 + i₀) = 0) ∪
        (Finset.univ.filter fun g' : G => r • (g' - 0 + j₀) = 0) := by
      intro g' hg'
      have h := (Finset.mem_filter.1 hg').2
      rw [Finset.mem_union]
      rcases h with h | h
      · exact Or.inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      · exact Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    calc S.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ r + r := add_le_add (hcos i₀) (hcos j₀)
      _ = 2 * r := by ring
  have hmem : -i₀ ∈ S := by
    simp [hS, IsInCosetPair]
  refine ⟨fun i => if h : i.val < S.card then (S.equivFin.symm ⟨i, h⟩ : G) else -i₀,
    fun g' => ⟨?_, fun hg' => ?_⟩⟩
  · rintro ⟨i, rfl⟩
    by_cases h : i.val < S.card
    · simp only [h, dite_true]
      exact (Finset.mem_filter.1 (S.equivFin.symm ⟨i, h⟩).2).2
    · simp only [h, dite_false]
      exact (Finset.mem_filter.1 hmem).2
  · have hg'S : g' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hg'⟩
    set k := S.equivFin ⟨g', hg'S⟩ with hk
    refine ⟨⟨k, lt_of_lt_of_le k.2 hScard⟩, ?_⟩
    simp only [k.2, dite_true]
    simp [k]

omit [Fintype G] in
/-- `t_0 = ¼ ψ_α(w_{g_1}, …, w_{g_m})` when `{g_1, …, g_m} = K_0` (write-up: proof of
`lem:main`, step "Passage to the limit"). -/
theorem mainT_zero_eq_psiMain {m : ℕ} (r : ℕ) (i₀ j₀ : G) (α : ℝ) (w : G → UnitAddCircle)
    (g : Fin m → G) (hg : ∀ g' : G, (∃ i, g i = g') ↔ IsInCosetPair r i₀ j₀ 0 g') :
    mainT r i₀ j₀ α w 0 = (1 / 4) * psiMain α (fun i => w (g i)) := by
  unfold mainT psiMain
  congr 1
  let π : Fin m → {g' : G // IsInCosetPair r i₀ j₀ 0 g'} := fun i => ⟨g i, (hg _).1 ⟨i, rfl⟩⟩
  have hπ : Function.Surjective π := by
    rintro ⟨g', hg'⟩
    obtain ⟨i, rfl⟩ := (hg g').2 hg'
    exact ⟨i, rfl⟩
  exact (hπ.iInf_comp (fun g' => 1 - mainV α w g')).symm

omit [Fintype G] in

/-- `t_g(w) = t_0(S^g w)` (write-up: proof of `lem:main`, step "Expectations":
`K_g = g + K_0`). -/
theorem mainT_eq_mainT_shift_zero (r : ℕ) (i₀ j₀ : G) (α : ℝ) (w : G → UnitAddCircle) (g₀ : G) :
    mainT r i₀ j₀ α w g₀ = mainT r i₀ j₀ α (shift g₀ w) 0 := by
  unfold mainT
  congr 1
  let π : {g' : G // IsInCosetPair r i₀ j₀ g₀ g'} → {g' : G // IsInCosetPair r i₀ j₀ 0 g'} :=
    fun x => ⟨x.1 - g₀, by
      have := x.2
      unfold IsInCosetPair at this ⊢
      simpa only [sub_zero] using this⟩
  have hπ : Function.Surjective π := by
    rintro ⟨g'', h''⟩
    refine ⟨⟨g'' + g₀, ?_⟩, ?_⟩
    · unfold IsInCosetPair at h'' ⊢
      simpa only [sub_zero, add_sub_cancel_right] using h''
    · exact Subtype.ext (add_sub_cancel_right g'' g₀)
  rw [← hπ.iInf_comp]
  refine iInf_congr fun x => ?_
  simp only [π, mainV, shift, sub_add_cancel]

/-- **Expectations** (write-up: proof of `lem:main`, `eq:expect`).  Let `(z, w)` be a
random element of `U` with properties (i), (ii) (for the bound `κ`) and let `g` enumerate
`K_0`.  Then, with `π` the distribution of `(w_{g_1}, …, w_{g_m})`,
`𝔼 v_{g_1} + 𝔼 t_0 - ℙ(v_{g_1} > 1 - 2δ) ≤ 1/2 + α + κ + 4/p + ε/δ`.
(Take expectations in `eq:pointwise` and use (i): `v_g, t_g, χ_g` have the
distributions of `v_0, t_0, χ_0`.) -/
theorem main_expect_ineq {m : ℕ} [NeZero m] {r : ℕ} {ε : ℝ} {p : ℕ} {σ : G}
    {U : AddSubgroup (FamilyPair G)} {i₀ j₀ : G} {α δ κ : ℝ}
    (hyp : MainConstructionHyp r ε p σ U i₀ j₀ α δ κ)
    {μ : ProbabilityMeasure (FamilyPair G)}
    (hμ : IsShiftInvariantRandomElement (U : Set (FamilyPair G)) κ μ)
    (g : Fin m → G) (hg : ∀ g' : G, (∃ i, g i = g') ↔ IsInCosetPair r i₀ j₀ 0 g') :
    mainFunctional α δ (panelLaw μ g) ≤ 1 / 2 + α + κ + 4 / p + ε / δ := by
  set c : UnitAddCircle := ((2 * α : ℝ) : UnitAddCircle) with hc
  set FV : UnitAddCircle → ℝ := fun u => frac (u + c) with hFVdef
  set S : Set UnitAddCircle := {u | 1 - 2 * δ < frac (u + c)} with hSdef
  have hFV : Measurable FV := measurable_frac.comp (measurable_add_const c)
  have hS : MeasurableSet S := measurableSet_lt measurable_const hFV
  have hev : ∀ g₀ : G, Measurable fun xy : FamilyPair G => xy.2 g₀ :=
    fun g₀ => (measurable_pi_apply g₀).comp measurable_snd
  set T0 : FamilyPair G → ℝ := fun xy => mainT r i₀ j₀ α xy.2 0 with hT0def
  have hT0eq : T0 = fun xy => (1 / 4) * psiMain α (fun i => xy.2 (g i)) :=
    funext fun xy => mainT_zero_eq_psiMain r i₀ j₀ α xy.2 g hg
  have hT0m : Measurable T0 := by
    rw [hT0eq]; exact ((measurable_psiMain α).comp (measurable_panel g)).const_mul _
  have hT0b : ∀ xy, |T0 xy| ≤ 1 := by
    intro xy
    rw [hT0eq]
    have := abs_psiMain_le α (fun i => xy.2 (g i))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith [abs_nonneg (psiMain α (fun i => xy.2 (g i)))]
  have hμm : (μ : Measure (FamilyPair G)) = μ := rfl
  -- the three expectations
  set A := ∫ u, FV u ∂(secondCoordLaw μ 0 : Measure UnitAddCircle) with hA
  set B := ∫ xy, T0 xy ∂(μ : Measure (FamilyPair G)) with hB
  set C := (secondCoordLaw μ 0 : Measure UnitAddCircle).real S with hC
  have hVint : ∀ g₀ : G, ∫ xy, FV (xy.2 g₀) ∂(μ : Measure (FamilyPair G)) = A := by
    intro g₀
    rw [hA, ← secondCoordLaw_eq_of_map_diagShift hμ.map_diagShift g₀]
    unfold secondCoordLaw
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (hev g₀).aemeasurable hFV.aestronglyMeasurable]
  have hχint : ∀ g₀ : G, (μ : Measure (FamilyPair G)).real
      ((fun xy : FamilyPair G => xy.2 g₀) ⁻¹' S) = C := by
    intro g₀
    rw [hC, ← secondCoordLaw_eq_of_map_diagShift hμ.map_diagShift g₀]
    unfold secondCoordLaw
    rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply (hev g₀) hS]
  have hTint : ∀ g₀ : G, ∫ xy, mainT r i₀ j₀ α xy.2 g₀ ∂(μ : Measure (FamilyPair G)) = B := by
    intro g₀
    have h1 : (fun xy : FamilyPair G => mainT r i₀ j₀ α xy.2 g₀) = T0 ∘ diagShift g₀ := by
      funext xy
      simp only [Function.comp_apply, hT0def, diagShift]
      exact mainT_eq_mainT_shift_zero r i₀ j₀ α xy.2 g₀
    rw [h1, hB]
    change ∫ xy, T0 (diagShift g₀ xy) ∂(μ : Measure (FamilyPair G)) = _
    rw [← integral_map (measurable_diagShift g₀).aemeasurable hT0m.aestronglyMeasurable]
    congr 1
    have := congrArg (fun ν : ProbabilityMeasure (FamilyPair G) => (ν : Measure (FamilyPair G)))
      (hμ.map_diagShift g₀)
    simpa [ProbabilityMeasure.toMeasure_map] using this
  -- integrability
  have hVi : ∀ g₀ : G, Integrable (fun xy : FamilyPair G => mainV α xy.2 g₀)
      (μ : Measure (FamilyPair G)) := fun g₀ =>
    Integrable.of_bound (hFV.comp (hev g₀)).aestronglyMeasurable 1
      (Eventually.of_forall fun xy => by
        unfold mainV
        rw [Real.norm_eq_abs, abs_of_nonneg (frac_nonneg _)]; exact (frac_lt_one _).le)
  have hTi : ∀ g₀ : G, Integrable (fun xy : FamilyPair G => mainT r i₀ j₀ α xy.2 g₀)
      (μ : Measure (FamilyPair G)) := by
    intro g₀
    have h1 : (fun xy : FamilyPair G => mainT r i₀ j₀ α xy.2 g₀) = T0 ∘ diagShift g₀ := by
      funext xy
      simp only [Function.comp_apply, hT0def, diagShift]
      exact mainT_eq_mainT_shift_zero r i₀ j₀ α xy.2 g₀
    rw [h1]
    exact Integrable.of_bound (hT0m.comp (measurable_diagShift g₀)).aestronglyMeasurable 1
      (Eventually.of_forall fun xy => by rw [Real.norm_eq_abs]; exact hT0b _)
  have hχeq : ∀ g₀ : G, (fun xy : FamilyPair G => mainChi α δ xy.2 g₀) =
      ((fun xy : FamilyPair G => xy.2 g₀) ⁻¹' S).indicator 1 := by
    intro g₀
    funext xy
    unfold mainChi mainV
    by_cases h : 1 - 2 * δ < frac (xy.2 g₀ + ((2 * α : ℝ) : UnitAddCircle))
    · rw [ite_eq_left h, Set.indicator_of_mem (show xy ∈ (fun xy : FamilyPair G => xy.2 g₀) ⁻¹' S
        from h)]
      rfl
    · rw [ite_eq_right h, Set.indicator_of_notMem (show xy ∉ (fun xy : FamilyPair G => xy.2 g₀) ⁻¹' S
        from h)]
  have hχi : ∀ g₀ : G, Integrable (fun xy : FamilyPair G => mainChi α δ xy.2 g₀)
      (μ : Measure (FamilyPair G)) := by
    intro g₀
    rw [hχeq g₀]
    exact (integrable_const 1).indicator ((hev g₀) hS)
  have hχint' : ∀ g₀ : G, ∫ xy, mainChi α δ xy.2 g₀ ∂(μ : Measure (FamilyPair G)) = C := by
    intro g₀
    rw [hχeq g₀, integral_indicator_one ((hev g₀) hS), hχint g₀]
  -- the expectation of the left side of `eq:pointwise`
  have hn : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hE : ∫ xy, (∑ g₀, (mainV α xy.2 g₀ + mainT r i₀ j₀ α xy.2 g₀ - mainChi α δ xy.2 g₀)) /
      (Fintype.card G : ℝ) ∂(μ : Measure (FamilyPair G)) = A + B - C := by
    rw [integral_div, integral_finsetSum Finset.univ
      (f := fun (g₀ : G) (xy : FamilyPair G) =>
        mainV α xy.2 g₀ + mainT r i₀ j₀ α xy.2 g₀ - mainChi α δ xy.2 g₀)
      (fun g₀ _ => ((hVi g₀).add (hTi g₀)).sub (hχi g₀))]
    have : ∀ g₀ : G, ∫ xy, (mainV α xy.2 g₀ + mainT r i₀ j₀ α xy.2 g₀ - mainChi α δ xy.2 g₀)
        ∂(μ : Measure (FamilyPair G)) = A + B - C := by
      intro g₀
      have h1 : Integrable (fun xy : FamilyPair G => mainV α xy.2 g₀ + mainT r i₀ j₀ α xy.2 g₀)
          (μ : Measure (FamilyPair G)) := (hVi g₀).add (hTi g₀)
      rw [integral_sub h1 (hχi g₀), integral_add (hVi g₀) (hTi g₀),
        hTint g₀, hχint' g₀]
      congr 2
      exact hVint g₀
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  -- the pointwise inequality, integrated
  have hle : ∫ xy, (∑ g₀, (mainV α xy.2 g₀ + mainT r i₀ j₀ α xy.2 g₀ - mainChi α δ xy.2 g₀)) /
      (Fintype.card G : ℝ) ∂(μ : Measure (FamilyPair G)) ≤ 1 / 2 + α + κ + 4 / p + ε / δ := by
    have hint : Integrable (fun xy : FamilyPair G => (∑ g₀, (mainV α xy.2 g₀ +
        mainT r i₀ j₀ α xy.2 g₀ - mainChi α δ xy.2 g₀)) / (Fintype.card G : ℝ))
        (μ : Measure (FamilyPair G)) :=
      (integrable_finsetSum _ fun g₀ _ => ((hVi g₀).add (hTi g₀)).sub (hχi g₀)).div_const _
    calc _ ≤ ∫ _xy, (1 / 2 + α + κ + 4 / p + ε / δ) ∂(μ : Measure (FamilyPair G)) := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [hμ.ae_mem, hμ.ae_small] with xy hxy hsmall
          exact main_pointwise_ineq hyp hxy hsmall
      _ = 1 / 2 + α + κ + 4 / p + ε / δ := by simp
  -- the functional
  have hF : mainFunctional α δ (panelLaw μ g) = A + B - C := by
    have hP := measurable_panel (G := G) g
    have e1 : ∫ u, frac (u 0 + ((2 * α : ℝ) : UnitAddCircle))
        ∂((μ : Measure (FamilyPair G)).map fun xy i => xy.2 (g i)) = A := by
      rw [integral_map hP.aemeasurable
        (f := fun u : Fin m → UnitAddCircle => frac (u 0 + ((2 * α : ℝ) : UnitAddCircle)))
        (measurable_frac.comp ((measurable_pi_apply 0).add_const _)).aestronglyMeasurable]
      exact hVint (g 0)
    have e2 : (1 / 4) * ∫ u, psiMain α u
        ∂((μ : Measure (FamilyPair G)).map fun xy i => xy.2 (g i)) = B := by
      rw [integral_map hP.aemeasurable (measurable_psiMain α).aestronglyMeasurable, hB, hT0eq,
        integral_const_mul]
    have e3 : ((μ : Measure (FamilyPair G)).map fun xy i => xy.2 (g i)).real
        {u : Fin m → UnitAddCircle | 1 - 2 * δ < frac (u 0 + ((2 * α : ℝ) : UnitAddCircle))} =
          C := by
      rw [map_measureReal_apply hP (s := {u : Fin m → UnitAddCircle |
          1 - 2 * δ < frac (u 0 + ((2 * α : ℝ) : UnitAddCircle))})
        (measurableSet_lt measurable_const
          (measurable_frac.comp ((measurable_pi_apply 0).add_const _)))]
      exact hχint (g 0)
    unfold mainFunctional panelLaw
    rw [ProbabilityMeasure.toMeasure_map, e1, e2, e3]
  rw [hF, ← hE]
  exact hle

end OneDatum

/-- `h u ≠ 0` for `u = -2α` and `0 < 2αh < 1` (write-up: proof of `lem:main`, case
`L = L_h`: no atom at `-2α`). -/
theorem nsmul_coe_neg_two_mul_ne_zero {h : ℕ} (hh : 0 < h) {α : ℝ} (hα : 0 < α)
    (hαh : α < 1 / (2 * h)) : h • (((-(2 * α)) : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Ne, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have h1 : 2 * α * h < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hαh; linarith
  have h2 : 0 < 2 * α * h := by positivity
  rw [zsmul_eq_mul, mul_one] at hn
  have h3 : (n : ℝ) < 0 := by rw [hn]; nlinarith
  have h4 : (-1 : ℝ) < n := by rw [hn]; nlinarith
  have h5 : n < 0 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  omega

/-- **Main lemma** (write-up: `lem:main`).  Let `r ≥ 1`, and for every `ν` let
`D ν = (p_ν, G_ν, σ_ν, U_ν)` be a lifting datum of index `r` and defect `ε_ν`, `κ_ν` a real
number and `μ ν` the distribution of a random element `(z, w)` of `U_ν` with the properties
(i) (shift invariance) and (ii) (`‖z_g‖ ≤ κ_ν`).  If `p_ν → ∞`, `ε_ν → 0`, `κ_ν → 0` and the
distributions of `w_0` converge weakly to the Haar measure `λ_{L_h}` of a closed subgroup
`L_h` of `ℝ/ℤ`, then `L_h = {0}`, i.e. `h = 1`. -/
theorem main_lemma (r : ℕ) (hr : 1 ≤ r) (D : ℕ → BundledLiftingDatum r) (κ : ℕ → ℝ)
    (μ : ∀ ν, ProbabilityMeasure (FamilyPair (D ν).G))
    (hμ : ∀ ν, IsShiftInvariantRandomElement ((D ν).U : Set (FamilyPair (D ν).G)) (κ ν) (μ ν))
    (hp : Tendsto (fun ν => (D ν).p) atTop atTop)
    (hε : Tendsto (fun ν => (D ν).ε) atTop (𝓝 0))
    (hκ : Tendsto κ atTop (𝓝 0)) (h : ℕ)
    (hlim : Tendsto (fun ν => secondCoordLaw (μ ν) 0) atTop (𝓝 (circleHaar h))) :
    h = 1 := by
  by_contra hh1
  have : NeZero (2 * r) := ⟨by omega⟩
  -- (L4) data and the panels `g_1, …, g_{2r}` of `K_0`
  choose i₀ j₀ hij using fun ν => (D ν).isLiftingDatum.twoShift
  choose g hg using fun ν => exists_enum_cosetPair hr (D ν).isLiftingDatum (i₀ ν) (j₀ ν)
  set ϱ : ℕ → ProbabilityMeasure (Fin (2 * r) → UnitAddCircle) :=
    fun ν => panelLaw (μ ν) (g ν) with hϱdef
  obtain ⟨ϱ₀, φ, hφ, hϱ⟩ := exists_subseq_tendsto_probabilityMeasure ϱ
  -- the coordinates of `ϱ₀` have the distribution `λ_{L_h}`
  have hmarg : ∀ i, ϱ₀.map (fun u => u i) = circleHaar h := by
    intro i
    have h1 : Tendsto (fun ν => (ϱ (φ ν)).map (fun u => u i)) atTop
        (𝓝 (ϱ₀.map (fun u => u i))) :=
      ((ProbabilityMeasure.continuous_map (continuous_apply i)).tendsto ϱ₀).comp hϱ
    have h2 : (fun ν => (ϱ (φ ν)).map (fun u => u i)) =
        fun ν => secondCoordLaw (μ (φ ν)) 0 :=
      funext fun ν => map_eval_panelLaw (hμ (φ ν)).map_diagShift (g (φ ν)) i
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hlim.comp hφ.tendsto_atTop)
  -- the panels of the differences converge to `ω = diffLaw ϱ₀`
  set ω := diffLaw ϱ₀ with hω
  set π : ℕ → ProbabilityMeasure (Fin (2 * r) → UnitAddCircle) :=
    fun ν => panelLaw (diffMeasure (μ (φ ν))) (g (φ ν)) with hπdef
  have hπ : Tendsto π atTop (𝓝 ω) := by
    have : π = fun ν => diffLaw (ϱ (φ ν)) :=
      funext fun ν => panelLaw_diffMeasure (μ (φ ν)) (g (φ ν))
    rw [this]
    exact tendsto_diffLaw hϱ
  have hωmarg : ∀ i, ω.map (fun u => u i) = circleHaar h :=
    fun i => map_eval_diffLaw_eq_circleHaar ϱ₀ i h (hmarg i)
  -- the limit inequality for every admissible `α`
  have hlimineq : ∀ α : ℝ, 0 < α → α < 1 / 2 → (h = 0 ∨ h • (((-(2 * α)) : ℝ) : UnitAddCircle) ≠ 0) →
      mainLimitFunctional α ω ≤ 1 / 2 + α := by
    intro α hα hα' hatom
    refine main_limitIneq_of_tendsto hπ hα hα' (fun i => ?_) (fun δ hδ hδα => ?_)
    · have := circleHaar_singleton_eq_zero h _ hatom
      rw [← hωmarg i, ProbabilityMeasure.toMeasure_map,
        Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton _)] at this
      exact this
    · refine ⟨fun ν => 2 * κ (φ ν) + 4 / (D (φ ν)).p + (D (φ ν)).ε / δ, ?_, ?_⟩
      · have hκ' := hκ.comp hφ.tendsto_atTop
        have hp' : Tendsto (fun ν => ((D (φ ν)).p : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (hp.comp hφ.tendsto_atTop)
        have hε' := hε.comp hφ.tendsto_atTop
        have h4p : Tendsto (fun ν => (4 : ℝ) / ((D (φ ν)).p : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hp'
        have := ((hκ'.const_mul 2).add h4p).add (hε'.div_const δ)
        simpa using this
      · -- `eq:nularge` holds for all large `ν`
        have hκ' := hκ.comp hφ.tendsto_atTop
        have hp' : Tendsto (fun ν => ((D (φ ν)).p : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (hp.comp hφ.tendsto_atTop)
        have h2κ : Tendsto (fun ν => 2 * κ (φ ν)) atTop (𝓝 0) := by
          simpa using hκ'.const_mul 2
        have h2p : Tendsto (fun ν => (2 : ℝ) / ((D (φ ν)).p : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hp'
        have hsmall : Tendsto (fun ν => 2 / ((D (φ ν)).p : ℝ) + 2 * κ (φ ν)) atTop (𝓝 0) := by
          simpa using h2p.add h2κ
        filter_upwards [hsmall.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < α / 2)),
          h2κ.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with ν h1 h2
        have hyp : MainConstructionHyp r (D (φ ν)).ε (D (φ ν)).p (D (φ ν)).σ (D (φ ν)).U
            (i₀ (φ ν)) (j₀ (φ ν)) α δ (2 * κ (φ ν)) :=
          { datum := (D (φ ν)).isLiftingDatum
            twoShift := hij (φ ν)
            α_pos := hα
            α_lt := hα'
            δ_pos := hδ
            δ_le := hδα
            nularge := h1
            κ_le := h2 }
        have := main_expect_ineq hyp ((hμ (φ ν)).diffMeasure_of_finite) (g (φ ν)) (hg (φ ν))
        simp only [hπdef]
        linarith
  rcases Nat.lt_or_ge h 2 with hlt | hge
  · -- `h = 0`: the case `L = ℝ/ℤ`
    have h0 : h = 0 := by omega
    subst h0
    exact main_false_of_limitIneq_circle ω (hωmarg 0)
      (fun α hα hα' => hlimineq α hα hα' (Or.inl rfl))
  · -- `h ≥ 2`: the case `L = L_h`
    refine main_false_of_limitIneq_cyclic hge ϱ₀ hmarg (fun α hα hαh => ?_)
    have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
    have hα' : α < 1 / 2 := by
      have : 1 / (2 * (h : ℝ)) ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        have : (2 : ℝ) ≤ h := by exact_mod_cast hge
        linarith
      linarith
    exact hlimineq α hα hα' (Or.inr (nsmul_coe_neg_two_mul_ne_zero (by omega) hα hαh))

end DembowskiOstrom
