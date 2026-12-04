module

public import DembowskiOstrom.Lifting.Defs
public import DembowskiOstrom.Lifting.Haar

@[expose] public section

/-!
# Random elements of lifting data and sequences of lifting data

Write-up: `lifting.tex`, Sections "The general form of the lifting theorem" (remark after
`def:datum`), "Probability measures on tori" (random elements) and "The main lemma"
(hypotheses (i), (ii) of `lem:main`, step "Differences").

Modelling choices.
* A *random element* of `U ⊆ (ℝ/ℤ)^G × (ℝ/ℤ)^G` is represented by its distribution, a
  `ProbabilityMeasure (FamilyPair G)` that is concentrated on `U`.  All probabilistic
  statements of the write-up only depend on distributions.
* Expectations are integrals, `ℙ(X ∈ A)` is `(μ.map X : Measure _).real A`.
* The distribution of `(z' - z'', w' - w'')` for independent copies is `diffMeasure μ`.
* A sequence of lifting data with varying groups `G_ν` is a sequence
  `D : ℕ → BundledLiftingDatum r`; the structure bundles `G` (in `Type`), its
  instances, `p`, `σ`, `U`, the defect `ε` and the proof of `IsLiftingDatum`.
  Subsequences are `D ∘ φ`.
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

section RandomElements

variable {G : Type*} [AddCommGroup G]

/-- The diagonal shift `(x, y) ↦ (S^a x, S^a y)` (write-up: (L1) and `lem:main`(i)). -/
def diagShift (a : G) (xy : FamilyPair G) : FamilyPair G :=
  (shift a xy.1, shift a xy.2)

/-- The distribution `μ` of a random element `(z, w)` of `U` with the properties (i) and
(ii) of `lem:main`: it is concentrated on `U`, invariant under all diagonal shifts, and
`‖z_g‖ ≤ κ` for all `g` almost surely. -/
structure IsShiftInvariantRandomElement (U : Set (FamilyPair G)) (κ : ℝ)
    (μ : ProbabilityMeasure (FamilyPair G)) : Prop where
  /-- `(z, w)` is a random element of `U`. -/
  ae_mem : ∀ᵐ xy ∂(μ : Measure (FamilyPair G)), xy ∈ U
  /-- (i) `(S^a z, S^a w)` has the same distribution as `(z, w)`. -/
  map_diagShift : ∀ a : G, μ.map (diagShift a) = μ
  /-- (ii) `‖z_g‖ ≤ κ` for all `g`. -/
  ae_small : ∀ᵐ xy ∂(μ : Measure (FamilyPair G)), ∀ g, ‖xy.1 g‖ ≤ κ

/-- The distribution of the coordinate `w_g` of a random element `(z, w)` with
distribution `μ`. -/
noncomputable def secondCoordLaw (μ : ProbabilityMeasure (FamilyPair G)) (g : G) :
    ProbabilityMeasure UnitAddCircle :=
  μ.map fun xy => xy.2 g

/-- The distribution of the panel `(w_{g 0}, …, w_{g (m-1)}) ∈ (ℝ/ℤ)^m` of a random element
`(z, w)` with distribution `μ` (write-up: proof of `lem:main`, `ϱ_ν`). -/
noncomputable def panelLaw {m : ℕ} (μ : ProbabilityMeasure (FamilyPair G)) (g : Fin m → G) :
    ProbabilityMeasure (Fin m → UnitAddCircle) :=
  μ.map fun xy i => xy.2 (g i)

/-- The distribution of `(z' - z'', w' - w'')` for independent random elements `(z', w')`,
`(z'', w'')` with distribution `μ` (write-up: proof of `lem:main`, step "Differences"). -/
noncomputable def diffMeasure (μ : ProbabilityMeasure (FamilyPair G)) :
    ProbabilityMeasure (FamilyPair G) :=
  (μ.prod μ).map fun ab => ab.1 - ab.2

/-- The shift `S^a` is measurable on `(ℝ/ℤ)^G`. -/
theorem measurable_shift (a : G) : Measurable (shift a : (G → UnitAddCircle) → _) :=
  Measurable.of_eval fun g => measurable_pi_apply (g + a)

/-- The diagonal shift is measurable. -/
theorem measurable_diagShift (a : G) : Measurable (diagShift a : FamilyPair G → FamilyPair G) :=
  ((measurable_shift a).comp measurable_fst).prodMk ((measurable_shift a).comp measurable_snd)

omit [AddCommGroup G] in
/-- Subtraction on `FamilyPair G` is measurable. -/
theorem measurable_familyPair_sub :
    Measurable fun ab : FamilyPair G × FamilyPair G => ab.1 - ab.2 := by
  refine Measurable.prodMk ?_ ?_
  · refine Measurable.of_eval fun g => ?_
    exact ((measurable_pi_apply g).comp (measurable_fst.comp measurable_fst)).sub
      ((measurable_pi_apply g).comp (measurable_fst.comp measurable_snd))
  · refine Measurable.of_eval fun g => ?_
    exact ((measurable_pi_apply g).comp (measurable_snd.comp measurable_fst)).sub
      ((measurable_pi_apply g).comp (measurable_snd.comp measurable_snd))

omit [AddCommGroup G] in
/-- The panel map `(z, w) ↦ (w_{g 0}, …, w_{g (m-1)})` is measurable. -/
theorem measurable_panel {m : ℕ} (g : Fin m → G) :
    Measurable fun xy : FamilyPair G => fun i : Fin m => xy.2 (g i) :=
  Measurable.of_eval fun i => (measurable_pi_apply (g i)).comp measurable_snd

/-- **All coordinates have the same distribution** (write-up: proof of `lem:main`, first
sentence).  Under (i), `w_g` has the distribution of `w_0` for every `g`. -/
theorem secondCoordLaw_eq_of_map_diagShift {μ : ProbabilityMeasure (FamilyPair G)}
    (hμ : ∀ a : G, μ.map (diagShift a) = μ) (g : G) :
    secondCoordLaw μ g = secondCoordLaw μ 0 := by
  unfold secondCoordLaw
  conv_rhs => rw [← hμ g]
  apply Subtype.ext
  change (μ : Measure (FamilyPair G)).map _ =
    ((μ : Measure (FamilyPair G)).map (diagShift g)).map _
  rw [Measure.map_map (by fun_prop) (measurable_diagShift g)]
  congr 1
  funext xy
  simp [diagShift, shift]

omit [AddCommGroup G] in
/-- **Differences of independent copies of a random element of a subgroup** (write-up:
proof of `lem:main`, step "Differences").  If `μ` is concentrated on the subgroup `U` of the
(compact, metrizable) group `FamilyPair G`, `G` finite, then so is the distribution of the
difference of two independent copies.  (Inner regularity: a compact `K ⊆ S × S`, `S ⊆ U`
measurable of full measure, has the compact, hence measurable, image `K₁ - K₂ ⊆ U`.) -/
theorem ae_mem_diffMeasure [Finite G] {U : AddSubgroup (FamilyPair G)}
    {μ : ProbabilityMeasure (FamilyPair G)}
    (hU : ∀ᵐ xy ∂(μ : Measure (FamilyPair G)), xy ∈ U) :
    ∀ᵐ xy ∂(diffMeasure μ : Measure (FamilyPair G)), xy ∈ U := by
  have := Fintype.ofFinite G
  have : BorelSpace (FamilyPair G) := Prod.borelSpace
  have : BorelSpace (FamilyPair G × FamilyPair G) := Prod.borelSpace
  set ν : Measure (FamilyPair G × FamilyPair G) :=
    ((μ.prod μ : ProbabilityMeasure (FamilyPair G × FamilyPair G)) :
      Measure (FamilyPair G × FamilyPair G)) with hν
  obtain ⟨N, hUN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.mp hU)
  set S : Set (FamilyPair G) := Nᶜ with hS
  have hSU : S ⊆ U := fun x hx => by
    by_contra hxU
    exact hx (hUN hxU)
  have hSS : MeasurableSet (S ×ˢ S) := hNm.compl.prod hNm.compl
  have hSSc : ν (S ×ˢ S)ᶜ = 0 := by
    rw [Set.compl_prod_eq_union]
    refine measure_union_null ?_ ?_
    · rw [hν, ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
      simp [hS, hN0]
    · rw [hν, ProbabilityMeasure.toMeasure_prod, Measure.prod_prod]
      simp [hS, hN0]
  rw [ae_iff]
  change ((ν.map fun ab : FamilyPair G × FamilyPair G => ab.1 - ab.2)) _ = 0
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
  obtain ⟨K, hKS, hKc, hKε⟩ := hSS.exists_isCompact_sdiff_lt (measure_ne_top ν _)
    (ENNReal.coe_ne_zero.mpr hε.ne')
  have hcont : Continuous fun ab : FamilyPair G × FamilyPair G => ab.1 - ab.2 :=
    continuous_fst.sub continuous_snd
  set C := (fun ab : FamilyPair G × FamilyPair G => ab.1 - ab.2) '' K with hC
  have hCc : IsCompact C := hKc.image hcont
  have hCU : C ⊆ U := by
    rintro _ ⟨ab, hab, rfl⟩
    exact sub_mem (hSU (hKS hab).1) (hSU (hKS hab).2)
  calc (ν.map fun ab : FamilyPair G × FamilyPair G => ab.1 - ab.2) {xy | xy ∉ U}
      ≤ (ν.map fun ab : FamilyPair G × FamilyPair G => ab.1 - ab.2) Cᶜ :=
        measure_mono fun xy hxy hxyC => hxy (hCU hxyC)
    _ = ν ((fun ab : FamilyPair G × FamilyPair G => ab.1 - ab.2) ⁻¹' Cᶜ) :=
        Measure.map_apply hcont.measurable hCc.isClosed.measurableSet.compl
    _ ≤ ν ((S ×ˢ S)ᶜ ∪ (S ×ˢ S) \ K) := by
        refine measure_mono fun ab hab => ?_
        by_cases h : ab ∈ S ×ˢ S
        · exact Or.inr ⟨h, fun hK => hab ⟨ab, hK, rfl⟩⟩
        · exact Or.inl h
    _ ≤ ν (S ×ˢ S)ᶜ + ν ((S ×ˢ S) \ K) := measure_union_le _ _
    _ ≤ 0 + ε := by rw [hSSc]; exact add_le_add le_rfl hKε.le

/-- **Differences of independent copies, finite `G`** (write-up: proof of `lem:main`, step
"Differences").  For a finite group `G`: if `(z', w')`, `(z'', w'')` are independent random
elements of the subgroup `U` with properties (i), (ii) for `κ`, then `(z' - z'', w' - w'')`
is a random element of `U` with properties (i), (ii) for `2κ`.  (The hypothesis
`[Finite G]` makes `FamilyPair G` a compact metrizable group, so that `ae_mem_diffMeasure`
applies to an arbitrary, possibly non-measurable, subgroup `U`.) -/
theorem IsShiftInvariantRandomElement.diffMeasure_of_finite [Finite G]
    {U : AddSubgroup (FamilyPair G)} {κ : ℝ}
    {μ : ProbabilityMeasure (FamilyPair G)}
    (hμ : IsShiftInvariantRandomElement (U : Set (FamilyPair G)) κ μ) :
    IsShiftInvariantRandomElement (U : Set (FamilyPair G)) (2 * κ)
      (DembowskiOstrom.diffMeasure μ) := by
  have := Fintype.ofFinite G
  refine ⟨ae_mem_diffMeasure hμ.ae_mem, fun a => ?_, ?_⟩
  · unfold DembowskiOstrom.diffMeasure
    apply Subtype.ext
    change ((μ.prod μ : Measure (FamilyPair G × FamilyPair G)).map _).map _ =
      (μ.prod μ : Measure (FamilyPair G × FamilyPair G)).map _
    rw [Measure.map_map (measurable_diagShift a) measurable_familyPair_sub]
    have hds := hμ.map_diagShift a
    have hprod : (μ.prod μ : Measure (FamilyPair G × FamilyPair G)) =
        (μ.prod μ : Measure (FamilyPair G × FamilyPair G)).map
          (Prod.map (diagShift a) (diagShift a)) := by
      have h := ProbabilityMeasure.map_prod_map μ μ (measurable_diagShift a)
        (measurable_diagShift a)
      rw [hds] at h
      exact congrArg (fun ρ : ProbabilityMeasure (FamilyPair G × FamilyPair G) =>
        (ρ : Measure (FamilyPair G × FamilyPair G))) h
    conv_rhs => rw [hprod, Measure.map_map measurable_familyPair_sub
      ((measurable_diagShift a).prodMap (measurable_diagShift a))]
    rfl
  · have hfst := (Measure.quasiMeasurePreserving_fst (μ := (μ : Measure (FamilyPair G)))
      (ν := (μ : Measure (FamilyPair G)))).ae hμ.ae_small
    have hsnd := (Measure.quasiMeasurePreserving_snd (μ := (μ : Measure (FamilyPair G)))
      (ν := (μ : Measure (FamilyPair G)))).ae hμ.ae_small
    have hmeas : MeasurableSet {xy : FamilyPair G | ∀ g, ‖xy.1 g‖ ≤ 2 * κ} := by
      have : {xy : FamilyPair G | ∀ g, ‖xy.1 g‖ ≤ 2 * κ} =
          ⋂ g, {xy : FamilyPair G | ‖xy.1 g‖ ≤ 2 * κ} := by ext; simp
      rw [this]
      refine MeasurableSet.iInter fun g => measurableSet_le ?_ measurable_const
      exact continuous_norm.measurable.comp ((measurable_pi_apply g).comp measurable_fst)
    unfold DembowskiOstrom.diffMeasure
    change ∀ᵐ xy ∂((μ.prod μ : Measure (FamilyPair G × FamilyPair G)).map _), _
    rw [ae_map_iff measurable_familyPair_sub.aemeasurable hmeas]
    filter_upwards [hfst, hsnd] with ab h1 h2 g
    calc ‖(ab.1 - ab.2).1 g‖ = ‖ab.1.1 g - ab.2.1 g‖ := rfl
      _ ≤ ‖ab.1.1 g‖ + ‖ab.2.1 g‖ := norm_sub_le _ _
      _ ≤ κ + κ := add_le_add (h1 g) (h2 g)
      _ = 2 * κ := by ring

/-- **Differences of independent copies** (write-up: proof of `lem:main`, step
"Differences").  For a finite group `G`: if `(z', w')`, `(z'', w'')` are independent random
elements of the subgroup `U` with properties (i), (ii) for `κ`, then `(z' - z'', w' - w'')`
is a random element of `U` with properties (i), (ii) for `2κ`.  This is
`IsShiftInvariantRandomElement.diffMeasure_of_finite`.  The hypothesis `[Finite G]` covers
the use in `lem:main`; for infinite `G` the subgroup `U` need not be measurable. -/
theorem IsShiftInvariantRandomElement.diffMeasure [Finite G]
    {U : AddSubgroup (FamilyPair G)} {κ : ℝ}
    {μ : ProbabilityMeasure (FamilyPair G)}
    (hμ : IsShiftInvariantRandomElement (U : Set (FamilyPair G)) κ μ) :
    IsShiftInvariantRandomElement (U : Set (FamilyPair G)) (2 * κ) (diffMeasure μ) :=
  hμ.diffMeasure_of_finite

omit [AddCommGroup G] in
/-- **The panel of a difference** (write-up: proof of `lem:main`, step "Differences").
The panel of `(z' - z'', w' - w'')` is distributed as `X - X'` for independent `X, X'`
distributed as the panel of `(z, w)`. -/
theorem panelLaw_diffMeasure {m : ℕ} (μ : ProbabilityMeasure (FamilyPair G))
    (g : Fin m → G) : panelLaw (diffMeasure μ) g = diffLaw (panelLaw μ g) := by
  have hpan := measurable_panel (G := G) g
  unfold panelLaw diffMeasure diffLaw
  rw [ProbabilityMeasure.map_prod_map _ _ hpan hpan]
  apply Subtype.ext
  change ((μ.prod μ : Measure (FamilyPair G × FamilyPair G)).map _).map _ =
    ((μ.prod μ : Measure (FamilyPair G × FamilyPair G)).map _).map _
  rw [Measure.map_map hpan measurable_familyPair_sub,
    Measure.map_map (by fun_prop) (hpan.prodMap hpan)]
  rfl

/-- **Coordinates of a panel** (write-up: proof of `lem:main`, step "Differences": "the
coordinates of `(w'_{g_1}, …, w'_{g_{2r}})` have the distribution `μ_ν`"). -/
theorem map_eval_panelLaw {m : ℕ} {μ : ProbabilityMeasure (FamilyPair G)}
    (hμ : ∀ a : G, μ.map (diagShift a) = μ) (g : Fin m → G) (i : Fin m) :
    (panelLaw μ g).map (fun u => u i) = secondCoordLaw μ 0 := by
  have hpan := measurable_panel (G := G) g
  rw [← secondCoordLaw_eq_of_map_diagShift hμ (g i)]
  unfold panelLaw secondCoordLaw
  apply Subtype.ext
  change ((μ : Measure (FamilyPair G)).map _).map _ = (μ : Measure (FamilyPair G)).map _
  rw [Measure.map_map (measurable_pi_apply i) hpan]
  rfl

end RandomElements

/-! ### Lifting data -/

/-- **Monotonicity in the defect** (write-up: remark after `def:datum`).  A lifting datum
of index `r` and defect `ε` is one of defect `ε'` for every `ε' ≥ ε`. -/
theorem IsLiftingDatum.mono {r : ℕ} {ε ε' : ℝ} {p : ℕ} {G : Type*} [AddCommGroup G]
    [Fintype G] {σ : G} {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U)
    (hε : ε ≤ ε') : IsLiftingDatum r ε' p σ U := by
  refine { hD with heightIneq := ?_ }
  intro x y hxy δ hδ hδ'
  have := hD.heightIneq x y hxy δ hδ hδ'
  have : ε / δ ≤ ε' / δ := div_le_div_of_nonneg_right hε hδ.le
  linarith

/-- The defect of a lifting datum is nonnegative: `(0, 0) ∈ U` and
`ht⁻_δ(0) - ht⁺_δ(0) = -1`, so `-1 ≤ 1/2 + ε/δ` for all small `δ > 0`. -/
theorem IsLiftingDatum.defect_nonneg {r : ℕ} {ε : ℝ} {p : ℕ} {G : Type*} [AddCommGroup G]
    [Fintype G] {σ : G} {U : AddSubgroup (FamilyPair G)} (hD : IsLiftingDatum r ε p σ U) :
    0 ≤ ε := by
  by_contra hneg
  push Not at hneg
  set δ : ℝ := min (1 / 4) (-ε / 3) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have h := hD.heightIneq 0 0 (zero_mem U) δ hδ0 hδ1
  have hcard : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hf0 : frac (0 : UnitAddCircle) = 0 := by simpa using frac_coe 0
  have h1δ : (0 : ℝ) ≤ 1 - δ := by linarith
  have hL : heightLower δ (0 : G → UnitAddCircle) = 0 := by
    simp [heightLower, fracLower, hf0, h1δ]
  have hU : heightUpper δ (0 : G → UnitAddCircle) = 1 := by
    simp only [heightUpper, fracUpper, Pi.zero_apply]
    have : frac (0 : UnitAddCircle) = 0 := hf0
    simp only [this, hδ0.le, ite_true, mul_zero, zero_div, sub_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self hcard.ne'
  rw [hL, hU] at h
  have hδε : δ ≤ -ε / 3 := min_le_right _ _
  have : ε / δ ≤ -3 := by
    rw [div_le_iff₀ hδ0]
    linarith
  linarith

/-- A lifting datum `(p, G, σ, U)` of index `r` and defect `ε`, bundled together with its
group `G` and the defect, so that sequences `(p_ν, G_ν, σ_ν, U_ν)` of lifting data with
varying groups and defects `ε_ν` (write-up: proofs of `lem:main`, `prop:graphprop`,
`lem:thetabound`, `thm:general`) are functions `ℕ → BundledLiftingDatum r`. -/
structure BundledLiftingDatum (r : ℕ) where
  /-- The finite cyclic group `G`. -/
  G : Type
  [instAddCommGroup : AddCommGroup G]
  [instFintype : Fintype G]
  /-- The prime `p`. -/
  p : ℕ
  /-- The element `σ ∈ G`. -/
  σ : G
  /-- The subgroup `U ≤ H_{G,σ} × H_{G,σ}`. -/
  U : AddSubgroup (FamilyPair G)
  /-- The defect `ε`. -/
  ε : ℝ
  isLiftingDatum : IsLiftingDatum r ε p σ U

attribute [instance] BundledLiftingDatum.instAddCommGroup BundledLiftingDatum.instFintype

/-- **From sequences to constants** (write-up: the pattern "Suppose that this is not the
case. Then for every `ν ≥ 1` there is a lifting datum … of defect `1/ν` with `p_ν ≥ ν` …"
in the proofs of `prop:graphprop`, `lem:thetabound` and `thm:general`).  If every sequence
of lifting data of index `r` with `p_ν → ∞` and `ε_ν → 0` contains a datum with property
`P`, then there are `p₀` and `ε₀ > 0` such that every lifting datum with `p ≥ p₀` and
defect `ε ≤ ε₀` has property `P`. -/
theorem exists_bounds_of_forall_seq (r : ℕ) (P : BundledLiftingDatum r → Prop)
    (h : ∀ D : ℕ → BundledLiftingDatum r, Tendsto (fun ν => (D ν).p) atTop atTop →
      Tendsto (fun ν => (D ν).ε) atTop (𝓝 0) → ∃ ν, P (D ν)) :
    ∃ (p₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ∀ D : BundledLiftingDatum r, p₀ ≤ D.p → D.ε ≤ ε₀ → P D := by
  by_contra H
  push Not at H
  have hex : ∀ ν : ℕ, ∃ D : BundledLiftingDatum r, ν ≤ D.p ∧ D.ε ≤ 1 / ((ν : ℝ) + 1) ∧ ¬ P D :=
    fun ν => H ν (1 / ((ν : ℝ) + 1)) (by positivity)
  choose D hDp hDε hDP using hex
  have hε : Tendsto (fun ν => (D ν).ε) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun ν => (D ν).isLiftingDatum.defect_nonneg) hDε
  obtain ⟨ν, hν⟩ := h D (tendsto_atTop_mono hDp tendsto_id) hε
  exact hDP ν hν

end DembowskiOstrom
