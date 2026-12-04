module

public import DembowskiOstrom.Lifting.Measures

@[expose] public section

/-!
# Portmanteau theorems on tori

Write-up: `lifting.tex`, Section "Probability measures on tori", `lem:weak`(c); proof of
`lem:main`, `eq:panellimit` (weak continuity of `diffLaw`).
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-- **Portmanteau, closed sets** (Billingsley; write-up: `lem:weak`(c), first
assertion, quoted; in Mathlib).
`limsup μs(A) ≤ μ(A)` for closed `A`.  (Mathlib:
`MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`.) -/
theorem limsup_measure_le_of_tendsto_of_isClosed {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) {A : Set X} (hA : IsClosed A) :
    limsup (fun i => (μs i : Measure X) A) F ≤ (μ : Measure X) A :=
  ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hA

/-- **Portmanteau, open sets** (Billingsley; write-up: `lem:weak`(c), first
assertion, quoted; in Mathlib).
`liminf μs(O) ≥ μ(O)` for open `O`.  (Mathlib:
`MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto`.) -/
theorem le_liminf_measure_of_tendsto_of_isOpen {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) {O : Set X} (hO : IsOpen O) :
    (μ : Measure X) O ≤ liminf (fun i => (μs i : Measure X) O) F :=
  ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hO

section LowerEnvelope

variable {X : Type*} [PseudoMetricSpace X]

/-- The Lipschitz minorant `x ↦ inf_y (f y + k d(x, y))` of a function `f` (inf-convolution
with `k d`); used to approximate a bounded function from below at its points of
continuity. -/
noncomputable def lipschitzMinorant (f : X → ℝ) (k : ℝ) (x : X) : ℝ :=
  ⨅ y, (f y + k * dist x y)

variable {f : X → ℝ} {C k : ℝ}

/-- The values `f y + k d(x, y)` are bounded below by `-C` if `|f| ≤ C`, `k ≥ 0`. -/
theorem bddBelow_range_lipschitzMinorant (hC : ∀ x, |f x| ≤ C) (hk : 0 ≤ k) (x : X) :
    BddBelow (Set.range fun y => f y + k * dist x y) := by
  refine ⟨-C, ?_⟩
  rintro _ ⟨y, rfl⟩
  have := (abs_le.mp (hC y)).1
  have : 0 ≤ k * dist x y := mul_nonneg hk dist_nonneg
  linarith

/-- The Lipschitz minorant lies below `f`. -/
theorem lipschitzMinorant_le (hC : ∀ x, |f x| ≤ C) (hk : 0 ≤ k) (x : X) :
    lipschitzMinorant f k x ≤ f x := by
  refine (ciInf_le (bddBelow_range_lipschitzMinorant hC hk x) x).trans ?_
  simp

/-- The Lipschitz minorant is bounded below by `-C`. -/
theorem neg_le_lipschitzMinorant (hC : ∀ x, |f x| ≤ C) (hk : 0 ≤ k) (x : X) :
    -C ≤ lipschitzMinorant f k x := by
  have : Nonempty X := ⟨x⟩
  refine le_ciInf fun y => ?_
  have := (abs_le.mp (hC y)).1
  have : 0 ≤ k * dist x y := mul_nonneg hk dist_nonneg
  linarith

/-- `|lipschitzMinorant f k| ≤ C`. -/
theorem norm_lipschitzMinorant_le (hC : ∀ x, |f x| ≤ C) (hk : 0 ≤ k) (x : X) :
    ‖lipschitzMinorant f k x‖ ≤ C := by
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_le_lipschitzMinorant hC hk x,
    (lipschitzMinorant_le hC hk x).trans (abs_le.mp (hC x)).2⟩

/-- The Lipschitz minorant is `k`-Lipschitz, in particular continuous. -/
theorem continuous_lipschitzMinorant (hC : ∀ x, |f x| ≤ C) (hk : 0 ≤ k) :
    Continuous (lipschitzMinorant f k) := by
  refine (LipschitzWith.of_le_add_mul' k fun x x' => ?_).continuous
  have : Nonempty X := ⟨x⟩
  have h : lipschitzMinorant f k x - k * dist x x' ≤ lipschitzMinorant f k x' := by
    refine le_ciInf fun y => ?_
    have h1 := ciInf_le (bddBelow_range_lipschitzMinorant hC hk x) y
    have h2 : k * dist x y ≤ k * dist x' y + k * dist x x' := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hk
      have := dist_triangle x x' y
      linarith [dist_comm x x']
    simp only [lipschitzMinorant] at h1 ⊢
    linarith
  linarith

/-- At a point of continuity of `f`, the Lipschitz minorants converge to `f` as `k → ∞`. -/
theorem tendsto_lipschitzMinorant (hC : ∀ x, |f x| ≤ C) {x : X} (hx : ContinuousAt f x) :
    Tendsto (fun k : ℕ => lipschitzMinorant f k x) atTop (𝓝 (f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / δ)
  refine ⟨N, fun k hk => ?_⟩
  have hk' : 2 * C / δ < k := lt_of_lt_of_le hN (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : Nonempty X := ⟨x⟩
  have hlow : f x - ε / 2 ≤ lipschitzMinorant f k x := by
    refine le_ciInf fun y => ?_
    by_cases hy : dist y x < δ
    · have := hδf hy
      rw [Real.dist_eq, abs_lt] at this
      have : 0 ≤ (k : ℝ) * dist x y := mul_nonneg hk0 dist_nonneg
      linarith
    · push Not at hy
      have h1 : 2 * C ≤ (k : ℝ) * dist x y := by
        rw [dist_comm]
        have := (div_lt_iff₀ hδ).mp hk'
        nlinarith
      have := abs_le.mp (hC y)
      have := abs_le.mp (hC x)
      linarith
  have hup := lipschitzMinorant_le hC hk0 x
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end LowerEnvelope

/-- **One half of the continuous mapping theorem**: if `μs → μ` and `f` is bounded,
measurable and continuous `μ`-a.e., then eventually `∫ f dμs > ∫ f dμ - ε`. -/
theorem eventually_integral_gt_of_tendsto_of_ae_continuousAt {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt f x) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ i in F, ∫ x, f x ∂(μ : Measure X) - ε < ∫ x, f x ∂(μs i : Measure X) := by
  let := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (nonempty_of_isProbabilityMeasure
    (μ : Measure X)).some)
  have hfint : ∀ ν : ProbabilityMeasure X, Integrable f (ν : Measure X) := fun ν =>
    Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hC x)
  have hgint : ∀ (k : ℕ) (ν : ProbabilityMeasure X),
      Integrable (lipschitzMinorant f k) (ν : Measure X) := fun k ν =>
    Integrable.of_bound
      ((continuous_lipschitzMinorant hC (Nat.cast_nonneg k)).measurable.aestronglyMeasurable) C
      (Eventually.of_forall fun x => norm_lipschitzMinorant_le hC (Nat.cast_nonneg k) x)
  -- dominated convergence for `k → ∞`
  have hdom : Tendsto (fun k : ℕ => ∫ x, lipschitzMinorant f k x ∂(μ : Measure X)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun k => (hgint k μ).aestronglyMeasurable) (integrable_const C)
      (fun k => Eventually.of_forall fun x => norm_lipschitzMinorant_le hC (Nat.cast_nonneg k) x)
      ?_
    filter_upwards [hcont] with x hx
    exact tendsto_lipschitzMinorant hC hx
  obtain ⟨k, hk⟩ := ((hdom.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists)
  set g := BoundedContinuousFunction.ofNormedAddCommGroup (lipschitzMinorant f k)
    (continuous_lipschitzMinorant hC (Nat.cast_nonneg k)) C
    (norm_lipschitzMinorant_le hC (Nat.cast_nonneg k)) with hg
  have hconv := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ g
  simp only [hg, BoundedContinuousFunction.coe_ofNormedAddCommGroup] at hconv
  filter_upwards [hconv.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))] with i hi
  have hmono : ∫ x, lipschitzMinorant f k x ∂(μs i : Measure X) ≤
      ∫ x, f x ∂(μs i : Measure X) :=
    integral_mono (hgint k (μs i)) (hfint (μs i))
      fun x => lipschitzMinorant_le hC (Nat.cast_nonneg k) x
  linarith

/-- **Continuous mapping theorem for bounded a.e.-continuous functions**
(Billingsley, *Convergence of probability measures*; not in Mathlib; write-up:
`lem:weak`(c), second assertion).  If `μs → μ` weakly and `f` is a bounded Borel function
that is continuous at `μ`-almost every point, then `∫ f dμs → ∫ f dμ`.  (Not in Mathlib;
proved here with the Lipschitz minorants `lipschitzMinorant f k` of `f` and of `-f`, which
converge to `f` at every point of continuity: see
`eventually_integral_gt_of_tendsto_of_ae_continuousAt`.) -/
theorem tendsto_integral_of_tendsto_of_ae_continuousAt {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) {f : X → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hcont : ∀ᵐ x ∂(μ : Measure X), ContinuousAt f x) :
    Tendsto (fun i => ∫ x, f x ∂(μs i : Measure X)) F (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := eventually_integral_gt_of_tendsto_of_ae_continuousAt hμ hf hC hcont hε
  have h2 := eventually_integral_gt_of_tendsto_of_ae_continuousAt hμ hf.neg (f := fun x => -f x)
    (fun x => by rw [abs_neg]; exact hC x)
    (hcont.mono fun x hx => hx.neg) hε
  filter_upwards [h1, h2] with i hi1 hi2
  rw [integral_neg, integral_neg] at hi2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Weak continuity of `diffLaw`** (write-up: proof of `lem:main`, step "Differences",
`eq:panellimit`).  If `ϱs → ϱ` weakly, then the distributions of the differences of two
independent copies converge to that of `X - X'`.  (Follows from `eq:convolution` and
`lem:weak`(b), or from `ProbabilityMeasure.continuous_prod` and
`ProbabilityMeasure.continuous_map`; note that instance search for the topology on
`ProbabilityMeasure _ × ProbabilityMeasure _` over a general index type `ι` failed in a
quick test, so a `letI` may be needed.) -/
theorem tendsto_diffLaw {ι : Type*} [Fintype ι] {γ : Type*} {F : Filter γ}
    {ϱs : γ → ProbabilityMeasure (ι → UnitAddCircle)}
    {ϱ : ProbabilityMeasure (ι → UnitAddCircle)} (h : Tendsto ϱs F (𝓝 ϱ)) :
    Tendsto (fun i => diffLaw (ϱs i)) F (𝓝 (diffLaw ϱ)) := by
  let T : TopologicalSpace (ProbabilityMeasure (ι → UnitAddCircle)) := inferInstance
  let : TopologicalSpace (ProbabilityMeasure (ι → UnitAddCircle) ×
    ProbabilityMeasure (ι → UnitAddCircle)) := @instTopologicalSpaceProd _ _ T T
  have hprod : Tendsto (fun i => (ϱs i).prod (ϱs i)) F (𝓝 (ϱ.prod ϱ)) :=
    ((ProbabilityMeasure.continuous_prod (α := ι → UnitAddCircle)
      (β := ι → UnitAddCircle)).tendsto (ϱ, ϱ)).comp (h.prodMk_nhds h)
  exact ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hprod
    (continuous_fst.sub continuous_snd)

end DembowskiOstrom
