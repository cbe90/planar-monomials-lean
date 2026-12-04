module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Prod
public import DembowskiOstrom.Basic.Circle

@[expose] public section

/-!
# Probability measures on tori

Write-up: `lifting.tex`, Section "Probability measures on tori", `lem:weak`(a)(b)(d)
and `eq:convolution`.  (`lem:weak`(c) and the weak continuity of `diffLaw` are in
`Portmanteau.lean`.)


Conventions.
* A *measure* on the torus `(ℝ/ℤ)^m` is a `MeasureTheory.ProbabilityMeasure` on
  `ι → UnitAddCircle` (`= UnitAddTorus ι`) for a finite index type `ι` (in practice
  `Fin m`), or on `UnitAddCircle` itself for `m = 1`.  Weak convergence is convergence
  in the topology of `ProbabilityMeasure`, i.e. `Filter.Tendsto μs F (𝓝 μ)`
  (`MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_tendsto`).
* `e(b · u) = exp(2πi ∑ bᵢ uᵢ)` is `UnitAddTorus.mFourier b u` on the torus and
  `fourier b u` on the circle; the Fourier coefficients of a measure are
  `torusFourierCoeff μ b` and `circleFourierCoeff μ b`.
* The support `supp μ` is Mathlib's `MeasureTheory.Measure.support`.
* For independent `X, X'` with distribution `ϱ`, the distribution of `X - X'` is
  `diffLaw ϱ` (the image of `ϱ ⊗ ϱ` under subtraction).
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology ComplexConjugate

/-- The Fourier coefficient `μ̂(b) = ∫ e(b u) dμ(u)` of a probability measure on `ℝ/ℤ`
(write-up: Section "Probability measures on tori", case `m = 1`). -/
noncomputable def circleFourierCoeff (μ : ProbabilityMeasure UnitAddCircle) (b : ℤ) : ℂ :=
  ∫ u, fourier b u ∂(μ : Measure UnitAddCircle)

/-- The Fourier coefficient `μ̂(b) = ∫ e(b · u) dμ(u)`, `b ∈ ℤ^ι`, of a probability
measure on the torus `(ℝ/ℤ)^ι` (write-up: Section "Probability measures on tori");
`UnitAddTorus.mFourier b u = ∏ᵢ e(bᵢ uᵢ) = e(b · u)`. -/
noncomputable def torusFourierCoeff {ι : Type*} [Fintype ι]
    (μ : ProbabilityMeasure (ι → UnitAddCircle)) (b : ι → ℤ) : ℂ :=
  ∫ u, UnitAddTorus.mFourier b u ∂(μ : Measure (ι → UnitAddCircle))

/-- The distribution of `X - X'` for independent random elements `X, X'` of a torus with
the same distribution `ϱ`: the image of `ϱ ⊗ ϱ` under `(u, u') ↦ u - u'`
(write-up: `eq:convolution`). -/
noncomputable def diffLaw {ι : Type*} (ϱ : ProbabilityMeasure (ι → UnitAddCircle)) :
    ProbabilityMeasure (ι → UnitAddCircle) :=
  (ϱ.prod ϱ).map fun uv => uv.1 - uv.2

/-! ### Helpers: integrals of continuous functions, convergence from a dense span -/

section General

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A continuous complex function on a compact space is integrable for every probability
measure. -/
theorem integrable_continuousMap_probabilityMeasure [CompactSpace X] [OpensMeasurableSpace X]
    (g : C(X, ℂ)) (ν : ProbabilityMeasure X) : Integrable g (ν : Measure X) :=
  Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
    (Eventually.of_forall fun x => g.norm_coe_le_norm x)

/-- **Convergence from a dense span** (write-up: proof of `lem:weak`(b)).  Let `X` be compact
and let the linear span of continuous functions `e b` be dense in `C(X, ℂ)`.  If
`∫ e b dμs → ∫ e b dμ` for every `b`, then `μs → μ` weakly. -/
theorem tendsto_of_dense_span [CompactSpace X] [OpensMeasurableSpace X]
    {κ : Type*} (e : κ → C(X, ℂ))
    (he : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h : ∀ b, Tendsto (fun i => ∫ x, e b x ∂(μs i : Measure X)) F
      (𝓝 (∫ x, e b x ∂(μ : Measure X)))) :
    Tendsto μs F (𝓝 μ) := by
  have hint := integrable_continuousMap_probabilityMeasure (X := X)
  -- convergence on the span
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range e),
      Tendsto (fun i => ∫ x, P x ∂(μs i : Measure X)) F (𝓝 (∫ x, P x ∂(μ : Measure X))) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨b, rfl⟩ := hP
      exact h b
    | zero => simpa using tendsto_const_nhds
    | add P Q _ _ hP hQ =>
      simp only [ContinuousMap.add_apply]
      rw [integral_add (hint P μ) (hint Q μ)]
      refine (hP.add hQ).congr fun i => ?_
      rw [integral_add (hint P (μs i)) (hint Q (μs i))]
    | smul c P _ hP =>
      simp only [ContinuousMap.smul_apply, integral_smul]
      exact hP.const_smul c
  -- convergence for all continuous complex functions
  have hall : ∀ f : C(X, ℂ),
      Tendsto (fun i => ∫ x, f x ∂(μs i : Measure X)) F (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hf : f ∈ closure (Submodule.span ℂ (Set.range e) : Set C(X, ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, he]; trivial
    rw [Metric.mem_closure_iff] at hf
    obtain ⟨P, hPs, hPd⟩ := hf (ε / 3) (by positivity)
    have hbound : ∀ ν : ProbabilityMeasure X,
        ‖∫ x, f x ∂(ν : Measure X) - ∫ x, P x ∂(ν : Measure X)‖ ≤ dist f P := by
      intro ν
      rw [← integral_sub (hint f ν) (hint P ν)]
      have := norm_integral_le_of_norm_le_const (μ := (ν : Measure X)) (C := dist f P)
        (f := fun x => f x - P x) (Eventually.of_forall fun x => by
          rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist x)
      simpa using this
    filter_upwards [Metric.tendsto_nhds.mp (hspan P hPs) (ε / 3) (by positivity)] with i hi
    have h1 := hbound (μs i)
    have h2 := hbound μ
    rw [dist_eq_norm] at hi ⊢
    calc ‖∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)‖
        = ‖(∫ x, f x ∂(μs i : Measure X) - ∫ x, P x ∂(μs i : Measure X)) +
            (∫ x, P x ∂(μs i : Measure X) - ∫ x, P x ∂(μ : Measure X)) -
            (∫ x, f x ∂(μ : Measure X) - ∫ x, P x ∂(μ : Measure X))‖ := by ring_nf
      _ ≤ ‖∫ x, f x ∂(μs i : Measure X) - ∫ x, P x ∂(μs i : Measure X)‖ +
            ‖∫ x, P x ∂(μs i : Measure X) - ∫ x, P x ∂(μ : Measure X)‖ +
            ‖∫ x, f x ∂(μ : Measure X) - ∫ x, P x ∂(μ : Measure X)‖ := norm_sub_le_of_le
              (norm_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := by
        have : dist f P < ε / 3 := hPd
        linarith
      _ = ε := by ring
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hc := hall ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  simp only [ContinuousMap.coe_mk, integral_complex_ofReal] at hc
  exact (Complex.continuous_re.tendsto _).comp hc |>.congr (fun i => by simp) |>.trans
    (by simp)

/-- **Weak convergence gives convergence of integrals of continuous complex functions**
on a compact space. -/
theorem tendsto_integral_continuousMap [CompactSpace X] [OpensMeasurableSpace X]
    {γ : Type*} {F : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) (f : C(X, ℂ)) :
    Tendsto (fun i => ∫ x, f x ∂(μs i : Measure X)) F (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hμ
    (BoundedContinuousFunction.mkOfCompact f)
  simpa using this

/-- A complex number of norm `1` with real part `1` is `1`. -/
theorem eq_one_of_norm_eq_one_of_re_eq_one {z : ℂ} (hn : ‖z‖ = 1) (hre : z.re = 1) : z = 1 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [hn, Complex.normSq_apply, hre] at h
  have him : z.im = 0 := by nlinarith [mul_self_nonneg z.im]
  exact Complex.ext hre him

/-- **Integrals equal to one** (write-up: proof of `lem:weak`(d)).  For a continuous function
`φ` of modulus one, `∫ φ dμ = 1` if and only if `φ = 1` on the support of `μ`. -/
theorem integral_eq_one_iff_of_norm_eq_one [HereditarilyLindelofSpace X]
    [OpensMeasurableSpace X] [CompactSpace X]
    (μ : ProbabilityMeasure X) (φ : C(X, ℂ)) (hφ : ∀ x, ‖φ x‖ = 1) :
    ∫ x, φ x ∂(μ : Measure X) = 1 ↔ ∀ x ∈ (μ : Measure X).support, φ x = 1 := by
  have hint := integrable_continuousMap_probabilityMeasure φ μ
  constructor
  · intro h1 x hx
    -- `g = 1 - re φ ≥ 0` has integral `0`
    set g : X → ℝ := fun y => 1 - (φ y).re with hg
    have hgc : Continuous g := continuous_const.sub (Complex.continuous_re.comp φ.continuous)
    have hg0 : ∀ y, 0 ≤ g y := fun y => by
      have := Complex.re_le_norm (φ y)
      rw [hφ] at this
      simp only [hg]; linarith
    have hgint : Integrable g (μ : Measure X) := (integrable_const 1).sub hint.re
    have hgI : ∫ y, g y ∂(μ : Measure X) = 0 := by
      have hre : ∫ y, (φ y).re ∂(μ : Measure X) = (∫ y, φ y ∂(μ : Measure X)).re :=
        integral_re hint
      have hreint : Integrable (fun y => (φ y).re) (μ : Measure X) := hint.re
      show ∫ y, (1 - (φ y).re) ∂(μ : Measure X) = 0
      rw [integral_sub (integrable_const 1) hreint, hre, h1]
      simp
    have hae : g =ᵐ[(μ : Measure X)] 0 :=
      (integral_eq_zero_iff_of_nonneg hg0 hgint).mp hgI
    have hgx : g x = 0 := by
      by_contra hne
      have hpos : 0 < g x := lt_of_le_of_ne (hg0 x) (Ne.symm hne)
      have hO : {y | 0 < g y} ∈ 𝓝 x := (isOpen_lt continuous_const hgc).mem_nhds hpos
      have hμO := (Measure.mem_support_iff_forall x).mp hx _ hO
      have : (μ : Measure X) {y | 0 < g y} = 0 := by
        refine measure_mono_null (fun y hy => ?_) (ae_iff.mp hae)
        simp only [Set.mem_ofPred_eq, Pi.zero_apply] at hy ⊢
        exact hy.ne'
      exact hμO.ne' this
    exact eq_one_of_norm_eq_one_of_re_eq_one (hφ x) (by simp only [hg] at hgx; linarith)
  · intro h1
    have hae : ∀ᵐ x ∂(μ : Measure X), φ x = 1 := by
      filter_upwards [Measure.support_mem_ae (μ := (μ : Measure X))] with x hx
      exact h1 x hx
    rw [integral_congr_ae hae]
    simp

end General

/-- `e(∑ bᵢ uᵢ)` as a product: `mFourier b u = toCircle (∑ bᵢ • uᵢ)`. -/
theorem mFourier_apply_eq_toCircle {ι : Type*} [Fintype ι] (b : ι → ℤ)
    (u : ι → UnitAddCircle) :
    UnitAddTorus.mFourier b u = (AddCircle.toCircle (∑ i, b i • u i) : ℂ) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp [AddCircle.toCircle_zero]
  | cons a s has ih =>
    rw [Finset.prod_cons, Finset.sum_cons, AddCircle.toCircle_add, Circle.coe_mul, ih]

/-- `e(x) = 1` if and only if `x = 0` in `ℝ/ℤ`. -/
theorem toCircle_eq_one_iff (x : UnitAddCircle) :
    (AddCircle.toCircle x : ℂ) = 1 ↔ x = 0 := by
  constructor
  · intro h
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_zero]
    exact Circle.coe_injective (by simpa using h)
  · rintro rfl
    simp [AddCircle.toCircle_zero]

/-! ### `lem:weak` -/

/-- **Compactness** (Billingsley; write-up: `lem:weak`(a), quoted).  Every sequence of probability measures on a
compact metrizable space (in particular on a torus `(ℝ/ℤ)^m`) has a weakly convergent
subsequence.  (Mathlib: the instance `CompactSpace (ProbabilityMeasure X)` from
`Mathlib/MeasureTheory/Measure/Prokhorov`, metrizability from
`Mathlib/MeasureTheory/Measure/LevyProkhorovMetric`, and `CompactSpace.tendsto_subseq`.) -/
theorem exists_subseq_tendsto_probabilityMeasure {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → ProbabilityMeasure X) :
    ∃ (μ₀ : ProbabilityMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 μ₀) :=
  CompactSpace.tendsto_subseq μ

/-- **Fourier criterion for weak convergence on a torus** (write-up: `lem:weak`(b)).
`μs → μ` weakly if and only if `μ̂s(b) → μ̂(b)` for every `b ∈ ℤ^ι`.  (Stated for an
arbitrary filter; the write-up uses sequences.) -/
theorem tendsto_iff_forall_torusFourierCoeff_tendsto {ι : Type*} [Fintype ι] {γ : Type*}
    {F : Filter γ} {μs : γ → ProbabilityMeasure (ι → UnitAddCircle)}
    {μ : ProbabilityMeasure (ι → UnitAddCircle)} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ b : ι → ℤ, Tendsto (fun i => torusFourierCoeff (μs i) b) F
        (𝓝 (torusFourierCoeff μ b)) := by
  constructor
  · intro h b
    exact tendsto_integral_continuousMap h (UnitAddTorus.mFourier b)
  · intro h
    exact tendsto_of_dense_span (fun b => UnitAddTorus.mFourier b)
      UnitAddTorus.span_mFourier_closure_eq_top h

/-- **A measure on a torus is determined by its Fourier coefficients** (write-up:
`lem:weak`(b), last sentence). -/
theorem eq_of_forall_torusFourierCoeff_eq {ι : Type*} [Fintype ι]
    {μ μ' : ProbabilityMeasure (ι → UnitAddCircle)}
    (h : ∀ b : ι → ℤ, torusFourierCoeff μ b = torusFourierCoeff μ' b) : μ = μ' := by
  have : Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ') :=
    tendsto_iff_forall_torusFourierCoeff_tendsto.mpr fun b => by
      rw [h b]; exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- **Fourier criterion for weak convergence on `ℝ/ℤ`** (write-up: `lem:weak`(b),
case `m = 1`). -/
theorem tendsto_iff_forall_circleFourierCoeff_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → ProbabilityMeasure UnitAddCircle} {μ : ProbabilityMeasure UnitAddCircle} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ b : ℤ, Tendsto (fun i => circleFourierCoeff (μs i) b) F
        (𝓝 (circleFourierCoeff μ b)) := by
  constructor
  · intro h b
    exact tendsto_integral_continuousMap h (fourier b)
  · intro h
    exact tendsto_of_dense_span (fun b => fourier b) span_fourier_closure_eq_top h

/-- **A measure on `ℝ/ℤ` is determined by its Fourier coefficients** (write-up:
`lem:weak`(b), case `m = 1`). -/
theorem eq_of_forall_circleFourierCoeff_eq {μ μ' : ProbabilityMeasure UnitAddCircle}
    (h : ∀ b : ℤ, circleFourierCoeff μ b = circleFourierCoeff μ' b) : μ = μ' := by
  have : Tendsto (fun _ : ℕ => μ) atTop (𝓝 μ') :=
    tendsto_iff_forall_circleFourierCoeff_tendsto.mpr fun b => by
      rw [h b]; exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- **Fourier coefficients equal to one** (write-up: `lem:weak`(d)).  `μ̂(b) = 1` if and
only if `e(b · u) = 1`, i.e. `b · u = 0` in `ℝ/ℤ`, for every `u ∈ supp μ`. -/
theorem torusFourierCoeff_eq_one_iff {ι : Type*} [Fintype ι]
    (μ : ProbabilityMeasure (ι → UnitAddCircle)) (b : ι → ℤ) :
    torusFourierCoeff μ b = 1 ↔
      ∀ u ∈ (μ : Measure (ι → UnitAddCircle)).support, ∑ i, b i • u i = 0 := by
  rw [torusFourierCoeff, integral_eq_one_iff_of_norm_eq_one μ (UnitAddTorus.mFourier b)
    (fun u => by rw [mFourier_apply_eq_toCircle]; exact Circle.norm_coe _)]
  simp only [mFourier_apply_eq_toCircle, toCircle_eq_one_iff]

/-- **Fourier coefficients equal to one, on `ℝ/ℤ`** (write-up: `lem:weak`(d), case
`m = 1`).  `μ̂(b) = 1` if and only if `b u = 0` for every `u ∈ supp μ`. -/
theorem circleFourierCoeff_eq_one_iff (μ : ProbabilityMeasure UnitAddCircle) (b : ℤ) :
    circleFourierCoeff μ b = 1 ↔ ∀ u ∈ (μ : Measure UnitAddCircle).support, b • u = 0 := by
  rw [circleFourierCoeff, integral_eq_one_iff_of_norm_eq_one μ (fourier b)
    (fun u => by rw [fourier_apply]; exact Circle.norm_coe _)]
  simp only [fourier_apply, toCircle_eq_one_iff]

/-! ### `eq:convolution` -/

/-- **Fourier coefficients of a difference of independent copies** (write-up:
`eq:convolution`, second identity, with `μ' = μ`).  The distribution of `X - X'` has the
Fourier coefficients `|ϱ̂(b)|² = ϱ̂(b) · conj ϱ̂(b)`. -/
theorem torusFourierCoeff_diffLaw {ι : Type*} [Fintype ι]
    (ϱ : ProbabilityMeasure (ι → UnitAddCircle)) (b : ι → ℤ) :
    torusFourierCoeff (diffLaw ϱ) b =
      torusFourierCoeff ϱ b * (starRingEnd ℂ) (torusFourierCoeff ϱ b) := by
  unfold torusFourierCoeff diffLaw
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (by fun_prop) (UnitAddTorus.mFourier b).continuous.aestronglyMeasurable,
    ProbabilityMeasure.toMeasure_prod]
  have hsplit : ∀ uv : (ι → UnitAddCircle) × (ι → UnitAddCircle),
      UnitAddTorus.mFourier b (uv.1 - uv.2) =
        UnitAddTorus.mFourier b uv.1 * conj (UnitAddTorus.mFourier b uv.2) := by
    intro uv
    rw [mFourier_apply_eq_toCircle, mFourier_apply_eq_toCircle, mFourier_apply_eq_toCircle]
    have : ∑ i, b i • (uv.1 - uv.2) i = ∑ i, b i • uv.1 i + -(∑ i, b i • uv.2 i) := by
      simp_rw [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, sub_eq_add_neg]
    rw [this, AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul,
      Circle.coe_inv_eq_conj]
  simp_rw [hsplit]
  rw [integral_prod_mul (fun u => UnitAddTorus.mFourier b u)
    (fun v => conj (UnitAddTorus.mFourier b v)), integral_conj]

end DembowskiOstrom
