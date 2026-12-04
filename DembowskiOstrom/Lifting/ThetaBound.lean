module

public import DembowskiOstrom.Lifting.ThetaRandom

@[expose] public section

/-!
# The bound for `p² Θ`

Write-up: `lifting.tex`, Section "The integral circulant", `lem:thetabound` (steps
"A limit" and "Sums of independent copies", `eq:mnu`, `eq:powers`, `eq:choice`).
-/

namespace DembowskiOstrom

open MeasureTheory Filter Topology

/-! ### Helpers -/

/-- `|θ_j| ≤ 1/2`. -/
theorem abs_liftingTheta_le {G : Type*} [AddCommGroup G] (p : ℕ) (σ : G)
    (U : AddSubgroup (FamilyPair G)) (j : G) : |liftingTheta p σ U j| ≤ 1 / 2 := by
  have h := centredRep_spec (graphFun (U : Set (FamilyPair G)) (elementaryConfig p σ j) 0)
  rw [abs_le]
  exact ⟨h.1, h.2.1.le⟩

/-- The numbers `∏_j cos²(π b m θ_j)` lie in `[0, 1]`. -/
theorem prod_cos_sq_mem_Icc {G : Type*} [Fintype G] (f : G → ℝ) :
    (∏ j, Real.cos (f j) ^ 2) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg fun j _ => sq_nonneg _,
    Finset.prod_le_one₀ (fun j _ => sq_nonneg _) (fun j _ => by
      rw [sq_le_one_iff_abs_le_one]; exact Real.abs_cos_le_one _)⟩

/-! ### `lem:thetabound` -/

/-- **Core of `lem:thetabound`** (write-up: proof of `lem:thetabound`, steps "A limit" and
"Sums of independent copies").  There is no sequence of lifting data of index `r` that are
graphs of homomorphisms, with `p_ν → ∞`, `ε_ν → 0` and `p_ν² Θ_ν → ∞`.  (With
`m_ν = thetaMultiplier Θ_ν`: `m_ν/(p_ν - 1) → 0` (`eq:mnu`); a weak limit `μ` of the laws of
`F(ζ)_0` (`lem:weak`(a)(b)); `L ≠ {0}` and `μ̂(b)^k → λ̂_L(b)` (`lem:haar`(b), `eq:powers`);
a diagonal choice `ν_k` (`eq:choice`); then `main_lemma` for the sums of `k` copies with
`κ = 1/k` gives `L = {0}`.) -/
theorem not_tendsto_thetaSq_atTop (r : ℕ) (hr : 1 ≤ r) (D : ℕ → BundledLiftingDatum r)
    (hF : ∀ ν, IsGraphHom (D ν).p (D ν).σ (D ν).U (graphFun ((D ν).U : Set (FamilyPair (D ν).G))))
    (hp : Tendsto (fun ν => (D ν).p) atTop atTop)
    (hε : Tendsto (fun ν => (D ν).ε) atTop (𝓝 0)) :
    ¬ Tendsto (fun ν => ((D ν).p : ℝ) ^ 2 * liftingThetaSq (D ν).p (D ν).σ (D ν).U)
      atTop atTop := by
  intro H
  -- notation
  set θ : ∀ ν, (D ν).G → ℝ := fun ν => liftingTheta (D ν).p (D ν).σ (D ν).U with hθ
  set Θ : ℕ → ℝ := fun ν => liftingThetaSq (D ν).p (D ν).σ (D ν).U with hΘ
  set m : ℕ → ℕ := fun ν => thetaMultiplier (Θ ν) with hm
  have hp2 : ∀ ν, 2 ≤ (D ν).p := fun ν => (D ν).isLiftingDatum.prime.two_le
  have hΘpos : ∀ᶠ ν in atTop, 0 < Θ ν := by
    filter_upwards [H.eventually_gt_atTop 0] with ν hν
    by_contra h0
    push Not at h0
    have : ((D ν).p : ℝ) ^ 2 * Θ ν ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h0
    exact absurd hν (not_lt.mpr this)
  have hspec : ∀ ν, 0 < Θ ν → _ := fun ν hΘν =>
    thetaMultiplier_spec (θ ν) (fun j => abs_liftingTheta_le _ _ _ j) hΘν (hp2 ν)
  -- `m_ν / (p_ν - 1) → 0`
  have hpR : Tendsto (fun ν => ((D ν).p : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hp
  have hmsmall : Tendsto (fun ν => (m ν : ℝ) / ((D ν).p - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ν => 1 / (((D ν).p : ℝ) - 1)) atTop (𝓝 0) := by
      refine ((tendsto_atTop_add_const_right _ (-1) hpR).inv_tendsto_atTop).congr fun ν => ?_
      simp only [Pi.inv_apply, one_div, sub_eq_add_neg]
    have h2 : Tendsto (fun ν => 1 / (((D ν).p : ℝ) * Real.sqrt (Θ ν))) atTop (𝓝 0) := by
      have : Tendsto (fun ν => Real.sqrt (((D ν).p : ℝ) ^ 2 * Θ ν)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp H
      refine (this.inv_tendsto_atTop.congr fun ν => ?_)
      simp only [Pi.inv_apply]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _), one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by have := h1.add h2; rwa [add_zero] at this) (Eventually.of_forall fun ν => ?_) ?_
    · have : (0 : ℝ) < (D ν).p - 1 := by
        have := hp2 ν; have : (2 : ℝ) ≤ (D ν).p := by exact_mod_cast this
        linarith
      positivity
    · filter_upwards [hΘpos] with ν hν
      exact (hspec ν hν).1
  -- the laws of `F(ζ)_0`
  set μ1 : ℕ → ProbabilityMeasure UnitAddCircle := fun ν =>
    secondCoordLaw (thetaRandomElement (D ν).p (D ν).σ (D ν).U (m ν) 1) 0 with hμ1
  have hcoef1 : ∀ ν (b : ℤ), circleFourierCoeff (μ1 ν) b =
      ((∏ j, Real.cos (Real.pi * b * m ν * θ ν j) ^ 2 : ℝ) : ℂ) := by
    intro ν b
    rw [hμ1, circleFourierCoeff_thetaRandomElement (D ν).isLiftingDatum (hF ν), pow_one]
  obtain ⟨μ, φ, hφ, hlim⟩ := exists_subseq_tendsto_probabilityMeasure μ1
  have hconv := tendsto_iff_forall_circleFourierCoeff_tendsto.mp hlim
  -- the coefficients of `μ` are real numbers in `[0, 1]`
  have hK : ∀ c : ℝ, IsClosed (Complex.ofReal '' Set.Icc (0 : ℝ) c) := fun c =>
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed
  have hreal : ∀ b : ℤ, ∃ a : ℝ, 0 ≤ a ∧ circleFourierCoeff μ b = a := by
    intro b
    obtain ⟨a, ha, hab⟩ := (hK 1).mem_of_tendsto (hconv b) (Eventually.of_forall fun n => by
      simp only [Function.comp_apply]
      rw [hcoef1]
      exact ⟨_, prod_cos_sq_mem_Icc _, rfl⟩)
    exact ⟨a, ha.1, hab.symm⟩
  have hone : circleFourierCoeff μ 1 ≠ 1 := by
    obtain ⟨a, ha, hab⟩ := (hK (Real.exp (-(1 / 4)))).mem_of_tendsto (hconv 1)
      ((hφ.tendsto_atTop.eventually hΘpos).mono fun n hn => by
        simp only [Function.comp_apply]
        rw [hcoef1]
        refine ⟨_, ⟨(prod_cos_sq_mem_Icc _).1, ?_⟩, rfl⟩
        have := prod_cos_sq_le_exp (θ (φ n)) (m (φ n)) (hspec _ hn).2.2 (hspec _ hn).2.1
        simpa using this)
    rw [← hab]
    intro h1
    have : a = 1 := by exact_mod_cast h1
    have hlt : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith [ha.2]
  obtain ⟨h, hh1, -, hpow⟩ := exists_tendsto_pow_circleFourierCoeff μ hreal hone
  -- the diagonal choice `eq:choice`
  have hev : ∀ k : ℕ, ∀ᶠ n in atTop, 0 < Θ (φ n) ∧ k ≤ n ∧
      (k : ℝ) * ((m (φ n) : ℝ) / ((D (φ n)).p - 1)) ≤ 1 / (k + 1) ∧
      ∀ b ∈ Finset.Icc (-(k : ℤ)) k, dist (circleFourierCoeff (μ1 (φ n)) b ^ k)
        (circleFourierCoeff μ b ^ k) < 1 / (k + 1) := by
    intro k
    refine (hφ.tendsto_atTop.eventually hΘpos).and ((eventually_ge_atTop k).and
      (Filter.Eventually.and ?_ ?_))
    · have := ((hmsmall.comp hφ.tendsto_atTop).const_mul (k : ℝ))
      rw [mul_zero] at this
      exact (this.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (k + 1)))).mono
        fun n hn => hn.le
    · refine (Filter.eventually_all_finset _).mpr fun b _ => ?_
      exact ((hconv b).pow k).eventually (Metric.ball_mem_nhds _ (by positivity))
  choose N hN using fun k => (hev k).exists
  set ν : ℕ → ℕ := fun k => φ (N k) with hν
  have hνk : ∀ k, k ≤ ν k := fun k => (hN k).2.1.trans (hφ.le_apply)
  have hνtend : Tendsto ν atTop atTop := tendsto_atTop_mono hνk tendsto_id
  -- the main lemma for the sums of `k` copies
  have hmain := main_lemma r hr (fun k => D (ν k))
    (fun k => ((k * m (ν k) : ℝ)) / ((D (ν k)).p - 1))
    (fun k => thetaRandomElement (D (ν k)).p (D (ν k)).σ (D (ν k)).U (m (ν k)) k)
    (fun k => isShiftInvariantRandomElement_thetaRandomElement (D (ν k)).isLiftingDatum
      (hF (ν k)) (m (ν k)) k)
    (hp.comp hνtend) (hε.comp hνtend) ?_ h ?_
  · exact hh1 hmain
  · -- `κ_k → 0`
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k => ?_)
    · have : (0 : ℝ) < (D (ν k)).p - 1 := by
        have := hp2 (ν k); have : (2 : ℝ) ≤ (D (ν k)).p := by exact_mod_cast this
        linarith
      positivity
    · have := (hN k).2.2.1
      rw [mul_div_assoc]
      exact this
  · -- the laws of `w^{[k]}_0` converge to `λ_L`
    rw [tendsto_iff_forall_circleFourierCoeff_tendsto]
    intro b
    refine (hpow b).congr_dist ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall fun k => dist_nonneg) ?_
    filter_upwards [eventually_ge_atTop b.natAbs] with k hk
    have hb : b ∈ Finset.Icc (-(k : ℤ)) k := by
      rw [Finset.mem_Icc]; constructor <;> omega
    have := (hN k).2.2.2 b hb
    rw [dist_comm]
    refine le_of_eq_of_le ?_ this.le
    congr 1
    rw [circleFourierCoeff_thetaRandomElement (D (ν k)).isLiftingDatum (hF (ν k)), hcoef1]
    push_cast
    rfl

/-- **Bound for `p² Θ`** (write-up: `lem:thetabound`).  For every `r ≥ 1` there are `p₂(r)`,
`ε₂(r) > 0` and `M₀(r)` such that `p² Θ ≤ M₀(r)` for every lifting datum `(p, G, σ, U)` of
index `r` and defect `ε₂(r)` with `p ≥ p₂(r)`.  (The write-up also records
`p₂ ≥ p₁`, `ε₂ ≤ ε₁` for the constants of `prop:graphprop`; here `Θ` is defined from
`graphFun U`, which is the `F` of `prop:graphprop` once `U` is a graph, and the relation to
`p₁, ε₁` is arranged in the proof.) -/
theorem thetaSq_bound (r : ℕ) (hr : 1 ≤ r) :
    ∃ (p₂ : ℕ) (ε₂ M₀ : ℝ), 0 < ε₂ ∧
      ∀ (p : ℕ) (G : Type) [AddCommGroup G] [Fintype G] (σ : G)
        (U : AddSubgroup (FamilyPair G)), p₂ ≤ p → IsLiftingDatum r ε₂ p σ U →
          (p : ℝ) ^ 2 * liftingThetaSq p σ U ≤ M₀ := by
  obtain ⟨p₁, ε₁, hε₁, hgraph⟩ := graph_property r hr
  by_contra H
  push Not at H
  have hex : ∀ ν : ℕ, ∃ D : BundledLiftingDatum r, max ν p₁ ≤ D.p ∧ D.ε ≤ ε₁ ∧
      D.ε ≤ 1 / ((ν : ℝ) + 1) ∧ (ν : ℝ) < (D.p : ℝ) ^ 2 * liftingThetaSq D.p D.σ D.U := by
    intro ν
    obtain ⟨p, G, i1, i2, σ, U, hp, hD, hM⟩ :=
      H (max ν p₁) (min ε₁ (1 / ((ν : ℝ) + 1))) ν (lt_min hε₁ (by positivity))
    exact ⟨BundledLiftingDatum.mk G p σ U (min ε₁ (1 / ((ν : ℝ) + 1))) hD, hp, min_le_left _ _,
      min_le_right _ _, hM⟩
  choose D hDp hDε₁ hDε hDM using hex
  have hF : ∀ ν, IsGraphHom (D ν).p (D ν).σ (D ν).U
      (graphFun ((D ν).U : Set (FamilyPair (D ν).G))) := fun ν =>
    (hgraph (D ν).p (D ν).G (D ν).σ (D ν).U (le_of_max_le_right (hDp ν))
      ((D ν).isLiftingDatum.mono (hDε₁ ν))).1
  refine not_tendsto_thetaSq_atTop r hr D hF ?_ ?_ ?_
  · exact tendsto_atTop_mono (fun ν => le_of_max_le_left (hDp ν)) tendsto_id
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun ν => (D ν).isLiftingDatum.defect_nonneg) hDε
  · exact tendsto_atTop_mono (fun ν => (hDM ν).le) tendsto_natCast_atTop_atTop

end DembowskiOstrom
