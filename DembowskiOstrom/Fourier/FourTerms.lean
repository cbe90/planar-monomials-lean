module

public import DembowskiOstrom.Fourier.Construction

@[expose] public section

/-!
# The Fourier coefficients of the modified element: the four terms

Write-up: `fourier.tex`, Section "The modified random element", `prop:coefficients` and
its proof, which is split into the steps below.

For `g ∈ ℤ/nℤ` and `h ∈ ℤ` let `f = h p^g` (`fourierFreq p n h g`),
`τ_l = s_h(g + l)` (`tau`), `v_l = ½ τ_l F_l(x(Y))` (`v`), and

* `Σ₀ = 𝔼 e(fY/N)` (`sigmaZero`),
* `Σ₁ = 𝔼(e(fY/N) ∑_{l ∈ I} v_l)` (`sigmaOne`),
* `Σ₂ = 𝔼(e(fY/N) ∑_{{l,l'} ⊆ I} v_l v_{l'})` (`sigmaTwo`),
* `𝔼 ∑_{{l,l',l''} ⊆ I} v_l v_{l'} v_{l''}` (`sigmaThreeBound`), the bound for `|Σ₃|`.

Then `χ_g(h) = Σ₀ - Σ₁ + Σ₂ + Σ₃` (`eq:fourterms`), and the four terms are estimated
separately.  This file contains the definitions, `eq:notpure`, `eq:fourterms`, the
estimates of `Σ₀` and `Σ₃`, and `prop:coefficients`(c); the estimates of `Σ₁`, `Σ₂` and
`prop:coefficients`(a), (b) are in `Fourier/Coefficients.lean`.
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-- `σ₂(v) ≤ (∑ v)²/2` and `σ₃(v) ≤ (∑ v)³/6` for `v ≥ 0` (used for `Σ₂`, `Σ₃`). -/
theorem esymm_two_three_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → ℝ)
    (hv : ∀ i, 0 ≤ v i) :
    ∑ J ∈ s.powersetCard 2, ∏ l ∈ J, v l ≤ (∑ l ∈ s, v l) ^ 2 / 2 ∧
      ∑ J ∈ s.powersetCard 3, ∏ l ∈ J, v l ≤ (∑ l ∈ s, v l) ^ 3 / 6 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.powersetCard_eq_empty.mpr (by simp), Finset.powersetCard_eq_empty.mpr (by simp)]
    simp
  | insert z s hz ih =>
    have e1 : ∑ J ∈ s.powersetCard 1, ∏ l ∈ J, v l = ∑ l ∈ s, v l := by
      rw [Finset.powersetCard_one, Finset.sum_map]
      simp
    have e2 := sum_powersetCard_succ_insert s v hz 1
    have e3 := sum_powersetCard_succ_insert s v hz 2
    simp only [Nat.reduceAdd] at e2 e3
    rw [e2, e3, e1, Finset.sum_insert hz]
    have hS : 0 ≤ ∑ l ∈ s, v l := Finset.sum_nonneg fun l _ => hv l
    have hz0 := hv z
    have h2 : (0 : ℝ) ≤ ∑ J ∈ s.powersetCard 2, ∏ l ∈ J, v l :=
      Finset.sum_nonneg fun J _ => Finset.prod_nonneg fun l _ => hv l
    obtain ⟨ih2, ih3⟩ := ih
    set S := ∑ l ∈ s, v l
    have k2 := mul_le_mul_of_nonneg_left ih2 hz0
    have k3 : 0 ≤ v z ^ 2 * S / 2 + v z ^ 3 / 6 := by positivity
    have e3' : (v z + S) ^ 3 / 6 = S ^ 3 / 6 + v z * (S ^ 2 / 2) + (v z ^ 2 * S / 2 + v z ^ 3 / 6) := by
      ring
    have e2' : (v z + S) ^ 2 / 2 = S ^ 2 / 2 + v z * S + v z ^ 2 / 2 := by ring
    constructor
    · rw [e2']
      nlinarith
    · rw [e3']
      linarith

/-- `p^g` is a unit of `ℤ/Nℤ`. -/
theorem isUnit_pow_zmod [NeZero n] (hp : 1 ≤ p) (k : ℕ) : IsUnit ((p : ZMod (p ^ n - 1)) ^ k) := by
  refine IsUnit.pow k (IsUnit.of_mul_eq_one ((p : ZMod (p ^ n - 1)) ^ (n - 1)) ?_)
  rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos n), pow_eq_one_zmod hp]

/-- An integer `0 ≤ a < N` with `a ≡ b (mod N)` for `0 ≤ b < N` equals `b`. -/
theorem eq_of_intCast_zmod_eq {N : ℕ} {a b : ℤ} (ha0 : 0 ≤ a) (ha : a < N) (hb0 : 0 ≤ b)
    (hb : b < N) (h : (a : ZMod N) = (b : ZMod N)) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub a b N).mp h
  have h1 : |b - a| < N := by rw [abs_lt]; constructor <;> linarith
  have := Int.eq_zero_of_abs_lt_dvd this h1
  linarith

/-- `h x(z)_g = (h p^g) z / N`. -/
theorem zsmul_toConfig_eq_divN [NeZero n] (hp : 2 ≤ p) (h : ℤ) (g : ZMod n)
    (z : ZMod (p ^ n - 1)) : h • toConfig p n z g = divN p n (fourierFreq p n h g * z) := by
  rw [toConfig_eq_divN hp, ← divN_intCast_mul hp, fourierFreq, mul_assoc]

/-- `p^c x_g = x_{g+c}` for the configurations `x(z)`. -/
theorem pow_zsmul_toConfig [NeZero n] (hp : 2 ≤ p) (z : ZMod (p ^ n - 1))
    (g : ZMod n) (c : ℕ) : ((p : ℤ) ^ c) • toConfig p n z g = toConfig p n z (g + c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, mul_comm, mul_zsmul, ih, natCast_zsmul,
      toConfig_mem_configurations hp z (g + c)]
    push_cast
    ring_nf

/-- `f = h p^g ≠ 0` for `1 ≤ h` with `2h < N` (write-up: proof of `prop:coefficients`, first
paragraph). -/
theorem fourierFreq_ne_zero [NeZero n] (hp : 3 ≤ p) {h : ℤ} (h1 : 1 ≤ h)
    (h2 : 2 * h < ((p ^ n - 1 : ℕ) : ℤ)) (g : ZMod n) : fourierFreq p n h g ≠ 0 := by
  intro h0
  unfold fourierFreq at h0
  have hu := isUnit_pow_zmod (n := n) (by omega : 1 ≤ p) g.val
  rw [hu.mul_left_eq_zero] at h0
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd h (p ^ n - 1)).mp h0
  have := Int.le_of_dvd (by omega) this
  omega

/-- **Frequencies that are not pure** (write-up: `eq:notpure`).  If `1 ≤ h`, `2h < N` and
`h` is not a power of `p`, then `h p^g ≠ ±p^a` for all `a`. -/
theorem fourierFreq_ne_pm_pow [NeZero n] (hp : 3 ≤ p) {h : ℤ} (h1 : 1 ≤ h)
    (h2 : 2 * h < ((p ^ n - 1 : ℕ) : ℤ)) (hpow : ¬ ∃ c : ℕ, h = (p : ℤ) ^ c) (g a : ZMod n) :
    fourierFreq p n h g ≠ (p : ZMod (p ^ n - 1)) ^ a.val ∧
      fourierFreq p n h g ≠ -(p : ZMod (p ^ n - 1)) ^ a.val := by
  have hn := NeZero.pos n
  set N := p ^ n - 1 with hN
  have hN1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (by omega)
  have hu := isUnit_pow_zmod (n := n) (by omega : 1 ≤ p) g.val
  set c := (a - g).val with hc
  have hsplit : (p : ZMod N) ^ a.val = (p : ZMod N) ^ c * (p : ZMod N) ^ g.val := by
    rw [← pow_add]
    refine (pow_eq_pow_val_zmod (by omega) ?_).symm
    push_cast [hc, ZMod.natCast_val, ZMod.cast_id', id]
    ring
  have hcn : c < n := ZMod.val_lt _
  -- `p^c ≤ p^{n-1}` and `2 p^{n-1} < N`
  have hpc : p ^ c ≤ p ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpn : p ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hp1 : 1 ≤ p ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
  have h3p : 3 * p ^ (n - 1) ≤ p ^ n := by rw [hpn]; nlinarith
  have hlt : p ^ c < N := by rw [hN]; omega
  constructor
  · intro heq
    rw [hsplit] at heq
    unfold fourierFreq at heq
    have : (h : ZMod N) = ((p ^ c : ℕ) : ℤ) := by
      push_cast
      exact hu.mul_right_cancel heq
    have := eq_of_intCast_zmod_eq (by omega) (by omega) (by positivity)
      (by exact_mod_cast hlt) this
    exact hpow ⟨c, by rw [this]; push_cast; rfl⟩
  · intro heq
    rw [hsplit] at heq
    unfold fourierFreq at heq
    have heq' : (h : ZMod N) * (p : ZMod N) ^ g.val =
        (-(p : ZMod N) ^ c) * (p : ZMod N) ^ g.val := by rw [heq]; ring
    have h3 : (h : ZMod N) = (((N : ℤ) - (p ^ c : ℕ) : ℤ) : ZMod N) := by
      push_cast
      rw [ZMod.natCast_self, zero_sub]
      exact hu.mul_right_cancel heq'
    have hpc0 : 0 < p ^ c := Nat.pow_pos (by omega)
    have := eq_of_intCast_zmod_eq (by omega) (by omega) (by omega) (by omega) h3
    -- `2h < N` but `h = N - p^c ≥ N - p^{n-1}`, so `N < 2 p^{n-1}`, impossible for `p ≥ 3`
    have hle : (p ^ c : ℤ) ≤ p ^ (n - 1) := by exact_mod_cast hpc
    have hpn' : (N : ℤ) = p * p ^ (n - 1) - 1 := by
      have : ((p ^ n : ℕ) : ℤ) = ((p * p ^ (n - 1) : ℕ) : ℤ) := by rw [hpn]
      rw [hN]; push_cast [Nat.cast_sub hN1] at this ⊢; linarith
    have hp3 : (3 : ℤ) ≤ p := by exact_mod_cast hp
    have hp1' : (1 : ℤ) ≤ p ^ (n - 1) := by exact_mod_cast hp1
    push_cast at this hle
    nlinarith

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- `χ_g(h) = 𝔼 e(h p^g Y'/N) = 𝔼 e(h x(Y')_g)` (write-up: `prop:coefficients`). -/
noncomputable def chi (g : ZMod n) (h : ℤ) : ℂ :=
  W.modExpect (fun X I η => circleExp (h • toConfig p n (W.Y' X I η) g))

/-- `Δ = E⁻¹ ln³(2E)`. -/
noncomputable def Delta : ℝ := W.E⁻¹ * W.logE ^ 3

/-- `τ_l = s_h(g + l)`. -/
noncomputable def tau (h : ℤ) (g l : ZMod n) : ℝ := W.sh W.ν h (g + l)

/-- `v_l = ½ τ_l F_l(x(Y))`, as a function of the outcome `(X, I)`. -/
noncomputable def v (h : ℤ) (g : ZMod n) (X : CyclicPoly n) (I : Finset (ZMod n))
    (l : ZMod n) : ℝ :=
  W.tau h g l / 2 * W.F l (toConfig p n (W.Y X I))

/-- `Σ₀ = 𝔼 e(fY/N)`. -/
noncomputable def sigmaZero (h : ℤ) (g : ZMod n) : ℂ :=
  W.inputExpect (fun X I => circleExp (divN p n (fourierFreq p n h g * W.Y X I)))

/-- `Σ₁ = 𝔼(e(fY/N) ∑_{l ∈ I} v_l)`. -/
noncomputable def sigmaOne (h : ℤ) (g : ZMod n) : ℂ :=
  W.inputExpect (fun X I => circleExp (divN p n (fourierFreq p n h g * W.Y X I)) *
    ((∑ l ∈ I, W.v h g X I l : ℝ) : ℂ))

/-- `Σ₂ = 𝔼(e(fY/N) ∑_{{l,l'} ⊆ I} v_l v_{l'})`. -/
noncomputable def sigmaTwo (h : ℤ) (g : ZMod n) : ℂ :=
  W.inputExpect (fun X I => circleExp (divN p n (fourierFreq p n h g * W.Y X I)) *
    ((∑ J ∈ I.powersetCard 2, ∏ l ∈ J, W.v h g X I l : ℝ) : ℂ))

/-- `𝔼 ∑_{{l,l',l''} ⊆ I} v_l v_{l'} v_{l''}`, the bound for `|Σ₃|`. -/
noncomputable def sigmaThreeBound (h : ℤ) (g : ZMod n) : ℝ :=
  W.inputExpect (fun X I => ∑ J ∈ I.powersetCard 3, ∏ l ∈ J, W.v h g X I l)

/-! ### Linearity and monotonicity of `inputExpect` -/

theorem inputExpect_add {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (Φ Ψ : CyclicPoly n → Finset (ZMod n) → M) :
    W.inputExpect (fun X I => Φ X I + Ψ X I) = W.inputExpect Φ + W.inputExpect Ψ := by
  unfold inputExpect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← smul_add, ← Finset.sum_add_distrib]
  simp_rw [smul_add]

theorem inputExpect_sub {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Φ Ψ : CyclicPoly n → Finset (ZMod n) → M) :
    W.inputExpect (fun X I => Φ X I - Ψ X I) = W.inputExpect Φ - W.inputExpect Ψ := by
  unfold inputExpect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  simp_rw [smul_sub]

theorem inputExpect_finsetSum {M : Type*} [AddCommMonoid M] [Module ℝ M] {ι : Type*}
    (s : Finset ι) (Φ : ι → CyclicPoly n → Finset (ZMod n) → M) :
    W.inputExpect (fun X I => ∑ i ∈ s, Φ i X I) = ∑ i ∈ s, W.inputExpect (Φ i) := by
  unfold inputExpect
  simp_rw [Finset.smul_sum]
  calc ∑ X ∈ W.Xi.supp, ∑ I : Finset (ZMod n), ∑ i ∈ s, W.Xi.wt X • W.subsetProb I • Φ i X I
      = ∑ X ∈ W.Xi.supp, ∑ i ∈ s, ∑ I : Finset (ZMod n), W.Xi.wt X • W.subsetProb I • Φ i X I :=
        Finset.sum_congr rfl fun X _ => Finset.sum_comm
    _ = ∑ i ∈ s, ∑ X ∈ W.Xi.supp, ∑ I : Finset (ZMod n), W.Xi.wt X • W.subsetProb I • Φ i X I :=
        Finset.sum_comm

theorem inputExpect_mono {Φ Ψ : CyclicPoly n → Finset (ZMod n) → ℝ}
    (h : ∀ X ∈ W.Xi.supp, ∀ I, Φ X I ≤ Ψ X I) : W.inputExpect Φ ≤ W.inputExpect Ψ := by
  have hsp := W.subsetProb_etaProb_spec.1
  refine Finset.sum_le_sum fun X hX => smul_le_smul_of_nonneg_left ?_ (W.Xi.wt_nonneg X hX)
  exact Finset.sum_le_sum fun I _ => smul_le_smul_of_nonneg_left (h X hX I) (hsp I)

theorem norm_inputExpect_le (Φ : CyclicPoly n → Finset (ZMod n) → ℂ) :
    ‖W.inputExpect Φ‖ ≤ W.inputExpect (fun X I => ‖Φ X I‖) := by
  have hsp := W.subsetProb_etaProb_spec.1
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun X hX => ?_)
  rw [norm_smul, Real.norm_of_nonneg (W.Xi.wt_nonneg X hX), smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (W.Xi.wt_nonneg X hX)
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (hsp I), smul_eq_mul]

/-- `0 ≤ v_l ≤ 1`. -/
theorem v_mem_Icc (h : ℤ) (g : ZMod n) (X : CyclicPoly n) (I : Finset (ZMod n)) (l : ZMod n) :
    0 ≤ W.v h g X I l ∧ W.v h g X I l ≤ 1 := by
  have hτ := W.sh_mem_Icc W.ν h (g + l)
  have hF := W.F_mem_Icc l (toConfig p n (W.Y X I))
  unfold v tau
  constructor
  · exact mul_nonneg (by linarith) hF.1
  · nlinarith

/-- The factor of `eq:product` is `1 - v_l`. -/
theorem factor_eq_one_sub_v (h : ℤ) (g : ZMod n) (X : CyclicPoly n) (I : Finset (ZMod n))
    (l : ZMod n) :
    1 - W.F l (toConfig p n (W.Y X I)) / 2 *
        (1 - cosT (divN p n (fourierFreq p n h g * (p : ZMod (p ^ n - 1)) ^ l.val *
          ((W.ν : ZMod (p ^ n - 1)) * W.y)))) = 1 - W.v h g X I l := by
  have hp : 2 ≤ p := by have := W.eleven_le; omega
  have harg : divN p n (fourierFreq p n h g * (p : ZMod (p ^ n - 1)) ^ l.val *
      ((W.ν : ZMod (p ^ n - 1)) * W.y)) = (h * W.ν : ℤ) • toConfig p n W.y (g + l) := by
    rw [toConfig_eq_divN hp, ← divN_intCast_mul hp]
    congr 1
    have hpow : (p : ZMod (p ^ n - 1)) ^ (g + l).val =
        (p : ZMod (p ^ n - 1)) ^ g.val * (p : ZMod (p ^ n - 1)) ^ l.val := by
      rw [← pow_add]
      refine (pow_eq_pow_val_zmod (by omega) ?_).symm
      push_cast [ZMod.natCast_val, ZMod.cast_id', id]
      ring
    rw [hpow, fourierFreq]
    push_cast
    ring
  rw [harg]
  unfold v tau FourierSetup.sh
  ring

/-- **Step 1: the Bonferroni decomposition** (write-up: `eq:fourterms`, from `eq:product`
and `lem:bonferroni`): `|χ_g(h) - (Σ₀ - Σ₁ + Σ₂)| ≤ 𝔼 ∑_{3-subsets} v v v`. -/
theorem norm_chi_sub_le (g : ZMod n) (h : ℤ) :
    ‖W.chi g h - (W.sigmaZero h g - W.sigmaOne h g + W.sigmaTwo h g)‖ ≤
      W.sigmaThreeBound h g := by
  set f := fourierFreq p n h g with hf
  have hchi : W.chi g h = W.inputExpect (fun X I => circleExp (divN p n (f * W.Y X I)) *
      ((∏ l ∈ I, (1 - W.v h g X I l) : ℝ) : ℂ)) := by
    unfold chi
    have hp : 2 ≤ p := by have := W.eleven_le; omega
    simp_rw [zsmul_toConfig_eq_divN hp]
    rw [modExpect_circleExp_Y']
    congr 1
    funext X I
    congr 2
    exact Finset.prod_congr rfl fun l _ => W.factor_eq_one_sub_v h g X I l
  have hdiff : W.chi g h - (W.sigmaZero h g - W.sigmaOne h g + W.sigmaTwo h g) =
      W.inputExpect (fun X I => circleExp (divN p n (f * W.Y X I)) *
        ((∏ l ∈ I, (1 - W.v h g X I l) - 1 + ∑ l ∈ I, W.v h g X I l -
          ∑ J ∈ I.powersetCard 2, ∏ l ∈ J, W.v h g X I l : ℝ) : ℂ)) := by
    rw [hchi, sigmaZero, sigmaOne, sigmaTwo, ← hf, ← inputExpect_sub, ← inputExpect_add,
      ← inputExpect_sub]
    congr 1
    funext X I
    push_cast
    ring
  rw [hdiff]
  refine (W.norm_inputExpect_le _).trans (W.inputExpect_mono fun X _ I => ?_)
  rw [norm_mul, norm_circleExp, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_prod_one_sub_sub_le I _ fun l _ => W.v_mem_Icc h g X I l

/-- **Step 2: the term `Σ₀`** (write-up: proof of `prop:coefficients`): for `1 ≤ h ≤ R`,
`|Σ₀| ≤ E^{-4}` by `eq:smallcoeff` applied to `A' = h X^g`. -/
theorem norm_sigmaZero_le (g : ZMod n) {h : ℤ} (h1 : 1 ≤ h) (hR : h ≤ W.R) :
    ‖W.sigmaZero h g‖ ≤ (W.E ^ 4)⁻¹ := by
  have hp := W.eleven_le
  have hRb := W.toFourierSetup.R_bounds
  have h2 : 2 * h < ((p ^ n - 1 : ℕ) : ℤ) := by
    have : 2 * (W.R : ℤ) < ((p ^ n - 1 : ℕ) : ℤ) := by exact_mod_cast hRb.2.1
    omega
  have hf0 := fourierFreq_ne_zero (n := n) (by omega) h1 h2 g
  have hA : monomial g h ∈ classA n (⌈W.E⌉₊ : ℝ) := by
    refine ⟨h, ?_, g, 0, by simp [l1Norm], by simp⟩
    rw [abs_of_pos (by exact_mod_cast h1)]
    exact_mod_cast hR
  have hAp : evalAtP p n (monomial g h) = fourierFreq p n h g := evalAtP_monomial _ _
  have hsc := W.smallCoeff _ hA (by rw [hAp]; exact hf0)
  rw [hAp] at hsc
  have := W.norm_inputExpect_indicator_sub_le ∅
    (fun z => circleExp (divN p n (fourierFreq p n h g * z))) 0 (W.E ^ 4)⁻¹ (fun t => by
      have hp2 : 2 ≤ p := by omega
      have hshift : ∀ X, circleExp (divN p n (fourierFreq p n h g * (W.Y₀ X + t))) =
          circleExp (divN p n (fourierFreq p n h g * t)) *
            circleExp (divN p n (fourierFreq p n h g * (W.d * evalAtP p n X))) := by
        intro X
        rw [mul_add, divN_add hp2, circleExp_add, mul_comm (circleExp _)]
        rfl
      simp_rw [hshift]
      rw [FinDist.expect_mul_left_complex, sub_zero, norm_mul, norm_circleExp, one_mul]
      exact hsc)
  simp only [Finset.empty_subset, ↓reduceIte, Finset.card_empty, pow_zero, Complex.ofReal_one,
    mul_zero, sub_zero, one_mul] at this
  exact this

/-- **Step 3: the term `Σ₃`** (write-up: proof of `prop:coefficients`): for `1 ≤ h ≤ R`,
`𝔼 ∑_{3-subsets} v v v ≤ (C₅ C₃³/6) 𝓛³/E`. -/
theorem sigmaThreeBound_le (g : ZMod n) {h : ℤ} (h1 : 1 ≤ h) (hR : h ≤ W.R) :
    W.sigmaThreeBound h g ≤ fourierC₅ * fourierC₃ ^ 3 / 6 * W.logE ^ 3 / W.E := by
  have hE := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  have hτ : ∀ l, 0 ≤ W.tau h g l ∧ W.tau h g l ≤ 2 := fun l => W.sh_mem_Icc W.ν h (g + l)
  -- rewrite as a sum over all three-element sets `J`
  have hsum : W.sigmaThreeBound h g = ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 3,
      W.inputExpect (fun X I => if J ⊆ I then ∏ l ∈ J, W.v h g X I l else 0) := by
    rw [sigmaThreeBound, ← inputExpect_finsetSum]
    congr 1
    funext X I
    rw [← Finset.sum_filter]
    congr 1
    ext J
    simp [Finset.mem_powersetCard, and_comm]
  rw [hsum]
  -- each set `J` contributes at most `(2θ)³ ∏ (τ/2) C₅/E`
  have hJ : ∀ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 3,
      W.inputExpect (fun X I => if J ⊆ I then ∏ l ∈ J, W.v h g X I l else 0) ≤
        (2 * W.theta) ^ 3 * ((∏ l ∈ J, (W.tau h g l / 2)) * (fourierC₅ / W.E)) := by
    intro J hJ
    have hc : J.card = 3 := (Finset.mem_powersetCard.mp hJ).2
    rw [← hc]
    refine W.inputExpect_indicator_le J (fun z => ∏ l ∈ J, (W.tau h g l / 2 * W.F l
      (toConfig p n z))) _ (fun t => ?_)
    obtain ⟨l, l', l'', h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hc
    have hF := W.expect_F_mul_F_mul_F_le t l l' l''
    have hprod : ∀ z, ∏ x ∈ ({l, l', l''} : Finset (ZMod n)),
        (W.tau h g x / 2 * W.F x (toConfig p n z)) =
        (∏ x ∈ ({l, l', l''} : Finset (ZMod n)), (W.tau h g x / 2)) *
          (W.F l (toConfig p n z) * W.F l' (toConfig p n z) * W.F l'' (toConfig p n z)) := by
      intro z
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
        Finset.prod_singleton]
      ring
    simp_rw [hprod]
    rw [FinDist.expect_const_mul]
    exact mul_le_mul_of_nonneg_left hF (Finset.prod_nonneg fun x _ => by
      linarith [(hτ x).1])
  refine (Finset.sum_le_sum hJ).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  -- `∑_J ∏ (τ/2) ≤ (S_h/2)³/6`
  have hS := (esymm_two_three_le (Finset.univ : Finset (ZMod n)) (fun l => W.tau h g l / 2)
    (fun l => by linarith [(hτ l).1])).2
  have hSh : ∑ l, W.tau h g l = W.Sh W.ν h := by
    unfold tau FourierSetup.Sh
    exact Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun _ => rfl)
  have hSh_le := W.toFourierSetup.Sh_le W.ν W.one_le_ν W.ν_le h (by omega)
    (by rw [abs_of_pos (by omega)]; exact hR)
  have hθS : W.theta * W.Sh W.ν h ≤ fourierC₃ * W.logE := by
    unfold FourierSetup.theta
    rw [inv_mul_le_iff₀ hE0]
    linarith
  have hS0 : 0 ≤ W.Sh W.ν h := by
    rw [← hSh]; exact Finset.sum_nonneg fun l _ => (hτ l).1
  have hθ0 : 0 ≤ W.theta := by unfold FourierSetup.theta; positivity
  have hsum2 : ∑ l, W.tau h g l / 2 = W.Sh W.ν h / 2 := by rw [← Finset.sum_div, hSh]
  rw [hsum2] at hS
  have hC5 : 0 ≤ fourierC₅ := by unfold fourierC₅ fourierC₂; positivity
  have hP0 : 0 ≤ ∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 3,
      ∏ l ∈ J, (W.tau h g l / 2) :=
    Finset.sum_nonneg fun J _ => Finset.prod_nonneg fun l _ => by linarith [(hτ l).1]
  have hθS0 : 0 ≤ W.theta * W.Sh W.ν h := mul_nonneg hθ0 hS0
  calc (2 * W.theta) ^ 3 * ((∑ J ∈ (Finset.univ : Finset (ZMod n)).powersetCard 3,
        ∏ l ∈ J, (W.tau h g l / 2)) * (fourierC₅ / W.E))
      ≤ (2 * W.theta) ^ 3 * ((W.Sh W.ν h / 2) ^ 3 / 6 * (fourierC₅ / W.E)) := by gcongr
    _ = (W.theta * W.Sh W.ν h) ^ 3 * fourierC₅ / 6 / W.E := by ring
    _ ≤ (fourierC₃ * W.logE) ^ 3 * fourierC₅ / 6 / W.E := by gcongr
    _ = fourierC₅ * fourierC₃ ^ 3 / 6 * W.logE ^ 3 / W.E := by ring

/-- **Powers of `p`** (write-up: `prop:coefficients`(c)): `χ_g(p^c) = χ_{g+c}(1)`. -/
theorem chi_pow (g : ZMod n) (c : ℕ) : W.chi g ((p : ℤ) ^ c) = W.chi (g + c) 1 := by
  unfold chi
  congr 1
  funext X I η
  have hp : 2 ≤ p := by have := W.eleven_le; omega
  rw [pow_zsmul_toConfig hp, one_zsmul]

end FourierWeights

end DembowskiOstrom
