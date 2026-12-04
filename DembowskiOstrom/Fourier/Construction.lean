module

public import DembowskiOstrom.Fourier.Moments
public import DembowskiOstrom.Fourier.Bonferroni

@[expose] public section

/-!
# The modified random element

Write-up: `fourier.tex`, Section "The modified random element", paragraph
"The construction" (`eq:blocks`, the random elements `Ξ`, `I`, `η_l`, `Z`, `Y`, `Z'`, `Y'`,
`eq:conditioning`, `eq:product`).

The probability space is modelled explicitly by finite sums.  An outcome is a triple
`(X, I, η)`: the value `X ∈ supp Ξ`, a subset `I ⊆ ℤ/nℤ`, and `η : ℤ/nℤ → ℤ` with
`η_l ∈ {-1, 0, 1}` for `l ∈ I` and `η_l = 0` for `l ∉ I` (`etaSet I`).  Its probability is
`ℙ(Ξ = X) · (2θ)^{|I|} (1-2θ)^{n-|I|} · ∏_{l ∈ I} π_l(η_l)` with
`π_l(±1) = F_l(x(Y))/4`, `π_l(0) = 1 - F_l(x(Y))/2` (`subsetProb`, `etaProb`); thus `I` is
independent of `Ξ`, contains each place with probability `2θ` independently, and the
`η_l`, `l ∈ I`, are conditionally independent given `(Ξ, I)`.
`inputExpect` is the expectation of a function of `(Ξ, I)`, `modExpect` that of a function
of `(Ξ, I, η)`.

The block decomposition of `ν A(p)` used in the construction is fixed once and for all
by choice (`blockDec`); its fields are `s'`, `c_b`, `j_b`, `k_b` of `eq:blocks`.
-/

namespace DembowskiOstrom

open CyclicPoly TrigPoly

variable {p n : ℕ}

/-- The admissible values of `η` for a given set `I`: `η_l ∈ {-1, 0, 1}` for `l ∈ I`,
`η_l = 0` otherwise. -/
noncomputable def etaSet [NeZero n] (I : Finset (ZMod n)) : Finset (ZMod n → ℤ) :=
  Fintype.piFinset fun l => if l ∈ I then ({-1, 0, 1} : Finset ℤ) else {0}

/-- **Sums over `etaSet I` of products over `I` factor**: for every `G`,
`∑_{η} ∏_{l ∈ I} G_l(η_l) = ∏_{l ∈ I} (G_l(-1) + G_l(0) + G_l(1))`. -/
theorem sum_etaSet_prod [NeZero n] {R : Type*} [CommRing R] (I : Finset (ZMod n))
    (G : ZMod n → ℤ → R) :
    ∑ η ∈ etaSet I, ∏ l ∈ I, G l (η l) = ∏ l ∈ I, (G l (-1) + G l 0 + G l 1) := by
  have h1 : ∀ η : ZMod n → ℤ, ∏ l ∈ I, G l (η l) =
      ∏ l, (if l ∈ I then G l (η l) else 1) := fun η => (Fintype.prod_ite_mem I _).symm
  simp_rw [h1]
  rw [etaSet, ← Finset.prod_univ_sum (fun l => if l ∈ I then ({-1, 0, 1} : Finset ℤ) else {0})
    (fun l y => if l ∈ I then G l y else 1), ← Fintype.prod_ite_mem I
    (fun l => G l (-1) + G l 0 + G l 1)]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l ∈ I
  · simp only [hl, ↓reduceIte]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  · simp [hl]

/-- Every `η ∈ etaSet I` vanishes outside `I`. -/
theorem eq_zero_of_mem_etaSet [NeZero n] {I : Finset (ZMod n)} {η : ZMod n → ℤ}
    (hη : η ∈ etaSet I) {l : ZMod n} (hl : l ∉ I) : η l = 0 := by
  have := Fintype.mem_piFinset.mp hη l
  simpa [hl] using this

namespace FourierWeights

variable [NeZero n] (W : FourierWeights p n)

/-- The block decomposition of `ν A(p)` fixed in the construction (write-up: `eq:blocks`). -/
noncomputable def blockDec :
    BlockDecomposition p n W.s W.D ((W.ν : ZMod (p ^ n - 1)) * evalAtP p n W.A) :=
  Classical.choice (W.blocks W.ν W.one_le_ν W.ν_le)

/-- `t(I) = d (1 + ∑_{l ∈ I} ∑_b p^{j_b + l + k_b})`. -/
noncomputable def shiftOf (I : Finset (ZMod n)) : ZMod (p ^ n - 1) :=
  W.d * (1 + ∑ l ∈ I, ∑ b, (p : ZMod (p ^ n - 1)) ^
    ((W.blockDec.place b + l).val + W.blockDec.size b))

/-- `Z = Z₀ + 1 + ∑_{l ∈ I} ∑_b p^{j_b + l + k_b}` with `Z₀ = X(p)`. -/
noncomputable def Z (X : CyclicPoly n) (I : Finset (ZMod n)) : ZMod (p ^ n - 1) :=
  evalAtP p n X + 1 + ∑ l ∈ I, ∑ b, (p : ZMod (p ^ n - 1)) ^
    ((W.blockDec.place b + l).val + W.blockDec.size b)

/-- `Y = dZ`. -/
noncomputable def Y (X : CyclicPoly n) (I : Finset (ZMod n)) : ZMod (p ^ n - 1) :=
  W.d * W.Z X I

/-- `Z' = Z + ∑_{l ∈ I} η_l p^l ν A(p)`. -/
noncomputable def Z' (X : CyclicPoly n) (I : Finset (ZMod n)) (η : ZMod n → ℤ) :
    ZMod (p ^ n - 1) :=
  W.Z X I + ∑ l ∈ I, (η l : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ l.val *
    ((W.ν : ZMod (p ^ n - 1)) * evalAtP p n W.A)

/-- `Y' = dZ'`. -/
noncomputable def Y' (X : CyclicPoly n) (I : Finset (ZMod n)) (η : ZMod n → ℤ) :
    ZMod (p ^ n - 1) :=
  W.d * W.Z' X I η

/-- `ℙ(I = J) = (2θ)^{|J|} (1 - 2θ)^{n - |J|}`. -/
noncomputable def subsetProb (I : Finset (ZMod n)) : ℝ :=
  (2 * W.theta) ^ I.card * (1 - 2 * W.theta) ^ (n - I.card)

/-- The conditional probability of `η` given `Ξ = X` and `I`. -/
noncomputable def etaProb (X : CyclicPoly n) (I : Finset (ZMod n)) (η : ZMod n → ℤ) : ℝ :=
  ∏ l ∈ I, if η l = 0 then 1 - W.F l (toConfig p n (W.Y X I)) / 2
    else W.F l (toConfig p n (W.Y X I)) / 4

/-- The expectation of a function `Φ(Ξ, I)`. -/
noncomputable def inputExpect {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (Φ : CyclicPoly n → Finset (ZMod n) → M) : M :=
  ∑ X ∈ W.Xi.supp, W.Xi.wt X • ∑ I : Finset (ZMod n), W.subsetProb I • Φ X I

/-- The expectation of a function `Φ(Ξ, I, η)`. -/
noncomputable def modExpect {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (Φ : CyclicPoly n → Finset (ZMod n) → (ZMod n → ℤ) → M) : M :=
  W.inputExpect fun X I => ∑ η ∈ etaSet I, W.etaProb X I η • Φ X I η

/-- `0 ≤ 2θ ≤ 1`, since `E ≥ 2`. -/
theorem two_theta_mem : 0 ≤ 2 * W.theta ∧ 2 * W.theta ≤ 1 := by
  have hE := W.two_le_E
  have hE0 : 0 < W.E := by linarith
  unfold FourierSetup.theta
  refine ⟨by positivity, ?_⟩
  rw [← div_eq_mul_inv, div_le_one hE0]
  exact hE

/-- The conditional probabilities `π_l(x)` of `η_l = x`. -/
theorem etaProb_eq (X : CyclicPoly n) (I : Finset (ZMod n)) (η : ZMod n → ℤ) :
    W.etaProb X I η = ∏ l ∈ I, (if η l = 0 then 1 - W.F l (toConfig p n (W.Y X I)) / 2
      else W.F l (toConfig p n (W.Y X I)) / 4) := rfl

/-- The construction is a probability space: the weights are nonnegative and sum to `1`
(write-up: "such random elements exist", since `2θ ≤ 1` and `0 ≤ F_l ≤ 1`). -/
theorem subsetProb_etaProb_spec :
    (∀ I, 0 ≤ W.subsetProb I) ∧ ∑ I : Finset (ZMod n), W.subsetProb I = 1 ∧
      (∀ X I η, 0 ≤ W.etaProb X I η) ∧ ∀ X I, ∑ η ∈ etaSet I, W.etaProb X I η = 1 := by
  obtain ⟨h0, h1⟩ := W.two_theta_mem
  refine ⟨fun I => ?_, ?_, fun X I η => ?_, fun X I => ?_⟩
  · unfold subsetProb
    have : 0 ≤ 1 - 2 * W.theta := by linarith
    positivity
  · have := Fintype.sum_pow_mul_eq_add_pow (ZMod n) (2 * W.theta) (1 - 2 * W.theta)
    rw [ZMod.card, add_sub_cancel, one_pow] at this
    exact this
  · refine Finset.prod_nonneg fun l _ => ?_
    have hF := W.F_mem_Icc l (toConfig p n (W.Y X I))
    split_ifs <;> linarith [hF.1, hF.2]
  · simp_rw [etaProb_eq]
    rw [sum_etaSet_prod I (fun l x => if x = 0 then
      1 - W.F l (toConfig p n (W.Y X I)) / 2 else W.F l (toConfig p n (W.Y X I)) / 4)]
    refine Finset.prod_eq_one fun l _ => ?_
    simp only [show (-1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte]
    ring

/-- `ℙ(J ⊆ I) = (2θ)^{|J|}`. -/
theorem sum_subsetProb_of_subset (J : Finset (ZMod n)) :
    ∑ I : Finset (ZMod n), (if J ⊆ I then W.subsetProb I else 0) =
      (2 * W.theta) ^ J.card := by
  rw [← Finset.sum_filter]
  set x := 2 * W.theta
  set y := 1 - 2 * W.theta
  have hJc : Jᶜ.card = n - J.card := by rw [Finset.card_compl, ZMod.card]
  have hJn : J.card ≤ n := by
    have := Finset.card_le_univ J
    rwa [ZMod.card] at this
  rw [Finset.sum_nbij' (fun I => I \ J) (fun K => J ∪ K)
    (t := Jᶜ.powerset) (g := fun K => x ^ J.card * (x ^ K.card * y ^ (Jᶜ.card - K.card)))]
  · rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow, show x + y = 1 by simp [x, y],
      one_pow, mul_one]
  · intro I hI
    rw [Finset.mem_powerset]
    intro a ha
    rw [Finset.mem_compl]
    exact (Finset.mem_sdiff.mp ha).2
  · intro K _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.subset_union_left
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
    exact Finset.union_sdiff_of_subset hI
  · intro K hK
    rw [Finset.mem_powerset] at hK
    rw [Finset.union_sdiff_left]
    exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_left.mpr fun a haK haJ =>
      Finset.mem_compl.mp (hK haK) haJ)
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
    have hcard : I.card = J.card + (I \ J).card := by
      rw [Finset.card_sdiff_of_subset hI]
      have := Finset.card_le_card hI
      omega
    have hIn : I.card ≤ n := by
      have := Finset.card_le_univ I
      rwa [ZMod.card] at this
    unfold subsetProb
    rw [hcard, pow_add, hJc, show n - (J.card + (I \ J).card) = n - J.card - (I \ J).card by
      omega]
    ring

/-- `Y = Y₀ + t(I)` and `Y' = Y + ∑_{l ∈ I} η_l p^l ν y` (write-up: "The construction"). -/
theorem Y_eq_and_Y'_eq (X : CyclicPoly n) (I : Finset (ZMod n)) (η : ZMod n → ℤ) :
    W.Y X I = W.Y₀ X + W.shiftOf I ∧
      W.Y' X I η = W.Y X I + ∑ l ∈ I, (η l : ZMod (p ^ n - 1)) *
        (p : ZMod (p ^ n - 1)) ^ l.val * ((W.ν : ZMod (p ^ n - 1)) * W.y) := by
  constructor
  · simp only [Y, Z, FourierSetup.Y₀, shiftOf]
    ring
  · simp only [Y', Z', Y, FourierSetup.y, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun l _ => by ring

/-- Functions that do not depend on `η` have the same expectation under `modExpect` and
`inputExpect`. -/
theorem modExpect_of_eta_indep {M : Type*} [AddCommGroup M] [Module ℝ M]
    (Φ : CyclicPoly n → Finset (ZMod n) → M) :
    W.modExpect (fun X I _ => Φ X I) = W.inputExpect Φ := by
  unfold modExpect
  congr 1
  funext X I
  rw [← Finset.sum_smul, W.subsetProb_etaProb_spec.2.2.2 X I, one_smul]

/-- `𝔼(1_{J ⊆ I} Φ(Y))` as an average over `I` of `𝔼 Φ(Y₀ + t(I))`. -/
theorem inputExpect_indicator_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    (J : Finset (ZMod n)) (Φ : ZMod (p ^ n - 1) → M) :
    W.inputExpect (fun X I => if J ⊆ I then Φ (W.Y X I) else 0) =
      ∑ I : Finset (ZMod n), (if J ⊆ I then W.subsetProb I else 0) •
        W.Xi.expect (fun X => Φ (W.Y₀ X + W.shiftOf I)) := by
  unfold inputExpect FinDist.expect
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  split_ifs with hJ
  · refine Finset.sum_congr rfl fun X _ => ?_
    rw [(W.Y_eq_and_Y'_eq X I (fun _ => 0)).1, smul_comm]
  · simp

/-- **Conditioning on `J ⊆ I`** (write-up: `eq:conditioning`).  If
`|𝔼 Φ(Y₀ + t) - c| ≤ ε` for all `t ∈ ℤ/Nℤ`, then
`|𝔼(1_{J ⊆ I} Φ(Y)) - (2θ)^{|J|} c| ≤ (2θ)^{|J|} ε`. -/
theorem norm_inputExpect_indicator_sub_le (J : Finset (ZMod n))
    (Φ : ZMod (p ^ n - 1) → ℂ) (c : ℂ) (ε : ℝ)
    (hΦ : ∀ t, ‖W.Xi.expect (fun X => Φ (W.Y₀ X + t)) - c‖ ≤ ε) :
    ‖W.inputExpect (fun X I => if J ⊆ I then Φ (W.Y X I) else 0) -
        ((2 * W.theta) ^ J.card : ℝ) * c‖ ≤ (2 * W.theta) ^ J.card * ε := by
  have hsp := W.subsetProb_etaProb_spec.1
  rw [inputExpect_indicator_eq, ← sum_subsetProb_of_subset, Complex.ofReal_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => ?_)
  split_ifs with hJ
  · rw [Complex.real_smul, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hsp I)]
    exact mul_le_mul_of_nonneg_left (hΦ _) (hsp I)
  · simp

/-- **Conditioning on `J ⊆ I`, real upper bound** (write-up: `eq:conditioning` with
`c = 0`, as used for `Σ₃` and in `eq:inputheight`).  If `𝔼 Φ(Y₀ + t) ≤ ε` for all `t`, then
`𝔼(1_{J ⊆ I} Φ(Y)) ≤ (2θ)^{|J|} ε`. -/
theorem inputExpect_indicator_le (J : Finset (ZMod n)) (Φ : ZMod (p ^ n - 1) → ℝ) (ε : ℝ)
    (hΦ : ∀ t, W.Xi.expect (fun X => Φ (W.Y₀ X + t)) ≤ ε) :
    W.inputExpect (fun X I => if J ⊆ I then Φ (W.Y X I) else 0) ≤
      (2 * W.theta) ^ J.card * ε := by
  have hsp := W.subsetProb_etaProb_spec.1
  rw [inputExpect_indicator_eq, ← sum_subsetProb_of_subset, Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  split_ifs with hJ
  · rw [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hΦ _) (hsp I)
  · simp

/-- **Averaging over `η`** (write-up: `eq:product`):
`𝔼 e(fY'/N) = 𝔼(e(fY/N) ∏_{l ∈ I} (1 - ½ F_l(x(Y)) (1 - cos(2π f p^l ν y/N))))`. -/
theorem modExpect_circleExp_Y' (f : ZMod (p ^ n - 1)) :
    W.modExpect (fun X I η => circleExp (divN p n (f * W.Y' X I η))) =
      W.inputExpect (fun X I => circleExp (divN p n (f * W.Y X I)) *
        ((∏ l ∈ I, (1 - W.F l (toConfig p n (W.Y X I)) / 2 *
          (1 - cosT (divN p n (f * (p : ZMod (p ^ n - 1)) ^ l.val *
            ((W.ν : ZMod (p ^ n - 1)) * W.y))))) : ℝ) : ℂ)) := by
  have hp : 2 ≤ p := by have := W.eleven_le; omega
  unfold modExpect
  congr 1
  funext X I
  set θ : ZMod n → UnitAddCircle := fun l =>
    divN p n (f * (p : ZMod (p ^ n - 1)) ^ l.val * ((W.ν : ZMod (p ^ n - 1)) * W.y)) with hθ
  set Fl : ZMod n → ℝ := fun l => W.F l (toConfig p n (W.Y X I)) with hFl
  have hY' : ∀ η : ZMod n → ℤ, circleExp (divN p n (f * W.Y' X I η)) =
      circleExp (divN p n (f * W.Y X I)) * ∏ l ∈ I, circleExp ((η l) • θ l) := by
    intro η
    rw [(W.Y_eq_and_Y'_eq X I η).2, mul_add, Finset.mul_sum, divN_add hp, circleExp_add]
    congr 1
    rw [show divN p n (∑ l ∈ I, f * ((η l : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ l.val *
        ((W.ν : ZMod (p ^ n - 1)) * W.y))) = ∑ l ∈ I, (η l) • θ l by
      rw [show divN p n = divNHom hp from rfl, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show f * ((η l : ZMod (p ^ n - 1)) * (p : ZMod (p ^ n - 1)) ^ l.val *
          ((W.ν : ZMod (p ^ n - 1)) * W.y)) = ((η l : ℤ) : ZMod (p ^ n - 1)) *
          (f * (p : ZMod (p ^ n - 1)) ^ l.val * ((W.ν : ZMod (p ^ n - 1)) * W.y)) by ring]
      exact divN_intCast_mul hp _ _]
    exact circleExp_sum I _
  simp_rw [hY']
  have hterm : ∀ η : ZMod n → ℤ, W.etaProb X I η • (circleExp (divN p n (f * W.Y X I)) *
      ∏ l ∈ I, circleExp ((η l) • θ l)) = circleExp (divN p n (f * W.Y X I)) *
      ∏ l ∈ I, (((if η l = 0 then 1 - Fl l / 2 else Fl l / 4 : ℝ) : ℂ) *
        circleExp ((η l) • θ l)) := by
    intro η
    rw [etaProb_eq, Complex.real_smul, Complex.ofReal_prod, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_etaSet_prod I (fun l x =>
    ((if x = 0 then 1 - Fl l / 2 else Fl l / 4 : ℝ) : ℂ) * circleExp (x • θ l))]
  congr 1
  rw [Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [show (-1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ 0 by decide, ↓reduceIte,
    neg_one_zsmul, zero_smul, one_smul, circleExp_zero, circleExp_neg]
  have hcos : (circleExp (θ l) + (starRingEnd ℂ) (circleExp (θ l))) = 2 * (cosT (θ l) : ℂ) := by
    rw [Complex.add_conj, cosT]
    push_cast
    ring
  have : ((Fl l / 4 : ℝ) : ℂ) * (starRingEnd ℂ) (circleExp (θ l)) +
      ((1 - Fl l / 2 : ℝ) : ℂ) * 1 + ((Fl l / 4 : ℝ) : ℂ) * circleExp (θ l) =
      ((1 - Fl l / 2 : ℝ) : ℂ) + ((Fl l / 4 : ℝ) : ℂ) *
        (circleExp (θ l) + (starRingEnd ℂ) (circleExp (θ l))) := by ring
  rw [this, hcos]
  push_cast
  ring

/-- `ℙ(l ∈ I, η_l ≠ 0) = 𝔼(1_{l ∈ I} · ½ F_l(x(Y)))` (write-up: proof of `thm:fourier`,
before `eq:inputheight`). -/
theorem modExpect_eta_ne_zero (l : ZMod n) :
    W.modExpect (fun _ _ η => if η l ≠ 0 then (1 : ℝ) else 0) =
      W.inputExpect (fun X I => if {l} ⊆ I then W.F l (toConfig p n (W.Y X I)) / 2 else 0) := by
  unfold modExpect
  congr 1
  funext X I
  set Fl : ZMod n → ℝ := fun l => W.F l (toConfig p n (W.Y X I)) with hFl
  by_cases hl : l ∈ I
  · rw [ite_eq_left (Finset.singleton_subset_iff.mpr hl)]
    have hterm : ∀ η : ZMod n → ℤ, W.etaProb X I η • (if η l ≠ 0 then (1 : ℝ) else 0) =
        ∏ l' ∈ I, ((if η l' = 0 then 1 - Fl l' / 2 else Fl l' / 4) *
          (if l' = l then (if η l' ≠ 0 then 1 else 0) else 1)) := by
      intro η
      rw [etaProb_eq, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_ite_eq' I l,
        ite_eq_left hl]
    simp_rw [hterm]
    rw [sum_etaSet_prod I (fun l' x => (if x = 0 then 1 - Fl l' / 2 else Fl l' / 4) *
      (if l' = l then (if x ≠ 0 then 1 else 0) else 1))]
    rw [Finset.prod_congr rfl fun l' _ => show
      ((if (-1 : ℤ) = 0 then 1 - Fl l' / 2 else Fl l' / 4) *
          (if l' = l then (if (-1 : ℤ) ≠ 0 then 1 else 0) else 1) +
        (if (0 : ℤ) = 0 then 1 - Fl l' / 2 else Fl l' / 4) *
          (if l' = l then (if (0 : ℤ) ≠ 0 then 1 else 0) else 1) +
        (if (1 : ℤ) = 0 then 1 - Fl l' / 2 else Fl l' / 4) *
          (if l' = l then (if (1 : ℤ) ≠ 0 then 1 else 0) else 1)) =
        if l' = l then Fl l' / 2 else 1 by
      have e1 : ¬((-1 : ℤ) = 0) := by decide
      have e2 : ¬((1 : ℤ) = 0) := by decide
      by_cases h : l' = l
      · simp only [h, e1, e2, ne_eq, not_false_eq_true, not_true_eq_false, ↓reduceIte]
        ring
      · simp only [h, e1, e2, ↓reduceIte]
        ring]
    rw [Finset.prod_ite_eq' I l, ite_eq_left hl]
  · rw [ite_eq_right (fun h => hl (Finset.singleton_subset_iff.mp h))]
    refine Finset.sum_eq_zero fun η hη => ?_
    simp [eq_zero_of_mem_etaSet hη hl]

end FourierWeights

end DembowskiOstrom
